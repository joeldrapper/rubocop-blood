//! `Lint/NumberConversion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs on every Parser `send`/`csend` (there is
//! no `RESTRICT_ON_SEND`), in Parser's pre-order, with two handlers:
//!
//! * `handle_conversion_method`: `(call $_ ${:to_i :to_f :to_c :to_r})`, a
//!   receiver and no arguments, flagged unless the receiver is a numeric
//!   literal, a call of a conversion method (`Integer`, ..., `to_r`) or of an
//!   `AllowedMethods`/`AllowedPatterns` method, or its top receiver (walked
//!   with `Node#receiver`) is a constant whose `const_name` is in
//!   `AllowedClasses`. The corrector replaces the send with
//!   `Integer(<recv>, 10)` & co. and calls `ignore_node`; it does nothing for
//!   a `csend`, a send with a `csend` anywhere below it, or a send inside an
//!   ignored node's range (`part_of_ignored_node?`).
//! * `handle_as_symbol`: `(call _ $_ ${(sym ...) (block_pass (sym ...))}
//!   ...)`. Its first capture is the *method name*, which upstream calls
//!   `receiver`, so its `receiver.nil?` guard never fires and
//!   `map(&:to_i)` without a receiver is flagged too (reproduced). The send
//!   must have exactly one argument and not be an operator method. The
//!   corrector (unless the send is in an ignored range) turns `(`/`)` into
//!   ` `/nothing and the symbol argument into `{ |i| Integer(i, 10) }`.
//!
//! The corrector block only runs when no directive disables the offense's
//! lines (`enabled_lines?`), so `ignore_node` is gated on that too.
//!
//! Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = CallNode (`&.` = `is_safe_navigation`). Its range is
//!   `util::send_range` (a literal block makes Parser wrap it in `block`).
//!   Parser's arguments include a `&blk` (Prism's BlockArgumentNode in
//!   `block`). The `send` inside `op_asgn`/`or_asgn`/`and_asgn`
//!   (`foo.to_i += 1`: Call{Operator,Or,And}WriteNode) is a send too, from
//!   the receiver to the method name; the other sends Parser nests in
//!   assignments (`a[i] += 1`, `a.b, c = ...`, `a[i], c = ...`) are `[]`,
//!   `[]=` or setters, which can never offend.
//! * `numeric_type?` = IntegerNode, FloatNode, RationalNode, ImaginaryNode,
//!   and SourceLineNode (Parser's `__LINE__` is an `int`).
//! * `call_type?` receiver = a CallNode without a literal block (with one it
//!   is a Parser `block`), or, for a target Ruby below 3.4, a bare `it`
//!   (Prism's ItLocalVariableReadNode, Parser's `(send nil :it)`).
//! * `Node#receiver` in `top_receiver`: a send's receiver; for a block
//!   (CallNode with a literal block) its send's receiver; a `defs`'s
//!   receiver (DefNode); `nil` for everything else (`super`, `yield` and
//!   `defined?` have no receiver, a `->` lambda is `(block (send nil
//!   :lambda) ...)`).
//! * `const_type?` = ConstantReadNode/ConstantPathNode, plus
//!   SourceEncodingNode (Parser's `__ENCODING__` is `Encoding::UTF_8`).
//!   `const_name` joins the namespace's `const_name` (`::X` drops the cbase;
//!   a non-constant namespace gives `::X`).
//! * `each_descendant(:csend)` = a safe-navigation CallNode, Call*WriteNode,
//!   CallTargetNode or Index*WriteNode below the receiver.
//! * `sym` = SymbolNode (`:to_i`, `:"to_i"`, `%s(to_i)`), by its unescaped
//!   value; `block_pass` = BlockArgumentNode.
//! * Sources (`receiver.source`, `sym_node.source`) are `SourceFile::text`
//!   (CRLF as LF).
//! * Under parser_whitequark a spaced sign folds into the numeric literal
//!   below any postfix calls (`- 1.to_s.to_i` is `(send (send (int -1)
//!   :to_s) :to_i)`), where Prism has a `-@`/`+@` CallNode around
//!   `1.to_s.to_i` (`util::signed_numeric_operand`). Every node on that
//!   spine starts at the literal in Prism and at the sign in Parser.

use super::mixins::allowed_methods::AllowedMethods;
use super::nodes::Kind;
use super::util::{offense, send_range, signed_numeric_operand};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/NumberConversion";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NumberConversion),
    notes: "0 diffs: spec corpus, 5 repos own + default config, AllowedMethods, \
            AllowedPatterns (strings, regexp, deprecated IgnoredMethods), AllowedClasses \
            (custom, empty) on default repos, edge files (2.7, 3.3, 3.4); autocorrect -a/-A \
            on rails/mastodon/discourse and -A on the rubocop spec corpus",
};

const METHODS: &[&[u8]] = &[b"to_i", b"to_f", b"to_c", b"to_r"];

const CONVERSION_METHODS: &[&[u8]] = &[
    b"Integer",
    b"Float",
    b"Complex",
    b"Rational",
    b"to_i",
    b"to_f",
    b"to_c",
    b"to_r",
];

/// `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// `CONVERSION_METHOD_CLASS_MAPPING` formatted with `number_object`.
fn correction(method: &[u8], object: &str) -> String {
    match method {
        b"to_i" => format!("Integer({object}, 10)"),
        b"to_f" => format!("Float({object})"),
        b"to_c" => format!("Complex({object})"),
        _ => format!("Rational({object})"),
    }
}

fn message(current: &str, corrected: &str) -> String {
    format!(
        "Replace unsafe number conversion with number class parsing, instead of using \
         `{current}`, use stricter `{corrected}`."
    )
}

pub struct NumberConversion;

struct Cfg {
    allowed: AllowedMethods,
    /// The string entries of `AllowedClasses` (`include?(name.to_s)`).
    classes: Vec<String>,
    ruby34: bool,
    whitequark: bool,
}

impl super::NativeCop for NumberConversion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allowed = AllowedMethods::from_config(cop_config)?;
        // `cop_config.fetch('AllowedClasses', []).include?(name.to_s)`: only
        // an array behaves as a list (a string would be a substring test,
        // `nil` would raise).
        let classes = match cop_config.get("AllowedClasses") {
            None => vec![],
            Some(Value::Array(items)) => items
                .iter()
                .filter_map(|v| match v {
                    Value::Str(s) => Some(s.clone()),
                    _ => None,
                })
                .collect(),
            Some(other) => return Err(format!("AllowedClasses: {}", other.inspect())),
        };
        Ok(Box::new(Cfg {
            allowed,
            classes,
            ruby34: config.it_block(),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            offenses: vec![],
            ignored: vec![],
            signs: HashMap::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            let node = nodes.node(id);
            match node {
                Node::CallNode { .. } => w.on_call(&node.as_call_node().unwrap()),
                Node::CallOperatorWriteNode { .. } => {
                    w.on_call_operator_write(&node.as_call_operator_write_node().unwrap())
                }
                Node::CallOrWriteNode { .. } => {
                    w.on_call_or_write(&node.as_call_or_write_node().unwrap())
                }
                _ => w.on_call_and_write(&node.as_call_and_write_node().unwrap()),
            }
        }
        w.offenses
    }
}

struct Walker<'c, 'f, 'a> {
    cfg: &'c Cfg,
    file: &'f super::FileContext<'a>,
    offenses: Vec<Offense>,
    /// Ranges of the ignored nodes (`ignore_node`).
    ignored: Vec<(usize, usize)>,
    /// A folded literal's start to its spaced sign's start (whitequark).
    signs: HashMap<usize, usize>,
}

fn numeric(node: &Node<'_>) -> bool {
    node.as_integer_node().is_some()
        || node.as_float_node().is_some()
        || node.as_rational_node().is_some()
        || node.as_imaginary_node().is_some()
        || node.as_source_line_node().is_some()
}

/// Parser's `Node#receiver` (see the module docs).
fn parser_receiver<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(call) = node.as_call_node() {
        return call.receiver();
    }
    if let Some(def) = node.as_def_node() {
        return def.receiver();
    }
    None
}

/// `const_name` of `top_receiver(node)`, when that is a constant.
fn top_const_name(node: &Node<'_>) -> Option<String> {
    match parser_receiver(node) {
        Some(r) => top_const_name(&r),
        None => const_name(node),
    }
}

/// `const_name` of a Parser `const` node; `None` for any other node.
fn const_name(node: &Node<'_>) -> Option<String> {
    if let Some(c) = node.as_constant_read_node() {
        return Some(String::from_utf8_lossy(c.name().as_slice()).into_owned());
    }
    if node.as_source_encoding_node().is_some() {
        return Some("Encoding::UTF_8".to_string());
    }
    let path = node.as_constant_path_node()?;
    let short = path
        .name()
        .map(|n| String::from_utf8_lossy(n.as_slice()).into_owned())
        .unwrap_or_default();
    Some(match path.parent() {
        Some(parent) => {
            let ns = const_name(&parent).unwrap_or_default();
            format!("{ns}::{short}")
        }
        None => short,
    })
}

/// Whether a safe-navigation send (`csend`) is anywhere in `node`'s subtree.
struct CsendSearch {
    found: bool,
}

impl<'pr> Visit<'pr> for CsendSearch {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.found |= node.is_safe_navigation();
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.found |= node.is_safe_navigation();
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.found |= node.is_safe_navigation();
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.found |= node.is_safe_navigation();
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.found |= node.is_safe_navigation();
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.found |= node.is_safe_navigation();
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.found |= node.is_safe_navigation();
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.found |= node.is_safe_navigation();
        ruby_prism::visit_index_and_write_node(self, node);
    }
}

fn has_csend(node: &Node<'_>) -> bool {
    let mut s = CsendSearch { found: false };
    s.visit(node);
    s.found
}

fn edit(begin: usize, end: usize, text: &str) -> Edit {
    Edit {
        begin,
        end,
        replacement: text.as_bytes().to_vec(),
        replacement_json: None,
    }
}

impl Walker<'_, '_, '_> {
    /// Parser's start for a node starting at `start`: a spaced sign
    /// folded into the literal there.
    fn start(&self, start: usize) -> usize {
        self.signs.get(&start).copied().unwrap_or(start)
    }

    fn text(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        self.file
            .source
            .text(self.start(loc.start() as usize), loc.end() as usize)
            .into_owned()
    }

    /// `part_of_ignored_node?` for the range `begin..end`.
    fn part_of_ignored(&self, begin: usize, end: usize) -> bool {
        self.ignored.iter().any(|&(b, e)| b <= begin && e >= end)
    }

    /// The method name of a Parser `send`/`csend` receiver, if it is one.
    fn call_name(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        if let Some(call) = node.as_call_node() {
            if call.block().is_some_and(|b| b.as_block_node().is_some()) {
                return None;
            }
            return Some(call.name().as_slice().to_vec());
        }
        if !self.cfg.ruby34 && node.as_it_local_variable_read_node().is_some() {
            return Some(b"it".to_vec());
        }
        None
    }

    fn allow_receiver(&self, receiver: &Node<'_>) -> bool {
        if numeric(receiver) {
            return true;
        }
        if let Some(name) = self.call_name(receiver)
            && (CONVERSION_METHODS.contains(&name.as_slice())
                || self.cfg.allowed.allowed(&String::from_utf8_lossy(&name)))
        {
            return true;
        }
        top_const_name(receiver).is_some_and(|n| self.cfg.classes.contains(&n))
    }

    /// `handle_conversion_method` for a send of `method` (one of
    /// `METHODS`) on `receiver`, covering `begin..end`.
    fn conversion(
        &mut self,
        receiver: &Node<'_>,
        method: &[u8],
        csend: bool,
        begin: usize,
        end: usize,
    ) {
        if self.allow_receiver(receiver) {
            return;
        }
        let recv = self.text(receiver);
        let operator = if csend { "&." } else { "." };
        let current = format!("{recv}{operator}{}", String::from_utf8_lossy(method));
        let corrected = correction(method, &recv);
        let msg = message(&current, &corrected);
        let mut edits = None;
        if self.file.enabled_lines(COP_NAME, begin, end)
            && !(csend || has_csend(receiver) || self.part_of_ignored(begin, end))
        {
            edits = Some(vec![edit(begin, end, &corrected)]);
            self.ignored.push((begin, end));
        }
        self.offenses
            .push(offense(COP_NAME, Severity::Warning, msg, begin, end, edits));
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        let name = call.name();
        let name = name.as_slice();
        let block_arg = call.block().and_then(|b| b.as_block_argument_node());
        let args: Vec<Node<'_>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        let (begin, end) = send_range(call);
        let begin = self.start(begin);

        if let Some(receiver) = call.receiver()
            && METHODS.contains(&name)
            && args.is_empty()
            && block_arg.is_none()
        {
            self.conversion(&receiver, name, call.is_safe_navigation(), begin, end);
            return;
        }

        // `handle_as_symbol`.
        if args.len() + usize::from(block_arg.is_some()) != 1 || OPERATOR_METHODS.contains(&name) {
            return;
        }
        let (sym_loc, sym) = match (args.first(), &block_arg) {
            (Some(arg), _) => (arg.location(), arg.as_symbol_node()),
            (None, Some(ba)) => (
                ba.location(),
                ba.expression().and_then(|e| e.as_symbol_node()),
            ),
            (None, None) => return,
        };
        let Some(sym) = sym else {
            return;
        };
        let value = sym.unescaped();
        if !METHODS.contains(&value) {
            return;
        }
        let corrected = format!("{{ |i| {} }}", correction(value, "i"));
        let sym_text = self
            .file
            .source
            .text(sym_loc.start() as usize, sym_loc.end() as usize)
            .into_owned();
        let msg = message(&sym_text, &corrected);
        let mut edits = None;
        if self.file.enabled_lines(COP_NAME, begin, end) && !self.part_of_ignored(begin, end) {
            // `remove_parentheses` then the symbol; the corrector reports
            // its edits in source order: `(`, symbol, `)`.
            let sym_edit = edit(sym_loc.start() as usize, sym_loc.end() as usize, &corrected);
            let parens = match (call.opening_loc(), call.closing_loc()) {
                (Some(open), Some(close)) if close.as_slice() == b")" => Some((open, close)),
                _ => None,
            };
            edits = Some(match parens {
                Some((open, close)) => vec![
                    edit(open.start() as usize, open.end() as usize, " "),
                    sym_edit,
                    edit(close.start() as usize, close.end() as usize, ""),
                ],
                None => vec![sym_edit],
            });
        }
        self.offenses
            .push(offense(COP_NAME, Severity::Warning, msg, begin, end, edits));
    }
}

macro_rules! call_op_write {
    ($fn:ident, $ty:ident) => {
        fn $fn(&mut self, node: &ruby_prism::$ty<'_>) {
            if let (Some(receiver), Some(message)) = (node.receiver(), node.message_loc()) {
                let read_name = node.read_name();
                let name = read_name.as_slice();
                if METHODS.contains(&name) {
                    self.conversion(
                        &receiver,
                        name,
                        node.is_safe_navigation(),
                        self.start(node.location().start() as usize),
                        message.end() as usize,
                    );
                }
            }
        }
    };
}

impl Walker<'_, '_, '_> {
    fn on_call(&mut self, node: &CallNode<'_>) {
        if self.cfg.whitequark
            && let Some((_, lit)) = signed_numeric_operand(node)
        {
            // Parser has no `-@` send here: the sign is the literal's.
            self.signs.insert(
                lit.location().start() as usize,
                node.location().start() as usize,
            );
        } else {
            self.on_send(node);
        }
    }

    call_op_write!(on_call_operator_write, CallOperatorWriteNode);
    call_op_write!(on_call_or_write, CallOrWriteNode);
    call_op_write!(on_call_and_write, CallAndWriteNode);
}
