//! `Style/EmptyLiteral`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send` (`on_send` only, no
//! `&.`) named `new`, `[]`, `Array` or `Hash`:
//!
//! * `Array.new`, `Array.new([])` (one empty array literal argument),
//!   `Array[]` and `Array([])` become `[]`, unless the `send` is
//!   `Array.new` without arguments whose parent is a `block`/`numblock`/
//!   `itblock` of `Array.new` without arguments;
//! * `Hash.new`, `Hash[]` and `Hash([])` likewise become `{}`;
//! * `String.new` becomes `''` (`""` when an enabled `Style/StringLiterals`
//!   enforces double quotes), unless frozen string literals are on
//!   ([`frozen_string_literal`]).
//!
//! Parser-vs-Prism mapping:
//!
//! * The receivers are `(const {nil? cbase} :Array)`: a ConstantReadNode or
//!   a parentless ConstantPathNode. The `send` is a CallNode without `&.`
//!   (its range drops a literal block, `util::send_range`), plus the `send`
//!   Parser nests in `op_asgn`/`or_asgn`/`and_asgn` for `Hash.new ||= x`
//!   (Call*WriteNode) and `Array[] += x` (Index*WriteNode, receiver
//!   through `]`).
//! * The `send`'s parent is a `block` when the CallNode has a literal block
//!   (the block is its own), or when it is the only statement of a literal
//!   block's body (the block of the enclosing call). So `Array.new([]) {}`
//!   is reported (the block's `send` has an argument), and the `Array.new`
//!   of `Array.new { Array.new }` is not, as upstream.
//! * A hash offense that is the first argument of an unparenthesized
//!   `send`/`super` (not `csend`, not an operator called without a dot)
//!   replaces from the character before the first argument through the last
//!   argument with `({}, <other arguments>)`; Parser's arguments are
//!   Prism's plus a `&blk` (BlockArgumentNode). A literal block on the
//!   argument makes the `block` its parent, so this does not apply.

use super::nodes::{Kind as NodeKind, NodeIndex};
use super::util::{is_global_const, offense, operator_method, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Location, Node, SuperNode};
use std::cell::OnceCell;
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/EmptyLiteral";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyLiteral),
    notes: "0 diffs: spec corpus, 5 default + 4 src repos, scratch configs (StringLiterals double_quotes/disabled, StringLiteralsFrozenByDefault true/false, FrozenStringLiteralComment off, Ruby 2.7/3.4, magic comments, CRLF, heredocs, &., it/_1 blocks); native -a/-A 0 diffs on specs, full corpus and scratch configs",
};

pub struct EmptyLiteral;

/// The configuration the cop reads.
#[derive(Debug, Clone)]
pub struct Cfg {
    /// `preferred_string_literal`: `""` when `Style/StringLiterals` is
    /// enabled and enforces `double_quotes`, `''` otherwise.
    pub double_quotes: bool,
    /// `AllCops: StringLiteralsFrozenByDefault` (`nil`, or its truthiness).
    pub frozen_by_default: Option<bool>,
    /// `config.cop_enabled?('Style/FrozenStringLiteralComment')`.
    pub frozen_comment_cop_enabled: bool,
}

impl super::NativeCop for EmptyLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `config.for_enabled_cop('Style/StringLiterals')['EnforcedStyle']`.
        let sl = config.for_cop_owned("Style/StringLiterals");
        let double_quotes = sl.enabled().truthy()
            && sl.get("EnforcedStyle").and_then(|v| v.as_str()) == Some("double_quotes");
        let frozen_by_default = match config.all_cops("StringLiteralsFrozenByDefault") {
            None => None,
            Some(v) if v.is_nil() => None,
            Some(v) => Some(v.truthy()),
        };
        Ok(Box::new(Cfg {
            double_quotes,
            frozen_by_default,
            frozen_comment_cop_enabled: config
                .cop_enabled_in_config("Style/FrozenStringLiteralComment"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let leading = || {
            let tokens = file.tokens();
            let index = file.source.line_index();
            frozen_string_literal::leading_comment_lines(
                file.source,
                tokens
                    .as_slice()
                    .iter()
                    .find(|t| !t.comment())
                    .map(|t| index.line_of(t.begin)),
                tokens.as_slice().last().map(|t| index.line_of(t.begin)),
            )
        };
        check(file.source, file.nodes(), self, &leading)
    }
}

/// Runs the cop over one parsed file; `leading` gives the file's
/// `leading_comment_lines` (asked only when a `String.new` is found).
pub fn check(
    source: &SourceFile,
    nodes: &NodeIndex<'_>,
    cfg: &Cfg,
    leading: &dyn Fn() -> Vec<String>,
) -> Vec<Offense> {
    let mut w = Walker {
        source,
        cfg,
        leading,
        frozen: OnceCell::new(),
        block_bodies: HashMap::new(),
        first_args: HashMap::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        NodeKind::CallNode,
        NodeKind::SuperNode,
        NodeKind::CallOperatorWriteNode,
        NodeKind::CallOrWriteNode,
        NodeKind::CallAndWriteNode,
        NodeKind::IndexOperatorWriteNode,
        NodeKind::IndexOrWriteNode,
        NodeKind::IndexAndWriteNode,
    ]) {
        let node = nodes.node(id);
        if let Some(n) = node.as_call_node() {
            w.enter_call_node(&n);
        } else if let Some(n) = node.as_super_node() {
            w.enter_super_node(&n);
        } else if let Some(n) = node.as_call_operator_write_node() {
            w.enter_call_operator_write_node(&n);
        } else if let Some(n) = node.as_call_or_write_node() {
            w.enter_call_or_write_node(&n);
        } else if let Some(n) = node.as_call_and_write_node() {
            w.enter_call_and_write_node(&n);
        } else if let Some(n) = node.as_index_operator_write_node() {
            w.enter_index_operator_write_node(&n);
        } else if let Some(n) = node.as_index_or_write_node() {
            w.enter_index_or_write_node(&n);
        } else if let Some(n) = node.as_index_and_write_node() {
            w.enter_index_and_write_node(&n);
        }
    }
    w.offenses
}

/// What a candidate `send` matches.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `(send (const {nil? cbase} :Array) :new (array)?)`.
    ArrayNew,
    /// `array_with_index`.
    ArrayIndex,
    /// `(send (const {nil? cbase} :Hash) :new)`.
    HashNew,
    /// `hash_with_index`.
    HashIndex,
    /// `(send (const {nil? cbase} :String) :new)`.
    StringNew,
}

/// The `send`'s parent, as far as the cop asks about it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Parent {
    /// A block whose `send` is `Array.new` / `Hash.new` without arguments.
    ArrayNewBlock,
    HashNewBlock,
    /// An unparenthesized `send`/`super` of which this is the first argument
    /// (its arguments are in `Walker::first_args`).
    FirstArgument,
    Other,
}

struct Walker<'a> {
    source: &'a SourceFile,
    cfg: &'a Cfg,
    leading: &'a dyn Fn() -> Vec<String>,
    frozen: OnceCell<bool>,
    /// Ranges of the only statement of a block of `Array.new`/`Hash.new`.
    block_bodies: HashMap<(usize, usize), Parent>,
    /// Ranges of first arguments of unparenthesized `send`/`super` nodes,
    /// with the ranges of all of their arguments.
    first_args: HashMap<(usize, usize), Vec<(usize, usize)>>,
    offenses: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// `Array.new` / `Hash.new` without arguments (`&blk` counts) or `&.`.
fn bare_new(call: &CallNode<'_>) -> Option<Parent> {
    if call.is_safe_navigation()
        || call.name().as_slice() != b"new"
        || call.arguments().is_some()
        || call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return None;
    }
    let recv = call.receiver()?;
    if is_global_const(&recv, &[b"Array"]) {
        Some(Parent::ArrayNewBlock)
    } else if is_global_const(&recv, &[b"Hash"]) {
        Some(Parent::HashNewBlock)
    } else {
        None
    }
}

fn is_empty_array(node: &Node<'_>) -> bool {
    node.as_array_node()
        .is_some_and(|a| a.elements().iter().next().is_none())
}

/// Classifies a `send` with receiver `recv`, method `name` and Parser
/// arguments `args` (a `&blk` included).
fn classify(recv: Option<&Node<'_>>, name: &[u8], args: &[Node<'_>]) -> Option<Kind> {
    match recv {
        Some(recv) => {
            let class: &[u8] = if is_global_const(recv, &[b"Array"]) {
                b"Array".as_slice()
            } else if is_global_const(recv, &[b"Hash"]) {
                b"Hash"
            } else if is_global_const(recv, &[b"String"]) {
                b"String"
            } else {
                return None;
            };
            match (class, name, args) {
                (b"Array", b"new", []) => Some(Kind::ArrayNew),
                (b"Array", b"new", [a]) if is_empty_array(a) => Some(Kind::ArrayNew),
                (b"Array", b"[]", []) => Some(Kind::ArrayIndex),
                (b"Hash", b"new", []) => Some(Kind::HashNew),
                (b"Hash", b"[]", []) => Some(Kind::HashIndex),
                (b"String", b"new", []) => Some(Kind::StringNew),
                _ => None,
            }
        }
        None => match (name, args) {
            (b"Array", [a]) if is_empty_array(a) => Some(Kind::ArrayIndex),
            (b"Hash", [a]) if is_empty_array(a) => Some(Kind::HashIndex),
            _ => None,
        },
    }
}

/// Parser's arguments of a call or `super`: Prism's plus a `&blk`.
fn parser_args<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = block
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

impl Walker<'_> {
    fn frozen_strings(&self) -> bool {
        *self.frozen.get_or_init(|| {
            frozen_string_literal::frozen_strings(
                &(self.leading)(),
                self.cfg.frozen_by_default,
                self.cfg.frozen_comment_cop_enabled,
            )
        })
    }

    /// `on_send` for a candidate `send` at `begin..end`.
    fn check(&mut self, kind: Kind, parent: Parent, (begin, end): (usize, usize)) {
        let source = || self.source.text(begin, end).into_owned();
        let array = match kind {
            Kind::ArrayNew => parent != Parent::ArrayNewBlock,
            Kind::ArrayIndex => true,
            _ => false,
        };
        let hash = match kind {
            Kind::HashNew => parent != Parent::HashNewBlock,
            Kind::HashIndex => true,
            _ => false,
        };
        let (message, edit) = if array {
            (
                format!("Use array literal `[]` instead of `{}`.", source()),
                (begin, end, "[]".to_string()),
            )
        } else if hash {
            let message = format!("Use hash literal `{{}}` instead of `{}`.", source());
            match self
                .first_args
                .get(&(begin, end))
                .filter(|_| parent == Parent::FirstArgument)
            {
                Some(args) => {
                    let mut text = String::from("({}");
                    for &(b, e) in &args[1..] {
                        text.push_str(", ");
                        text.push_str(&self.source.text(b, e));
                    }
                    text.push(')');
                    (message, (args[0].0 - 1, args[args.len() - 1].1, text))
                }
                None => (message, (begin, end, "{}".to_string())),
            }
        } else if kind == Kind::StringNew && !self.frozen_strings() {
            let prefer = if self.cfg.double_quotes { "\"\"" } else { "''" };
            (
                format!("Use string literal `{prefer}` instead of `String.new`."),
                (begin, end, prefer.to_string()),
            )
        } else {
            return;
        };
        let edit = Edit {
            begin: edit.0,
            end: edit.1,
            replacement: edit.2.into_bytes(),
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    /// Records the context a call or `super` gives its children.
    fn record_children(
        &mut self,
        args: &[Node<'_>],
        parenthesized: bool,
        first_arg_applies: bool,
        block: Option<Node<'_>>,
        block_parent: Option<Parent>,
    ) {
        if first_arg_applies
            && !parenthesized
            && let Some(first) = args.first()
            && first.as_call_node().is_some()
        {
            let ranges = args.iter().map(|a| range(&a.location())).collect();
            self.first_args.insert(range(&first.location()), ranges);
        }
        if let Some(parent) = block_parent
            && let Some(block) = block.and_then(|b| b.as_block_node())
            && let Some(body) = block.body().and_then(|b| b.as_statements_node())
        {
            let stmts: Vec<Node<'_>> = body.body().iter().collect();
            if let [only] = stmts.as_slice() {
                self.block_bodies.insert(range(&only.location()), parent);
            }
        }
    }

    /// The context recorded for a node at `r` without a literal block.
    fn parent_of(&self, r: (usize, usize)) -> Parent {
        if let Some(&p) = self.block_bodies.get(&r) {
            p
        } else if self.first_args.contains_key(&r) {
            Parent::FirstArgument
        } else {
            Parent::Other
        }
    }

    fn check_op_asgn(
        &mut self,
        receiver: Option<Node<'_>>,
        name: &[u8],
        safe_navigation: bool,
        end: Option<Location<'_>>,
    ) {
        if safe_navigation {
            return;
        }
        let (Some(recv), Some(end)) = (receiver, end) else {
            return;
        };
        if let Some(kind) = classify(Some(&recv), name, &[]) {
            let r = (recv.location().start() as usize, end.end() as usize);
            self.check(kind, Parent::Other, r);
        }
    }
}

impl Walker<'_> {
    fn enter_call_node(&mut self, node: &CallNode<'_>) {
        let args = parser_args(node.arguments(), node.block());
        let csend = node.is_safe_navigation();
        let name = node.name().as_slice();
        if !csend && let Some(kind) = classify(node.receiver().as_ref(), name, &args) {
            let r = send_range(node);
            let parent = match node.block().and_then(|b| b.as_block_node()) {
                // Its own block: `array_with_block` asks whether this very
                // `send` is a bare `Array.new`.
                Some(_) => bare_new(node).unwrap_or(Parent::Other),
                None => self.parent_of(range(&node.location())),
            };
            self.check(kind, parent, r);
        }
        let first_arg_applies =
            !csend && !(operator_method(name) && node.call_operator_loc().is_none());
        let parenthesized = node.closing_loc().is_some_and(|c| c.as_slice() == b")");
        self.record_children(
            &args,
            parenthesized,
            first_arg_applies,
            node.block(),
            bare_new(node),
        );
    }

    fn enter_super_node(&mut self, node: &SuperNode<'_>) {
        let args = parser_args(node.arguments(), node.block());
        let parenthesized = node.rparen_loc().is_some();
        self.record_children(&args, parenthesized, true, None, None);
    }

    fn enter_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'_>) {
        self.check_op_asgn(
            node.receiver(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
            node.message_loc(),
        );
    }

    fn enter_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'_>) {
        self.check_op_asgn(
            node.receiver(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
            node.message_loc(),
        );
    }

    fn enter_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'_>) {
        self.check_op_asgn(
            node.receiver(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
            node.message_loc(),
        );
    }

    fn enter_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'_>) {
        if node.arguments().is_none() && node.block().is_none() {
            self.check_op_asgn(
                node.receiver(),
                b"[]",
                node.is_safe_navigation(),
                Some(node.closing_loc()),
            );
        }
    }

    fn enter_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'_>) {
        if node.arguments().is_none() && node.block().is_none() {
            self.check_op_asgn(
                node.receiver(),
                b"[]",
                node.is_safe_navigation(),
                Some(node.closing_loc()),
            );
        }
    }

    fn enter_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'_>) {
        if node.arguments().is_none() && node.block().is_none() {
            self.check_op_asgn(
                node.receiver(),
                b"[]",
                node.is_safe_navigation(),
                Some(node.closing_loc()),
            );
        }
    }
}

/// Upstream's `FrozenStringLiteral` mixin (the parts that read magic
/// comments), and the `frozen_string_literal` value of `MagicComment`.
pub mod frozen_string_literal {
    use crate::source::SourceFile;

    /// `MagicComment.parse(line).frozen_string_literal`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Value {
        True,
        False,
        /// Specified, but neither `true` nor `false`.
        Other,
    }

    /// Ruby's `\s` (ASCII whitespace).
    fn is_ws(c: char) -> bool {
        matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r')
    }

    /// `[[:alnum:]\-_]`.
    fn is_token_char(c: char) -> bool {
        c.is_alphanumeric() || c == '-' || c == '_'
    }

    /// Matches `frozen[_-]string[_-]literal` at the start of `s`,
    /// returning the rest.
    fn keyword(s: &str, ignore_case: bool) -> Option<&str> {
        let mut rest = s;
        for (i, word) in ["frozen", "string", "literal"].iter().enumerate() {
            if i > 0 {
                rest = rest.strip_prefix(['_', '-'])?;
            }
            let head = rest.get(..word.len())?;
            let ok = if ignore_case {
                head.eq_ignore_ascii_case(word)
            } else {
                head == *word
            };
            if !ok {
                return None;
            }
            rest = &rest[word.len()..];
        }
        Some(rest)
    }

    fn value(setting: &str) -> Value {
        if setting.eq_ignore_ascii_case("true") {
            Value::True
        } else if setting.eq_ignore_ascii_case("false") {
            Value::False
        } else {
            Value::Other
        }
    }

    /// `MagicComment.parse(line).frozen_string_literal`: Emacs style
    /// (`-*- ... -*-`) when the line has one, else the simple comment (a
    /// Vim comment never matches the simple pattern, so it needs no case).
    pub fn parse(line: &str) -> Option<Value> {
        if let Some(p) = line.find("-*-")
            && let Some(q) = line.rfind("-*-")
            && q >= p + 4
        {
            return emacs(&line[p + 3..q]);
        }
        simple(line)
    }

    /// `EditorComment#match` over the `;`-separated tokens:
    /// `/\Afrozen[_-]string[_-]literal\s*:\s*TOKEN\z/` (case-sensitive).
    fn emacs(body: &str) -> Option<Value> {
        let strip = |c: char| is_ws(c) || c == '\0';
        for token in body.split(';') {
            let token = token.trim_matches(strip);
            let Some(rest) = keyword(token, false) else {
                continue;
            };
            let rest = rest.trim_start_matches(is_ws);
            let Some(rest) = rest.strip_prefix(':') else {
                continue;
            };
            let rest = rest.trim_start_matches(is_ws);
            if !rest.is_empty() && rest.chars().all(is_token_char) {
                return Some(value(rest));
            }
        }
        None
    }

    /// `/\A\s*#\s*frozen[_-]string[_-]literal:\s*TOKEN\s*\z/i`.
    fn simple(line: &str) -> Option<Value> {
        let rest = line.trim_start_matches(is_ws).strip_prefix('#')?;
        let rest = keyword(rest.trim_start_matches(is_ws), true)?;
        let rest = rest.strip_prefix(':')?.trim_start_matches(is_ws);
        let token_end = rest.find(|c| !is_token_char(c)).unwrap_or(rest.len());
        if token_end == 0 || !rest[token_end..].chars().all(is_ws) {
            return None;
        }
        Some(value(&rest[..token_end]))
    }

    /// `leading_comment_lines`: `processed_source.lines` before the line of
    /// the first non-comment token (0-based `first_code_line`), or all of
    /// them. `last_token_line` (0-based) is the line of the last token,
    /// which bounds the `__END__` data section `lines` leaves out.
    pub fn leading_comment_lines(
        source: &SourceFile,
        first_code_line: Option<usize>,
        last_token_line: Option<usize>,
    ) -> Vec<String> {
        let count = source.line_count();
        let end = match first_code_line {
            Some(l) => l.min(count),
            None => {
                let after = last_token_line.map_or(count, |l| l + 1);
                (0..count)
                    .find(|&i| i >= after && source.line_text(i) == "__END__")
                    .unwrap_or(count)
            }
        };
        (0..end).map(|i| source.line_text(i).into_owned()).collect()
    }

    /// `EmptyLiteral#frozen_strings?` over the leading comment lines.
    /// `frozen_by_default` is `AllCops: StringLiteralsFrozenByDefault`
    /// (`None` for `nil`).
    pub fn frozen_strings(
        leading: &[String],
        frozen_by_default: Option<bool>,
        frozen_comment_cop_enabled: bool,
    ) -> bool {
        let values: Vec<Option<Value>> = leading.iter().map(|l| parse(l)).collect();
        // `frozen_string_literals_enabled?`.
        let enabled = match values.iter().flatten().next() {
            Some(v) => *v == Value::True,
            None => frozen_by_default.unwrap_or(false),
        };
        if enabled {
            return true;
        }
        let disabled = values.contains(&Some(Value::False));
        frozen_comment_cop_enabled && !disabled && frozen_by_default.is_none()
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn parses_magic_comments() {
            assert_eq!(parse("# frozen_string_literal: true"), Some(Value::True));
            assert_eq!(
                parse("  #frozen-string-literal:FALSE  "),
                Some(Value::False)
            );
            assert_eq!(parse("# Frozen_String_Literal: yes"), Some(Value::Other));
            assert_eq!(parse("# frozen_string_literal: true # x"), None);
            assert_eq!(parse("# frozen_string_literal : true"), None);
            assert_eq!(parse("x # frozen_string_literal: true"), None);
            assert_eq!(
                parse("# -*- coding: utf-8; frozen_string_literal: true -*-"),
                Some(Value::True)
            );
            assert_eq!(
                parse("# -*- frozen_string_literal : False -*-"),
                Some(Value::False)
            );
            assert_eq!(parse("# -*- Frozen_string_literal: true -*-"), None);
            assert_eq!(parse("# -*--*-"), None);
            assert_eq!(parse("# vim: frozen_string_literal=true"), None);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run_with(src: &str, cfg: &Cfg) -> Vec<(usize, usize, String, String)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let leading = || vec![];
        let mut offs: Vec<_> = check(&file, &NodeIndex::build(&result.node()), cfg, &leading)
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                (
                    e.begin,
                    e.end,
                    String::from_utf8(e.replacement.clone()).unwrap(),
                    o.message,
                )
            })
            .collect();
        offs.sort();
        offs
    }

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let cfg = Cfg {
            double_quotes: false,
            frozen_by_default: None,
            frozen_comment_cop_enabled: false,
        };
        run_with(src, &cfg)
            .into_iter()
            .map(|(b, e, r, _)| (b, e, r))
            .collect()
    }

    #[test]
    fn flags_empty_constructors() {
        assert_eq!(run("Array.new"), vec![(0, 9, "[]".into())]);
        assert_eq!(run("::Array.new([])"), vec![(0, 15, "[]".into())]);
        assert_eq!(run("Array([])"), vec![(0, 9, "[]".into())]);
        assert_eq!(run("Hash[]"), vec![(0, 6, "{}".into())]);
        assert_eq!(run("String.new"), vec![(0, 10, "''".into())]);
        assert_eq!(run("Array[] += 1"), vec![(0, 7, "[]".into())]);
        assert_eq!(run("Hash.new ||= 1"), vec![(0, 8, "{}".into())]);
    }

    #[test]
    fn respects_blocks() {
        assert!(run("Array.new { 1 }").is_empty());
        assert!(run("Hash.new { _1 }").is_empty());
        assert!(run("Hash.new { Hash.new }").is_empty());
        assert!(run("Array.new { Array.new([]) }").is_empty());
        assert_eq!(run("Array.new([]) { }"), vec![(0, 13, "[]".into())]);
        assert_eq!(run("Hash.new { x; Hash.new }"), vec![(14, 22, "{}".into())]);
        assert_eq!(
            run("Array.new(3) { Array.new }"),
            vec![(15, 24, "[]".into())]
        );
        assert!(run("Array&.new").is_empty());
        assert!(run("Hash.new(&b)").is_empty());
    }

    #[test]
    fn wraps_unparenthesized_first_arguments() {
        assert_eq!(
            run("foo Hash.new, 1, &b"),
            vec![(3, 19, "({}, 1, &b)".into())]
        );
        assert_eq!(run("foo.bar = Hash.new"), vec![(9, 18, "({})".into())]);
        assert_eq!(run("super Hash[]"), vec![(5, 12, "({})".into())]);
        assert_eq!(run("foo(Hash.new)"), vec![(4, 12, "{}".into())]);
        assert_eq!(run("x&.foo Hash.new"), vec![(7, 15, "{}".into())]);
        assert_eq!(run("foo[Hash.new]"), vec![(4, 12, "{}".into())]);
        assert_eq!(run("foo.[] Hash.new"), vec![(6, 15, "({})".into())]);
        assert_eq!(run("foo Hash[] { }"), vec![(4, 10, "{}".into())]);
    }
}
