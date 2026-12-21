//! `Style/RedundantFreeze`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send` (not `csend`) of `freeze`
//! with a receiver that is an immutable literal or an operation that
//! produces one, reports the `send` and removes `dot.join(selector)`.
//!
//! Parser-vs-Prism mapping:
//!
//! - The `send`s are CallNodes named `freeze` without `&.`, plus the `send`
//!   Parser builds inside `op_asgn`/`or_asgn`/`and_asgn` (`1.freeze += 1`:
//!   Prism's CallOperatorWriteNode/CallOrWriteNode/CallAndWriteNode with read
//!   name `freeze`). The offense is the Parser `send` (a literal block is not
//!   part of it, a `&blk` is).
//! - `begin` is a ParenthesesNode. `strip_parenthesis` takes its first
//!   statement (so `(1; foo).freeze` counts as frozen `1`, as upstream);
//!   the `(begin X)` patterns need exactly one statement.
//! - `immutable_literal?`: Integer/Float/Rational/Imaginary/Symbol/
//!   InterpolatedSymbol/True/False/Nil nodes, and `__LINE__` (an `int` in
//!   Parser). `str`/`dstr` are StringNode and `__FILE__`, and
//!   InterpolatedStringNode; a Parser `dstr` for a multi-line or
//!   concatenated literal has only `str` parts, which both target-Ruby
//!   branches of `frozen_string_literal?` treat as a `str`. The Ruby 3.0+
//!   "uninterpolated" test looks for `begin`/`ivar`/`cvar`/`gvar`
//!   descendants: EmbeddedStatementsNode, or an EmbeddedVariableNode of an
//!   instance, class or global variable. `"#$1"` is an `nth_ref`, so
//!   upstream treats it as uninterpolated; `"#$&"` is a `back_ref` too with
//!   the Prism engine but a `gvar` with the Parser gem.
//! - `regexp`/`range` (Ruby 3.0+): (Interpolated)RegularExpressionNode and
//!   RangeNode.
//! - With the Parser gem (`parser_whitequark`, the default below Ruby 3.3)
//!   a unary sign before an unsigned numeric literal folds into it even
//!   across blanks, comments and newlines (`- 1` is `(int -1)`, `- 1.size`
//!   is `(send (int -1) :size)`), unless the literal is the base of `**`.
//!   Prism has `-@`/`+@` applied to the chain instead; such a call is read
//!   as its receiver, and Parser nodes starting at the literal start at the
//!   sign.
//!
//! [`frozen_string_literal`] is the `FrozenStringLiteral` mixin's
//! `frozen_string_literals_enabled?` with `MagicComment`'s
//! `frozen_string_literal` parsing (Emacs, Vim and simple comments), on
//! the lines before the first non-comment token.

use super::nodes::Kind;
use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node};
use std::cell::OnceCell;
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/RedundantFreeze";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantFreeze),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, src/default corpus repos, edge files (magic comments \
            true/false/yes/absent/late, Emacs/Vim, BOM, CRLF, tabs, __END__, binary/EUC-JP, \
            heredocs, signed literals, op-asgn) under target Ruby 2.7/3.0/3.3/3.4, \
            StringLiteralsFrozenByDefault true/false and ParserEngine \
            parser_whitequark/parser_prism/prism; -a/-A byte-identical.",
};

const MSG: &str = "Do not freeze immutable objects, as freezing them has no effect.";

pub struct RedundantFreeze;

impl super::NativeCop for RedundantFreeze {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            ruby30: config.target_ruby_version() >= 3.0,
            frozen_by_default: config
                .all_cops("StringLiteralsFrozenByDefault")
                .is_some_and(crate::config::Value::truthy),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

pub struct Cfg {
    /// `target_ruby_version >= 3.0`.
    ruby30: bool,
    /// `AllCops: StringLiteralsFrozenByDefault` (Ruby truthiness).
    frozen_by_default: bool,
    /// The AST comes from the Parser gem rather than Prism's translation.
    whitequark: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            frozen_enabled: OnceCell::new(),
            signs: HashMap::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_call_node() {
                w.visit_call_node(&n);
            } else if let Some(n) = node.as_call_operator_write_node() {
                w.visit_call_operator_write_node(&n);
            } else if let Some(n) = node.as_call_or_write_node() {
                w.visit_call_or_write_node(&n);
            } else if let Some(n) = node.as_call_and_write_node() {
                w.visit_call_and_write_node(&n);
            }
        }
        w.offenses
    }
}

struct Walker<'c, 'f, 'a> {
    cfg: &'c Cfg,
    file: &'f super::FileContext<'a>,
    /// `frozen_string_literals_enabled?`, computed on first use.
    frozen_enabled: OnceCell<bool>,
    /// Folded numeric literals (Parser gem): literal start => sign start.
    signs: HashMap<usize, usize>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_, '_> {
    /// One Parser `send` of `freeze` (no `&.`): its receiver, dot, selector
    /// and Prism range.
    fn check(
        &mut self,
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
        range: (usize, usize),
    ) {
        let Some(receiver) = receiver else {
            return;
        };
        let shape = Shape {
            whitequark: self.cfg.whitequark,
        };
        if !(self.immutable_literal(shape, &receiver)
            || shape.operation_produces_immutable_object(&receiver))
        {
            return;
        }
        let (Some(dot), Some(selector)) = (dot, selector) else {
            return;
        };
        let begin = self.signs.get(&range.0).copied().unwrap_or(range.0);
        let edit = Edit {
            begin: dot.start() as usize,
            end: selector.end() as usize,
            replacement: vec![],
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            range.1,
            Some(vec![edit]),
        ));
    }

    fn immutable_literal(&self, shape: Shape, node: &Node<'_>) -> bool {
        shape.view(node, |node| match strip_parenthesis(node) {
            Some(first) => shape.view(&first, |n| self.stripped_immutable_literal(shape, n)),
            None => self.stripped_immutable_literal(shape, node),
        })
    }

    fn stripped_immutable_literal(&self, shape: Shape, node: &Node<'_>) -> bool {
        if is_immutable_literal(node) || self.frozen_string_literal(shape, node) {
            return true;
        }
        self.cfg.ruby30
            && (node.as_regular_expression_node().is_some()
                || node.as_interpolated_regular_expression_node().is_some()
                || node.as_range_node().is_some())
    }

    /// `FrozenStringLiteral#frozen_string_literal?`.
    fn frozen_string_literal(&self, shape: Shape, node: &Node<'_>) -> bool {
        let frozen_string = if self.cfg.ruby30 {
            // `uninterpolated_string? || uninterpolated_heredoc?` (the second
            // implies the first).
            is_str(node)
                || node
                    .as_interpolated_string_node()
                    .is_some_and(|d| !shape.has_interpolation(&d.parts()))
        } else {
            is_str(node) || node.as_interpolated_string_node().is_some()
        };
        frozen_string
            && *self.frozen_enabled.get_or_init(|| {
                frozen_string_literal::frozen_string_literals_enabled(
                    self.file,
                    self.cfg.frozen_by_default,
                )
            })
    }

    /// The `send` inside an `op_asgn`/`or_asgn`/`and_asgn`: from the
    /// receiver through the selector.
    fn check_write(
        &mut self,
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
    ) {
        let (Some(r), Some(s)) = (&receiver, &selector) else {
            return;
        };
        let range = (r.location().start() as usize, s.end() as usize);
        self.check(receiver, dot, selector, range);
    }
}

/// `strip_parenthesis`: the first child of a `begin` with children
/// (`None` leaves the node as it is).
fn strip_parenthesis<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let body = node.as_parentheses_node()?.body()?;
    match body.as_statements_node() {
        Some(s) => s.body().iter().next(),
        None => Some(body),
    }
}

/// The single statement of a `(begin X)`: a parenthesized expression of
/// exactly one statement.
fn paren_single<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let body = node.as_parentheses_node()?.body()?;
    match body.as_statements_node() {
        Some(s) => {
            let list = s.body();
            if list.len() == 1 {
                list.iter().next()
            } else {
                None
            }
        }
        None => Some(body),
    }
}

fn is_numeric_literal(node: &Node<'_>) -> bool {
    node.as_integer_node().is_some()
        || node.as_float_node().is_some()
        || node.as_rational_node().is_some()
        || node.as_imaginary_node().is_some()
}

/// `int` in Parser (`__LINE__` included).
fn is_int(node: &Node<'_>) -> bool {
    node.as_integer_node().is_some() || node.as_source_line_node().is_some()
}

/// `{float int}`.
fn is_float_or_int(node: &Node<'_>) -> bool {
    is_int(node) || node.as_float_node().is_some()
}

/// `str` in Parser (`__FILE__` included).
fn is_str(node: &Node<'_>) -> bool {
    node.as_string_node().is_some() || node.as_source_file_node().is_some()
}

/// `Node#immutable_literal?`: `int float sym dsym true false nil complex
/// rational` (`regopt` is never a receiver).
fn is_immutable_literal(node: &Node<'_>) -> bool {
    is_float_or_int(node)
        || node.as_rational_node().is_some()
        || node.as_imaginary_node().is_some()
        || node.as_symbol_node().is_some()
        || node.as_interpolated_symbol_node().is_some()
        || node.as_true_node().is_some()
        || node.as_false_node().is_some()
        || node.as_nil_node().is_some()
}

/// A prefix `-@`/`+@` (`- x`, not `x.-@`): its sign.
fn prefix_sign<'pr>(call: &CallNode<'pr>) -> Option<Location<'pr>> {
    if !matches!(call.name().as_slice(), b"-@" | b"+@")
        || call.call_operator_loc().is_some()
        || call.arguments().is_some()
        || call.block().is_some()
    {
        return None;
    }
    let msg = call.message_loc()?;
    let recv = call.receiver()?;
    (msg.end() <= recv.location().start()).then_some(msg)
}

/// The numeric literal the Parser gem folds a prefix sign into: the
/// leftmost node of the receiver's call chain, an unsigned numeric literal
/// that is not the base of `**`.
fn folded_literal<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    prefix_sign(call)?;
    let mut cur = call.receiver()?;
    let mut parent_pow = false;
    loop {
        if is_numeric_literal(&cur) {
            let starts_digit = cur
                .location()
                .as_slice()
                .first()
                .is_some_and(u8::is_ascii_digit);
            return (starts_digit && !parent_pow).then_some(cur);
        }
        let c = cur.as_call_node()?;
        let r = c.receiver()?;
        if r.location().start() != c.location().start() {
            return None;
        }
        parent_pow = c.name().as_slice() == b"**" && c.call_operator_loc().is_none();
        cur = r;
    }
}

const ARITH_SHIFT: &[&[u8]] = &[b"+", b"-", b"*", b"**", b"/", b"%", b"<<"];
const ARITH: &[&[u8]] = &[b"+", b"-", b"*", b"**", b"/", b"%"];
const COMPARISON: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b"<", b">"];
const COUNTS: &[&[u8]] = &[b"count", b"length", b"size"];

/// How Prism nodes read as Parser nodes, per parser engine.
#[derive(Clone, Copy)]
struct Shape {
    whitequark: bool,
}

impl Shape {
    /// Calls `f` with the Prism node a Parser node corresponds to: a
    /// prefix sign the Parser gem folds into a literal is read as its
    /// receiver.
    fn view<'pr, R>(self, node: &Node<'pr>, f: impl FnOnce(&Node<'pr>) -> R) -> R {
        if self.whitequark
            && let Some(call) = node.as_call_node()
            && folded_literal(&call).is_some()
            && let Some(r) = call.receiver()
        {
            return f(&r);
        }
        f(node)
    }

    /// Whether a `dstr`'s parts have a `begin`, `ivar`, `cvar` or `gvar`
    /// descendant.
    fn has_interpolation(self, parts: &ruby_prism::NodeList<'_>) -> bool {
        parts.iter().any(|part| {
            if part.as_embedded_statements_node().is_some() {
                return true;
            }
            if let Some(v) = part.as_embedded_variable_node() {
                let v = v.variable();
                return v.as_instance_variable_read_node().is_some()
                    || v.as_class_variable_read_node().is_some()
                    || v.as_global_variable_read_node().is_some()
                    || (self.whitequark && v.as_back_reference_read_node().is_some());
            }
            if let Some(d) = part.as_interpolated_string_node() {
                return self.has_interpolation(&d.parts());
            }
            false
        })
    }

    /// A Parser `send` (not `csend`, not wrapped in a `block`) with its
    /// arguments as Parser counts them (a `&blk` included).
    fn plain_send<'pr>(self, node: &Node<'pr>) -> Option<(CallNode<'pr>, Vec<Node<'pr>>)> {
        let call = self.view(node, Node::as_call_node)?;
        if call.is_safe_navigation() {
            return None;
        }
        let mut args: Vec<Node<'pr>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        match call.block() {
            Some(b) if b.as_block_argument_node().is_some() => args.push(b),
            Some(_) => return None,
            None => {}
        }
        Some((call, args))
    }

    /// `operation_produces_immutable_object?`.
    fn operation_produces_immutable_object(self, node: &Node<'_>) -> bool {
        self.view(node, |node| {
            self.operation_produces_immutable_object_view(node)
        })
    }

    fn operation_produces_immutable_object_view(self, node: &Node<'_>) -> bool {
        if let Some(inner) = paren_single(node)
            && let Some((call, args)) = self.plain_send(&inner)
            && args.len() == 1
        {
            let name = call.name();
            let name = name.as_slice();
            let receiver = call.receiver();
            let recv_float_or_int = receiver
                .as_ref()
                .is_some_and(|r| self.view(r, is_float_or_int));
            // (begin (send {float int} {:+ :- :* :** :/ :% :<<} _))
            if recv_float_or_int && ARITH_SHIFT.contains(&name) {
                return true;
            }
            // (begin (send #numeric_operation? {:+ :- :* :** :/ :%} {float int}))
            if receiver.as_ref().is_some_and(|r| self.numeric_operation(r))
                && ARITH.contains(&name)
                && self.view(&args[0], is_float_or_int)
            {
                return true;
            }
            // (begin (send _ {:== :=== :!= :<= :>= :< :>} _))
            if COMPARISON.contains(&name) {
                return true;
            }
        }
        // (send _ {:count :length :size} ...) and
        // (any_block (send _ {:count :length :size} ...) ...)
        node.as_call_node()
            .is_some_and(|c| !c.is_safe_navigation() && COUNTS.contains(&c.name().as_slice()))
    }

    /// `numeric_operation?`.
    fn numeric_operation(self, node: &Node<'_>) -> bool {
        self.view(node, |node| self.numeric_operation_view(node))
    }

    fn numeric_operation_view(self, node: &Node<'_>) -> bool {
        if is_float_or_int(node) {
            return true;
        }
        if node.as_parentheses_node().is_some() {
            return paren_single(node).is_some_and(|n| self.numeric_operation(&n));
        }
        if let Some((call, args)) = self.plain_send(node) {
            return args.len() == 1
                && ARITH.contains(&call.name().as_slice())
                && call.receiver().is_some_and(|r| self.numeric_operation(&r))
                && self.numeric_operation(&args[0]);
        }
        false
    }
}

impl<'pr> Walker<'_, '_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.cfg.whitequark
            && let Some(lit) = folded_literal(node)
            && let Some(sign) = node.message_loc()
        {
            self.signs
                .insert(lit.location().start() as usize, sign.start() as usize);
        }
        if !node.is_safe_navigation() && node.name().as_slice() == b"freeze" {
            self.check(
                node.receiver(),
                node.call_operator_loc(),
                node.message_loc(),
                send_range(node),
            );
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if !node.is_safe_navigation() && node.read_name().as_slice() == b"freeze" {
            self.check_write(
                node.receiver(),
                node.call_operator_loc(),
                node.message_loc(),
            );
        }
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if !node.is_safe_navigation() && node.read_name().as_slice() == b"freeze" {
            self.check_write(
                node.receiver(),
                node.call_operator_loc(),
                node.message_loc(),
            );
        }
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if !node.is_safe_navigation() && node.read_name().as_slice() == b"freeze" {
            self.check_write(
                node.receiver(),
                node.call_operator_loc(),
                node.message_loc(),
            );
        }
    }
}

/// The `FrozenStringLiteral` mixin's magic comment checks.
pub mod frozen_string_literal {
    use crate::config::regex;
    use std::sync::OnceLock;

    /// `MagicComment#frozen_string_literal` of a specified comment.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Value {
        True,
        False,
        /// Specified, but neither `true` nor `false` (`yes`).
        Other,
    }

    fn re(cell: &'static OnceLock<onig::Regex>, src: &str, opts: i64) -> &'static onig::Regex {
        cell.get_or_init(|| regex::compile(src, opts).expect("built-in regexp compiles"))
    }

    static EMACS: OnceLock<onig::Regex> = OnceLock::new();
    static EMACS_FSL: OnceLock<onig::Regex> = OnceLock::new();
    static VIM: OnceLock<onig::Regex> = OnceLock::new();
    static SIMPLE_FSL: OnceLock<onig::Regex> = OnceLock::new();

    const TOKEN: &str = r"([[:alnum:]\-_]+)";
    const KEYWORD: &str = "frozen[_-]string[_-]literal";

    /// `frozen_string_literal`'s `setting.downcase` against `true`/`false`
    /// (only ASCII letters downcase to them).
    fn coerce(setting: &str) -> Value {
        if setting.eq_ignore_ascii_case("true") {
            Value::True
        } else if setting.eq_ignore_ascii_case("false") {
            Value::False
        } else {
            Value::Other
        }
    }

    /// `MagicComment.parse(line).frozen_string_literal`: `None` when the
    /// line specifies none.
    pub fn parse(line: &str) -> Option<Value> {
        // EmacsComment: `/-\*-(?<token>.+)-\*-/`, tokens split on `;`.
        if let Some(caps) = re(&EMACS, r"-\*-(.+)-\*-", 0).captures(line) {
            let body = caps.at(1).unwrap_or("");
            let pattern = re(&EMACS_FSL, &format!(r"\A{KEYWORD}\s*:\s*{TOKEN}\z"), 0);
            return body
                .split(';')
                .map(ruby_strip)
                .find_map(|t| pattern.captures(t).and_then(|c| c.at(1).map(coerce)));
        }
        // VimComment: cannot specify it.
        if re(&VIM, r"#\s*vim:\s*(.+)", 0).is_match(line) {
            return None;
        }
        // SimpleComment.
        let pattern = re(
            &SIMPLE_FSL,
            &format!(r"\A\s*#\s*{KEYWORD}:\s*{TOKEN}\s*\z"),
            1,
        );
        pattern.captures(line).and_then(|c| c.at(1).map(coerce))
    }

    /// `String#strip`: whitespace and NUL from both ends.
    fn ruby_strip(s: &str) -> &str {
        s.trim_matches(|c: char| matches!(c, '\0' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' '))
    }

    /// `frozen_string_literals_enabled?`: the first leading magic comment
    /// that specifies `frozen_string_literal` decides; without one,
    /// `AllCops: StringLiteralsFrozenByDefault`.
    pub fn frozen_string_literals_enabled(
        file: &super::super::FileContext<'_>,
        frozen_by_default: bool,
    ) -> bool {
        let binary = file.source.encoding().is_binary();
        for line0 in 0..leading_comment_line_count(file) {
            let text = file.source.line_text(line0);
            // A binary buffer's POSIX classes are ASCII-only.
            let text = if binary && !text.is_ascii() {
                std::borrow::Cow::Owned(
                    text.chars()
                        .map(|c| if c.is_ascii() { c } else { '\u{FFFD}' })
                        .collect(),
                )
            } else {
                text
            };
            if let Some(v) = parse(&text) {
                return v == Value::True;
            }
        }
        frozen_by_default
    }

    /// The number of `leading_comment_lines`: the lines before the first
    /// non-comment token's (every line when there is none).
    pub fn leading_comment_line_count(file: &super::super::FileContext<'_>) -> usize {
        let tokens = file.tokens();
        match tokens.as_slice().iter().find(|t| !t.comment()) {
            Some(t) => tokens.line(t) - 1,
            None => file.source.line_count(),
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{Value, parse};

        #[test]
        fn simple_comments() {
            assert_eq!(parse("# frozen_string_literal: true"), Some(Value::True));
            assert_eq!(
                parse("  #  Frozen-String_Literal:FALSE  "),
                Some(Value::False)
            );
            assert_eq!(parse("# frozen_string_literal: yes"), Some(Value::Other));
            assert_eq!(parse("# frozen_string_literal: true # no"), None);
            assert_eq!(parse("# frozen_string_literal : true"), None);
            assert_eq!(parse("# encoding: utf-8"), None);
        }

        #[test]
        fn editor_comments() {
            assert_eq!(
                parse("# -*- coding: utf-8; frozen_string_literal: true -*-"),
                Some(Value::True)
            );
            assert_eq!(parse("# -*- Frozen_string_literal: true -*-"), None);
            assert_eq!(
                parse("x -*- frozen-string-literal : False -*-"),
                Some(Value::False)
            );
            assert_eq!(parse("# -*- encoding: utf-8 -*-"), None);
            assert_eq!(parse("# vim: frozen_string_literal: true"), None);
        }
    }
}
