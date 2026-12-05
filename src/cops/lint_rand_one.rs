//! `Lint/RandOne`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `send` (not `csend`: there
//! is no `on_csend` alias) matching
//! `(send {(const {nil? cbase} :Kernel) nil?} :rand {(int {-1 1}) (float {-1.0 1.0})})`,
//! with the send's source in the message. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode named `rand` without `&.`; `Kernel::rand(1)`
//!   is a `send` too. The receiver is absent, `Kernel` (ConstantReadNode) or
//!   `::Kernel` (ConstantPathNode without a parent).
//! * Exactly one Parser argument: Prism's `arguments` holds one node and
//!   `block` is not a BlockArgumentNode (`&blk` is a second argument in
//!   Parser). A literal block (`rand(1) { }`) wraps the send in a Parser
//!   `block` node; the send still matches, and the offense covers the send
//!   without the block (`util::send_range`).
//! * `(int v)`: an IntegerNode; a `__LINE__` (SourceLineNode), which
//!   RuboCop's builder emits as `(int line)`; or a sign, any whitespace or
//!   comments, then an unsigned numeric literal (`- 1`, `-\n1`), which
//!   Parser's lexer folds into one literal (`tUNARY_NUM`) while Prism keeps
//!   a `-@`/`+@` CallNode on it. A sign before a signed literal (`-+1`,
//!   `- -1`) is not folded by Parser either, so the literal must start with
//!   a digit. Only parser_whitequark folds; the parser_prism translation
//!   (the default from Ruby 3.3) keeps the `-@`/`+@` send, so `rand(- 1)`
//!   is not an offense there.
//! * `(float v)`: a FloatNode, or the same folded sign on one. Values
//!   compare with `==` (`1e0`, `1.0000000000000001` are `1.0`).
//! * The message is `node.source`: the send's text, CRLF as LF.

use super::util::{is_global_const, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/RandOne";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RandOne),
    notes: "0 diffs: spec corpus, 5 repos own+default config, edge cases at \
            TargetRubyVersion 2.7 (parser_whitequark), 3.3 and 3.4 incl. CRLF, \
            Shift_JIS/Latin-1/binary, BOM, invalid UTF-8; no options, no autocorrect",
};

pub struct RandOne;

pub struct Cfg;

impl super::NativeCop for RandOne {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// Whether Parser folds a spaced sign into the literal (`- 1`); the
    /// parser_prism translation keeps the `-@` send, as Prism does.
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// The numeric value of a Parser `int`/`float` literal, when it is ±1.
fn is_plus_minus_one(node: &Node<'_>, file: &super::FileContext<'_>, whitequark: bool) -> bool {
    if let Some(i) = node.as_integer_node() {
        let value = i.value();
        let (_, digits) = value.to_u32_digits();
        let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
        return len == 1 && digits[0] == 1;
    }
    if let Some(f) = node.as_float_node() {
        let v = f.value();
        return v == 1.0 || v == -1.0;
    }
    if node.as_source_line_node().is_some() {
        return file
            .source
            .line_index()
            .line_of(node.location().start() as usize)
            == 0;
    }
    if let Some(c) = node.as_call_node().filter(|_| whitequark) {
        return folded_sign_literal(&c).is_some_and(|lit| is_plus_minus_one(&lit, file, false));
    }
    false
}

/// `- 1`/`+ 1.0`: a unary sign before an unsigned integer or float literal,
/// which Parser folds into the literal. Returns the literal.
fn folded_sign_literal<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    let r = call.receiver()?;
    let numeric = r.as_integer_node().is_some() || r.as_float_node().is_some();
    let sign = matches!(call.name().as_slice(), b"-@" | b"+@");
    let digit_first = r
        .location()
        .as_slice()
        .first()
        .is_some_and(u8::is_ascii_digit);
    (numeric
        && sign
        && digit_first
        && call.call_operator_loc().is_none()
        && call.arguments().is_none()
        && call.block().is_none()
        && call.location().start() < r.location().start())
    .then_some(r)
}

impl Walker<'_, '_> {
    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"rand" || call.is_safe_navigation() {
            return;
        }
        if call
            .receiver()
            .is_some_and(|r| !is_global_const(&r, &[b"Kernel"]))
        {
            return;
        }
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let arg = args.iter().next().expect("one argument");
        if !is_plus_minus_one(&arg, self.file, self.whitequark) {
            return;
        }
        let (begin, end) = send_range(call);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let source = self.file.source.text(begin, end);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("`{source}` always returns `0`. Perhaps you meant `rand(2)` or `rand`?"),
            begin,
            end,
            None,
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
