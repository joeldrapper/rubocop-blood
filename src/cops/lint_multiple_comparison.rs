//! `Lint/MultipleComparison`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, on every `send` to `<`, `>`, `<=` or
//! `>=` (no `on_csend`):
//!
//! ```text
//! (send (send _ {:< :> :<= :>=} $_) {:< :> :<= :>=} _)
//! ```
//!
//! skips it when the captured center is a `send` to `&`, `|` or `^`, and
//! otherwise flags the outer send, replacing the center with
//! `"#{center.source} && #{center.source}"`. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode without `&.` (`csend` is a safe-navigation
//!   CallNode, matched by neither the outer nor the inner `send`).
//! * Each send must have exactly one argument in Parser's sense: Prism's
//!   `arguments` plus a block-pass (`&blk`, a BlockArgumentNode in
//!   `block`), which counts as an argument (and can be the center).
//! * The inner send is the outer call's receiver as such: a parenthesized
//!   receiver is a `begin` (ParenthesesNode), and an inner call with a
//!   literal block is a Parser `block` node, so neither matches.
//! * The outer call may carry a literal block: Parser calls `on_send` on the
//!   `send` inside the `block`, so the offense covers `util::send_range`.
//! * The center is skipped only when it is a Parser `send` (a non-`&.`
//!   CallNode without a literal block) named `&`, `|` or `^`.

use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/MultipleComparison";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultipleComparison),
    notes: "spec corpus, 5 repos own+default config, autocorrect a/A on repos and specs: 0 diffs",
};

const MSG: &str = "Use the `&&` operator to compare multiple values.";

const COMPARISON_METHODS: &[&[u8]] = &[b"<", b">", b"<=", b">="];
const SET_OPERATION_OPERATORS: &[&[u8]] = &[b"&", b"|", b"^"];

pub struct MultipleComparison;

pub struct Cfg;

impl super::NativeCop for MultipleComparison {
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            source: file.source,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s> {
    source: &'s crate::source::SourceFile,
    offenses: Vec<Offense>,
}

/// `(send _ {:< :> :<= :>=} $_)`: a non-`&.` comparison call with exactly
/// one Parser argument, which is returned.
fn comparison_send<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if call.is_safe_navigation() || !COMPARISON_METHODS.contains(&call.name().as_slice()) {
        return None;
    }
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call
        .block()
        .filter(|b| b.as_block_argument_node().is_some())
    {
        args.push(b);
    }
    if args.len() == 1 { args.pop() } else { None }
}

fn set_operation_send(node: &Node<'_>) -> bool {
    node.as_call_node().is_some_and(|c| {
        !c.is_safe_navigation()
            && c.block().is_none_or(|b| b.as_block_node().is_none())
            && SET_OPERATION_OPERATORS.contains(&c.name().as_slice())
    })
}

impl Walker<'_> {
    fn on_send(&mut self, call: &CallNode<'_>) {
        if comparison_send(call).is_none() {
            return;
        }
        let Some(inner) = call.receiver().and_then(|r| r.as_call_node()) else {
            return;
        };
        if inner.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        let Some(center) = comparison_send(&inner) else {
            return;
        };
        if set_operation_send(&center) {
            return;
        }
        let loc = center.location();
        let (cb, ce) = (loc.start() as usize, loc.end() as usize);
        // `center.source`: Parser's buffer text (UTF-8, CRLF as LF).
        let mut text = Vec::new();
        self.source.buffer_bytes(cb, ce, &mut text);
        let mut replacement = text.clone();
        replacement.extend_from_slice(b" && ");
        replacement.extend_from_slice(&text);
        let (begin, end) = send_range(call);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin: cb,
                end: ce,
                replacement,
                replacement_json: None,
            }]),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
