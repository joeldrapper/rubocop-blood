//! `Lint/SafeNavigationWithEmpty`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(if (csend !csend :empty?) ...)` in
//! `on_if`, flags the condition and replaces it with
//! `"#{receiver.source} && #{receiver.source}.empty?"`. Parser-vs-Prism
//! mapping:
//!
//! * Parser `if` = Prism IfNode (keyword, modifier, ternary, `elsif`) and
//!   UnlessNode. An IfNode/UnlessNode that is an InNode's pattern is
//!   Parser's `if_guard`/`unless_guard`, not an `if`, so it is skipped
//!   (its children are still walked).
//! * `(csend !csend :empty?)` = a CallNode called with `&.`, named `empty?`,
//!   with no arguments (Parser's arguments include a block-pass, so `&blk`
//!   rules it out) and no literal block (Parser wraps that in a `block`
//!   node). Empty parentheses `foo&.empty?()` still match. A parenthesized
//!   condition is a `begin` (ParenthesesNode) and does not match.
//! * `!csend` on the receiver: the receiver is not a CallNode called with
//!   `&.` and without a literal block (one with a literal block is a Parser
//!   `block` node, which matches).
//! * The offense range is the CallNode's location (no block, so it is the
//!   Parser `csend` expression). `receiver.source` is Parser's buffer text,
//!   in which `\r\n` reads as `\n`.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{IfNode, InNode, Node, UnlessNode, Visit};

pub const COP_NAME: &str = "Lint/SafeNavigationWithEmpty";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SafeNavigationWithEmpty),
    notes: "Verified: spec corpus, 5 repos (own + default config), autocorrect -a/-A on rails/mastodon/discourse and specs. No options.",
};

const MSG: &str = "Avoid calling `empty?` with the safe navigation operator in conditionals.";

pub struct SafeNavigationWithEmpty;

pub struct Cfg;

impl super::NativeCop for SafeNavigationWithEmpty {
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
            src: &file.source.raw,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

/// A Parser `csend`: a call with `&.` and no literal block.
fn is_csend(node: &Node<'_>) -> bool {
    node.as_call_node().is_some_and(|c| {
        c.is_safe_navigation() && !c.block().is_some_and(|b| b.as_block_node().is_some())
    })
}

impl Walker<'_> {
    fn on_if(&mut self, cond: &Node<'_>) {
        let Some(call) = cond.as_call_node() else {
            return;
        };
        if !call.is_safe_navigation()
            || call.name().as_slice() != b"empty?"
            || call.arguments().is_some()
            || call.block().is_some()
        {
            return;
        }
        let Some(receiver) = call.receiver() else {
            return;
        };
        if is_csend(&receiver) {
            return;
        }
        let loc = call.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let rl = receiver.location();
        let recv = buffer_text(&self.src[rl.start() as usize..rl.end() as usize]);
        let mut replacement = recv.clone();
        replacement.extend_from_slice(b" && ");
        replacement.extend_from_slice(&recv);
        replacement.extend_from_slice(b".");
        replacement.extend_from_slice(call.name().as_slice());
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        ));
    }
}

/// Source text as Parser's buffer holds it (`\r\n` normalized to `\n`).
fn buffer_text(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n') {
            i += 1;
            continue;
        }
        out.push(raw[i]);
        i += 1;
    }
    out
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.on_if(&node.predicate());
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_if(&node.predicate());
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        // `in pattern if guard`: the IfNode/UnlessNode is Parser's guard.
        let pattern = node.pattern();
        if let Some(g) = pattern.as_if_node() {
            ruby_prism::visit_if_node(self, &g);
        } else if let Some(g) = pattern.as_unless_node() {
            ruby_prism::visit_unless_node(self, &g);
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}
