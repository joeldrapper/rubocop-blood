//! `Lint/AmbiguousOperatorPrecedence`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks, both reporting a node whose
//! direct parent binds less tightly. Parser-vs-Prism mapping:
//!
//! * `on_send` (no `on_csend`): a CallNode named one of `PRECEDENCE`'s
//!   operators with no `call_operator_loc` (`loc.dot`: `.`, `&.` and `::`;
//!   an operator call without one can't be `parenthesized?`). Its Parser
//!   parent is a CallNode it is the receiver or a direct argument of (a block
//!   body, block-pass, splat or keyword hash puts another node in between),
//!   or an AndNode/OrNode it is `left`/`right` of. `operator?(parent)` is a
//!   `send` (no `&.`, dot or not) named in `PRECEDENCE`, or an `and`/`or`,
//!   whose `operator` is `&&`/`||` (in `PRECEDENCE`) or `and`/`or` (not, so
//!   never an offense).
//! * `on_and`: an AndNode (`&&` or `and`) that is `left`/`right` of an
//!   OrNode. A parenthesized one is a ParenthesesNode's child (Parser's
//!   `begin`), so never one.
//!
//! The checks run at the parent; the offenses are sorted into the
//! commissioner's pre-order (start, then outermost first). The offense and
//! `corrector.wrap(node, '(', ')')` cover the whole node (`location()`, which
//! is Parser's expression for an operator call: it never has a literal
//! block).

use super::nodes::Kind;
use super::util::offense;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{AndNode, CallNode, Node, OrNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/AmbiguousOperatorPrecedence";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AmbiguousOperatorPrecedence),
    notes: "0 diffs: spec corpus, corpus (default config), enabled-only config, \
            edge cases (CRLF, BOM, multibyte, heredocs, comments, `&.`, `and`/`or`, \
            dotted operators); autocorrect -a/-A on the spec corpus and \
            rails/mastodon/sinatra/discourse, edge cases, with Style/LineEndConcatenation",
};

const MSG: &str = "Wrap expressions with varying precedence with parentheses to avoid ambiguity.";

/// `PRECEDENCE`: tightest first.
const PRECEDENCE: &[&[&[u8]]] = &[
    &[b"**"],
    &[b"*", b"/", b"%"],
    &[b"+", b"-"],
    &[b"<<", b">>"],
    &[b"&"],
    &[b"|", b"^"],
    &[b"&&"],
    &[b"||"],
];

pub struct AmbiguousOperatorPrecedence;

impl super::NativeCop for AmbiguousOperatorPrecedence {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(AmbiguousOperatorPrecedence))
    }
}

impl super::ConfiguredCop for AmbiguousOperatorPrecedence {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            found: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::AndNode, Kind::OrNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                w.on_call(&node);
            } else if let Some(node) = node.as_and_node() {
                w.on_and(&node);
            } else if let Some(node) = node.as_or_node() {
                w.on_or(&node);
            }
        }
        // Pre-order, as the commissioner adds them; one per range
        // (`current_offense_locations`).
        w.found.sort_by_key(|&(b, e)| (b, std::cmp::Reverse(e)));
        let mut seen = HashSet::new();
        w.found
            .into_iter()
            .filter(|r| seen.insert(*r))
            .map(|(b, e)| {
                let mut o = offense(COP_NAME, Severity::Warning, MSG.to_string(), b, e, None);
                // `autocorrect`: `corrector.wrap(node, '(', ')')`.
                let mut c = Corrector::new(file.source.raw.len());
                o.correctable = c.wrap(b, e, "(", ")").is_ok();
                o.corrector = o.correctable.then_some(c);
                o
            })
            .collect()
    }
}

/// `precedence`: the operator's index in `PRECEDENCE`.
fn precedence(op: &[u8]) -> Option<usize> {
    PRECEDENCE.iter().position(|ops| ops.contains(&op))
}

/// The `on_send` node: an operator call without a dot (and so neither
/// `parenthesized?` nor a `csend`), with its precedence.
fn operator_send(node: &Node<'_>) -> Option<usize> {
    let call = node.as_call_node()?;
    if call.call_operator_loc().is_some() {
        return None;
    }
    precedence(call.name().as_slice())
}

struct Walker<'s> {
    src: &'s [u8],
    found: Vec<(usize, usize)>,
}

impl Walker<'_> {
    fn range(node: &Node<'_>) -> (usize, usize) {
        let l = node.location();
        (l.start() as usize, l.end() as usize)
    }

    /// `on_send` for `child`, whose parent's operator has precedence
    /// `parent` (`greater_precedence?(node, parent)`).
    fn check_send(&mut self, child: &Node<'_>, parent: Option<usize>) {
        if let (Some(node), Some(parent)) = (operator_send(child), parent)
            && parent > node
        {
            self.found.push(Self::range(child));
        }
    }

    /// `operator_name` of an `and`/`or`: its `loc.operator` source.
    fn keyword_precedence(&self, op: ruby_prism::Location<'_>) -> Option<usize> {
        precedence(&self.src[op.start() as usize..op.end() as usize])
    }
}

impl Walker<'_> {
    fn on_call(&mut self, node: &CallNode<'_>) {
        // `operator?(parent)`: a `send` (not a `csend`) named in `PRECEDENCE`.
        if !node.is_safe_navigation()
            && let Some(parent) = precedence(node.name().as_slice())
        {
            if let Some(r) = node.receiver() {
                self.check_send(&r, Some(parent));
            }
            if let Some(args) = node.arguments() {
                for a in args.arguments().iter() {
                    self.check_send(&a, Some(parent));
                }
            }
        }
    }

    fn on_and(&mut self, node: &AndNode<'_>) {
        let parent = self.keyword_precedence(node.operator_loc());
        self.check_send(&node.left(), parent);
        self.check_send(&node.right(), parent);
    }

    fn on_or(&mut self, node: &OrNode<'_>) {
        let parent = self.keyword_precedence(node.operator_loc());
        for child in [node.left(), node.right()] {
            self.check_send(&child, parent);
            // `on_and`: an `and` whose parent is an `or`.
            if child.as_and_node().is_some() {
                self.found.push(Self::range(&child));
            }
        }
    }
}
