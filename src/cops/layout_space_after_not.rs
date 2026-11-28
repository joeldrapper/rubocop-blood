//! `Layout/SpaceAfterNot`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send` of `!` that is a
//! `prefix_bang?` (selector `!`, so not `not foo`) where the receiver starts
//! more than one character after the node (`whitespace_after_operator?`),
//! unless the receiver is a unary `~` (removing the gap would make `!~`). The
//! offense is the whole `!` send; the correction removes everything between
//! the `!` and the receiver (spaces, newlines, comments alike).
//!
//! In Prism the sends are the `CallNode`s named `!` with a receiver. Their
//! `message_loc` tells the forms apart: `!foo` and `foo.!` have `!` (the
//! latter's receiver starts the node, so it never has a gap), `not foo` has
//! `not`. `foo&.!` is a `csend`, which upstream does not handle
//! (`on_csend` is not aliased); its receiver starts the node too.
//!
//! No tokens: only node locations are used.

use crate::cops::util;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Layout/SpaceAfterNot";

const MSG: &str = "Do not leave space between `!` and its argument.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceAfterNot),
    notes: "0 diffs incl. -a/-A: spec corpus (5 offenses), 5 default repos (22), config variants (AutoCorrect/Severity), edge cases (42: not, foo.!, &., ~, newline/comment gap, CRLF, BOM, multibyte, heredoc)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceAfterNot;

struct Settings;

impl super::NativeCop for SpaceAfterNot {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker { offenses: vec![] };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker {
    offenses: Vec<Offense>,
}

impl Checker {
    /// `on_send` (restricted to `!`).
    fn check(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() != b"!" || node.is_safe_navigation() {
            return;
        }
        // `prefix_bang?`: `negation_method?` (a receiver) and selector `!`.
        let Some(receiver) = node.receiver() else {
            return;
        };
        let Some(selector) = node.message_loc().filter(|m| m.as_slice() == b"!") else {
            return;
        };
        let begin = node.location().start() as usize;
        let receiver_begin = receiver.location().start() as usize;
        // `whitespace_after_operator?` compares character offsets; a gap of
        // more than one character is more than one byte, and a one-character
        // gap is the one-byte `!` itself.
        if receiver_begin - begin <= 1 || unary_tilde(&receiver) {
            return;
        }
        self.offenses.push(util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            node.location().end() as usize,
            // `corrector.remove(range_between(selector.end_pos,
            // receiver.source_range.begin_pos))`.
            Some(vec![Edit {
                begin: selector.end() as usize,
                end: receiver_begin,
                replacement: vec![],
                replacement_json: None,
            }]),
        ));
    }
}

/// `unary_tilde?`: a `send` (not `csend`) of `~` that is a `unary_operation?`
/// (its selector starts the node, as in `~foo`, not `foo.~`).
fn unary_tilde(receiver: &Node<'_>) -> bool {
    let Some(call) = receiver.as_call_node() else {
        return false;
    };
    call.name().as_slice() == b"~"
        && !call.is_safe_navigation()
        && call
            .message_loc()
            .is_some_and(|m| m.start() == call.location().start())
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}
