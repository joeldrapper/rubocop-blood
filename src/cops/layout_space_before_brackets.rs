//! `Layout/SpaceBeforeBrackets`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send` (not `csend`: the cop has
//! no `on_csend`) of `[]` or `[]=` without a `loc.dot`, i.e. the index forms
//! `recv[i]` and `recv[i] = v`, and reports the gap between the end of the
//! receiver and the selector (`[...]`, which begins at the `[`) when there is
//! one, corrected by removing it.
//!
//! In Prism those sends are the `CallNode`s named `[]`/`[]=` without a call
//! operator, plus the `(send recv :[] ...)` Parser builds inside
//! `recv[i] += v` / `||=` / `&&=` (`Index{Operator,Or,And}WriteNode`) and the
//! `(send recv :[]= ...)` it builds for `recv[i], b = ...` /
//! `rescue => recv[i]` / `for recv[i] in` targets (`IndexTargetNode`). `foo
//! [1]` with `foo` not a local variable is a call with an array argument in
//! both parsers, so it never gets here.
//!
//! No tokens: the cop and `RangeHelp#range_between` only use node locations.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, IndexTargetNode,
    Location, Node, Visit,
};

pub const COP_NAME: &str = "Layout/SpaceBeforeBrackets";

const MSG: &str = "Remove the space before the opening brackets.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&SpaceBeforeBrackets),
    notes: "0 diffs incl. -a/-A: spec corpus (7 offenses), 5 repos, edge cases (62: op-assign, masgn/for/rescue targets, CRLF, BOM) on Ruby 3.3/3.4; 1 diff on Ruby <= 3.1: Parser reads a first `_1 [0]` as a call",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceBeforeBrackets;

struct Settings;

impl super::NativeCop for SpaceBeforeBrackets {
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
    /// `on_send` for an index send without a dot: `selector` is its
    /// `loc.selector` (from the `[` to the `]`).
    fn check(&mut self, receiver: Option<Node<'_>>, selector: Option<Location<'_>>) {
        let (Some(receiver), Some(selector)) = (receiver, selector) else {
            return;
        };
        // `receiver_end_pos >= selector_begin_pos`
        let begin = receiver.location().end() as usize;
        let end = selector.start() as usize;
        if begin >= end {
            return;
        }
        // `range_between(receiver_end_pos, selector_begin_pos)`, removed.
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: vec![],
                replacement_json: None,
            }],
            ..Offense::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // `RESTRICT_ON_SEND = %i[[] []=]`; `return if node.loc.dot` (which
        // also leaves out every `csend`).
        let name = node.name().as_slice();
        if (name == b"[]" || name == b"[]=") && node.call_operator_loc().is_none() {
            self.check(node.receiver(), node.opening_loc());
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        if node.call_operator_loc().is_none() {
            self.check(node.receiver(), Some(node.opening_loc()));
        }
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        if node.call_operator_loc().is_none() {
            self.check(node.receiver(), Some(node.opening_loc()));
        }
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        if node.call_operator_loc().is_none() {
            self.check(node.receiver(), Some(node.opening_loc()));
        }
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        self.check(Some(node.receiver()), Some(node.opening_loc()));
        ruby_prism::visit_index_target_node(self, node);
    }
}
