//! `Layout/SpaceInsideRangeLiteral`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) hooks `on_irange` and `on_erange` (not the
//! flip-flops) and looks at the gap between the range's begin and its
//! operator and the gap between the operator and its end. A gap of only
//! whitespace (`/\A\s+\z/`) is a space; the range is an offense unless every
//! space it has is a line break right after the operator. The correction
//! removes every space.
//!
//! In Prism the ranges are the `RangeNode`s: value ranges, beginless and
//! endless ones, and range patterns (`in 1..2`), which Parser also builds as
//! `irange`/`erange`. A range in a condition is a `FlipFlopNode` in Prism,
//! where Parser's `check_condition` turns it into an `iflipflop`/`eflipflop`,
//! so neither is checked.
//!
//! No tokens: the cop and `RangeHelp#range_between` only use node locations
//! and the source.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{RangeNode, Visit};

pub const COP_NAME: &str = "Layout/SpaceInsideRangeLiteral";

const MSG: &str = "Space inside range literal.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceInsideRangeLiteral),
    notes: "0 diffs incl. -a/-A: spec corpus (8 offenses), 5 repos (4), -c variant, edge cases (flip-flops, patterns, case/when, CRLF, BOM, multibyte, heredocs; 50)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceInsideRangeLiteral;

struct Settings;

impl super::NativeCop for SpaceInsideRangeLiteral {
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
        let mut v = Checker {
            src: &file.source.raw,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `check`. Every range node has its own location, so no offense range
    /// repeats.
    fn check(&mut self, node: &RangeNode<'_>) {
        let operator = node.operator_loc();
        let (op_begin, op_end) = (operator.start() as usize, operator.end() as usize);
        // space_before / space_after
        let spaces: Vec<(usize, usize)> = [
            node.left()
                .and_then(|left| self.whitespace_range(left.location().end() as usize, op_begin)),
            node.right()
                .and_then(|right| self.whitespace_range(op_end, right.location().start() as usize)),
        ]
        .into_iter()
        .flatten()
        .collect();
        if spaces
            .iter()
            .all(|&space| self.line_break_after_operator(space, op_end))
        {
            return;
        }
        let loc = node.location();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            correctable: true,
            // corrector.remove(space) for each space
            edits: spaces
                .into_iter()
                .map(|(begin, end)| Edit {
                    begin,
                    end,
                    replacement: vec![],
                    replacement_json: None,
                })
                .collect(),
            ..Offense::default()
        });
    }

    /// `line_break_after_operator?`: the space starts at the operator's end
    /// with a newline. Upstream's buffer has `\r\n` normalized to `\n`.
    fn line_break_after_operator(&self, (begin, end): (usize, usize), op_end: usize) -> bool {
        let space = &self.src[begin..end];
        begin == op_end && (space.starts_with(b"\n") || space.starts_with(b"\r\n"))
    }

    /// `whitespace_range`: the range, if it is non-empty and all Ruby `\s`
    /// (ASCII space, `\t`, `\n`, `\v`, `\f`, `\r`).
    fn whitespace_range(&self, begin: usize, end: usize) -> Option<(usize, usize)> {
        (end > begin
            && self.src[begin..end]
                .iter()
                .all(|b| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')))
        .then_some((begin, end))
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    /// `on_irange` / `on_erange`.
    fn visit_range_node(&mut self, node: &RangeNode<'pr>) {
        self.check(node);
        ruby_prism::visit_range_node(self, node);
    }
}
