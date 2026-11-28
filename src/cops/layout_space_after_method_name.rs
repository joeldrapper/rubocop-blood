//! `Layout/SpaceAfterMethodName`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `def`/`defs` whose `args` node is
//! parenthesized (`args.parenthesized_call?`, i.e. `loc.begin` is `(`): the
//! one character before that `(` must not be a space. The offense is that
//! character, corrected by removing it.
//!
//! In Prism both `def` and `defs` are a `DefNode` (`defs` has a receiver),
//! endless ones included, and the `(` of Parser's `args` is the node's
//! `lparen_loc` (present for `def foo()` too, whose `args` is empty but
//! delimited).
//!
//! No tokens: the cop and `RangeHelp#range_between` only use node locations
//! and the source. A space is one byte in every encoding Ruby source can
//! use, so the byte before the `(` is upstream's character before it.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Visit};

pub const COP_NAME: &str = "Layout/SpaceAfterMethodName";

const MSG: &str = "Do not put a space between a method name and the opening parenthesis.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceAfterMethodName),
    notes: "0 diffs incl. -a/-A: spec corpus (3 offenses), corpus default + Ruby 2.7/3.3/3.4/AutoCorrect-off variants, edge cases (operators, setters, defs, endless, multiline args, CRLF, BOM, multibyte; 52 offenses)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceAfterMethodName;

struct Settings;

impl super::NativeCop for SpaceAfterMethodName {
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

    /// 0 diffs with `-a` and `-A` (spec corpus, corpus, edge cases).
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
    /// `on_def` / `on_defs`.
    fn check_def(&mut self, node: &DefNode<'_>) {
        // `return unless args.parenthesized_call?`
        let Some(lparen) = node.lparen_loc() else {
            return;
        };
        // `pos_before_left_paren = range_between(expr.begin_pos - 1, expr.begin_pos)`
        let end = lparen.start() as usize;
        let Some(begin) = end.checked_sub(1) else {
            return;
        };
        // `return unless pos_before_left_paren.source.start_with?(' ')`
        if self.src[begin] != b' ' {
            return;
        }
        // Each `def` has its own `(`, so no range is reported twice.
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            // `corrector.remove(pos_before_left_paren)`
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

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.check_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}
