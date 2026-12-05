//! `Layout/EmptyLinesAroundBeginBody` (rubocop 1.92.3), through the
//! [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body) mixin.
//!
//! Upstream's `on_kwbegin` calls `check(node, nil)` and overrides `style`
//! with `:no_empty_lines`, so the cop has no options. Parser's `kwbegin` is
//! Prism's explicit `BeginNode` (one with a `begin` keyword), whatever it
//! holds (`rescue`/`else`/`ensure`, nothing) and wherever it is (the body of
//! a `begin ... end while`, an endless `def`, another `begin`). Its source
//! range runs from `begin` to `end`, so `single_line?` compares their lines.
//! A `nil` body is never a valid body under `no_empty_lines`, and the body
//! is never read otherwise, so the begin's contents do not matter: the
//! line after `begin` and the line before `end` are checked for emptiness.

use super::mixins::empty_lines_around_body::{Checker, Style, Target, first_line, last_line};
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{BeginNode, Visit};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundBeginBody";
/// `KIND`.
const KIND: &str = "`begin`";

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundBeginBody),
    status: super::Status::Ported,
    notes: "Through the shared `EmptyLinesAroundBody` mixin port (`src/cops/mixins/empty_lines_around_body.rs`).",
    ..super::Cop::BRIDGE
};

pub struct EmptyLinesAroundBeginBody;

struct Settings;

impl super::NativeCop for EmptyLinesAroundBeginBody {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `def style; :no_empty_lines; end`: `EnforcedStyle` is not read.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor {
            src: file.source,
            checker: Checker::new(file, COP_NAME, KIND, Style::NoEmptyLines),
        };
        v.visit(&file.parse.node());
        v.checker.into_offenses()
    }
}

struct Visitor<'a, 'f> {
    src: &'a SourceFile,
    checker: Checker<'a, 'f>,
}

impl<'pr> Visit<'pr> for Visitor<'_, '_> {
    /// `on_kwbegin(node)`: `check(node, nil)`.
    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if node.begin_keyword_loc().is_some() {
            let loc = node.location();
            let first = first_line(self.src, &loc);
            let last = last_line(self.src, &loc);
            let target = Target {
                first_line: first,
                last_line: last,
                single_line: first == last,
            };
            self.checker.check(target, None, None);
        }
        ruby_prism::visit_begin_node(self, node);
    }
}

#[cfg(test)]
mod tests;
