//! `Layout/EmptyLinesAroundModuleBody` (rubocop 1.92.3), through the
//! [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body) mixin.
//!
//! Upstream's `on_module` calls `check(node, node.body)` with no adjusted
//! first line, so the check starts at the `module` keyword's line even when
//! the constant path spans several lines. Parser's `module` is Prism's
//! `ModuleNode`; its location runs from the `module` keyword to `end`, as
//! Parser's expression does, so `single_line?` and the first and last
//! lines come from it. `ModuleNode#body` is `None`, a `StatementsNode`, or
//! an implicit `BeginNode` for a body with `rescue`/`ensure`, which
//! [`Body::from_prism`] maps onto Parser's body node.

use super::mixins::empty_lines_around_body::{Body, Checker, Style, Target, first_line, last_line};
use super::nodes::Kind;
use crate::offense::Offense;

pub const COP_NAME: &str = "Layout/EmptyLinesAroundModuleBody";
/// `KIND`.
const KIND: &str = "module";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundModuleBody),
    status: super::Status::Verified,
    notes: "Through the shared `EmptyLinesAroundBody` mixin port (`src/cops/mixins/empty_lines_around_body.rs`). zero diffs: spec corpus, 5 repos src/default, rubocop spec suite, all 4 EnforcedStyles (empty_lines, empty_lines_except_namespace, empty_lines_special, no_empty_lines) on the default repos, -a/-A on the 5 repos, the spec mini corpus, rails/mastodon under the 3 non-default styles and hand-written edges (namespaces, access modifiers/deferred defs, rescue/ensure bodies, multi-line constant paths, leading-dot chains, heredocs, directives, CRLF, BOM, Latin-1, Shift_JIS, binary, __END__, numblock/`it`) at Ruby 2.7 and 3.4; beginning_only/ending_only are rejected by config validation as upstream",
};

pub struct EmptyLinesAroundModuleBody;

struct Settings {
    style: Style,
}

impl super::NativeCop for EmptyLinesAroundModuleBody {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `SupportedStyles: [empty_lines, empty_lines_except_namespace,
        // empty_lines_special, no_empty_lines]`.
        let style = Style::from_config(
            cop_config,
            &[
                Style::NoEmptyLines,
                Style::EmptyLines,
                Style::EmptyLinesExceptNamespace,
                Style::EmptyLinesSpecial,
            ],
        )?;
        Ok(Box::new(Settings { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let mut checker = Checker::new(file, COP_NAME, KIND, self.style);
        // `on_module(node)`.
        for (_, node) in file.nodes().of(Kind::ModuleNode) {
            let node = node.as_module_node().unwrap();
            let loc = node.location();
            let first = first_line(src, &loc);
            let last = last_line(src, &loc);
            let target = Target {
                first_line: first,
                last_line: last,
                single_line: first == last,
            };
            let body = Body::from_prism(src, node.body());
            checker.check(target, body.as_ref(), None);
        }
        checker.into_offenses()
    }
}

#[cfg(test)]
mod tests;
