//! `Layout/EmptyLinesAroundClassBody` (rubocop 1.92.3), through the
//! [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body) mixin.
//!
//! Upstream's `on_class` calls `check(node, node.body, adjusted_first_line:
//! node.parent_class&.last_line)`, and `on_sclass` calls `check(node,
//! node.body)`. In Prism those are `ClassNode` (with its `superclass`) and
//! `SingletonClassNode`; both span from `class` to `end`, so
//! `single_line?` compares those lines. Every `EnforcedStyle` is native.

use super::mixins::empty_lines_around_body::{Body, Checker, Style, Target, first_line, last_line};
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{ClassNode, Location, Node, SingletonClassNode, Visit};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundClassBody";
/// `KIND`.
const KIND: &str = "class";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundClassBody),
    status: super::Status::Ported,
    notes: "Through the shared `EmptyLinesAroundBody` mixin port (`src/cops/mixins/empty_lines_around_body.rs`).",
};

pub struct EmptyLinesAroundClassBody;

struct Settings {
    style: Style,
}

impl super::NativeCop for EmptyLinesAroundClassBody {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = Style::from_config(
            cop_config,
            &[
                Style::NoEmptyLines,
                Style::EmptyLines,
                Style::EmptyLinesExceptNamespace,
                Style::EmptyLinesSpecial,
                Style::BeginningOnly,
                Style::EndingOnly,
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
        let mut v = Visitor {
            src: file.source,
            checker: Checker::new(file, COP_NAME, KIND, self.style),
        };
        v.visit(&file.parse.node());
        v.checker.into_offenses()
    }
}

struct Visitor<'a, 'f> {
    src: &'a SourceFile,
    checker: Checker<'a, 'f>,
}

impl Visitor<'_, '_> {
    /// `check(node, node.body, adjusted_first_line:)` for a `class` or
    /// `sclass` spanning `loc`.
    fn check(&mut self, loc: Location<'_>, body: Option<Node<'_>>, adjusted: Option<usize>) {
        let src = self.src;
        let first = first_line(src, &loc);
        let last = last_line(src, &loc);
        let target = Target {
            first_line: first,
            last_line: last,
            single_line: first == last,
        };
        let body = Body::from_prism(src, body);
        self.checker.check(target, body.as_ref(), adjusted);
    }
}

impl<'pr> Visit<'pr> for Visitor<'_, '_> {
    /// `on_class(node)`: the superclass's last line, when there is one.
    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        let adjusted = node
            .superclass()
            .map(|s| last_line(self.src, &s.location()));
        self.check(node.location(), node.body(), adjusted);
        ruby_prism::visit_class_node(self, node);
    }

    /// `on_sclass(node)`.
    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        self.check(node.location(), node.body(), None);
        ruby_prism::visit_singleton_class_node(self, node);
    }
}

#[cfg(test)]
mod tests;
