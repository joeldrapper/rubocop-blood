//! `Layout/EmptyLinesAroundClassBody` (rubocop 1.92.3), through the
//! [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body) mixin.
//!
//! Upstream's `on_class` calls `check(node, node.body, adjusted_first_line:
//! node.parent_class&.last_line)`, and `on_sclass` calls `check(node,
//! node.body)`. In Prism those are `ClassNode` (with its `superclass`) and
//! `SingletonClassNode`; both span from `class` to `end`, so
//! `single_line?` compares those lines. Every `EnforcedStyle` is native.
//!
//! Upstream reads `processed_source.lines`, which stops at the first
//! `__END__` line at or after the last token's line. The last token is in
//! Parser's order, where a heredoc's body comes before the rest of its
//! opening line, so a heredoc opened on the last line of code whose body
//! holds a line `__END__` cuts `lines` there. A class or `class << x` in an
//! interpolation further down then reads `nil` and raises `NoMethodError`
//! (`nil.empty?`). The cop reproduces the error
//! ([`super::FileContext::cop_error`]) at the class, keeping the offenses
//! that callback added before.

use super::mixins::empty_lines_around_body::{
    Body, Checker, Style, Target, first_line, last_line, lines_len,
};
use super::util::column;
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{ClassNode, Location, Node, SingletonClassNode};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundClassBody";
/// `KIND`.
const KIND: &str = "class";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundClassBody),
    status: super::Status::Verified,
    notes: "Through the shared `EmptyLinesAroundBody` mixin port. 0 diffs incl. -a/-A: spec corpus (all 6 EnforcedStyles), 5 repos src/default, rubocop spec suite and minicorpus; every EnforcedStyle (no_empty_lines, empty_lines, empty_lines_except_namespace, empty_lines_special, beginning_only, ending_only) on the 5 default repos at Ruby 2.7 and 3.4, plus -A for the 5 non-default styles; edge dirs under every style at 2.7 and 3.4 incl. -a/-A bytes (class/sclass, multi-line superclass, rescue/else/ensure bodies, parens bodies, access modifiers incl. modifier if/unless, deferred-definition comments, leading-dot lines, heredocs, CRLF, BOM, Latin-1, Shift_JIS, binary, `__END__`, directives, upstream's beginning_only infinite loop). Reproduces upstream's NoMethodError for a class past a heredoc `__END__` line that cuts `processed_source.lines`.",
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
            file,
            src: file.source,
            checker: Checker::new(file, COP_NAME, KIND, self.style).with_lines_len(lines_len(file)),
        };
        use super::nodes::Kind;
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::ClassNode, Kind::SingletonClassNode]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_class_node() {
                v.on_class(&n);
            } else if let Some(n) = node.as_singleton_class_node() {
                v.on_sclass(&n);
            }
        }
        v.checker.into_offenses()
    }
}

struct Visitor<'a, 'f> {
    file: &'a super::FileContext<'f>,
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
        if self.checker.take_raised() {
            let at = loc.start() as usize;
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(src.line_index().line_of(at) as u64 + 1),
                column: Some(column(src, at) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `empty?' for nil".into(),
            });
        }
    }
}

impl Visitor<'_, '_> {
    /// `on_class(node)`: the superclass's last line, when there is one.
    fn on_class(&mut self, node: &ClassNode<'_>) {
        let adjusted = node
            .superclass()
            .map(|s| last_line(self.src, &s.location()));
        self.check(node.location(), node.body(), adjusted);
    }

    /// `on_sclass(node)`.
    fn on_sclass(&mut self, node: &SingletonClassNode<'_>) {
        self.check(node.location(), node.body(), None);
    }
}

#[cfg(test)]
mod tests;
