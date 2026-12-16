//! `Layout/EmptyLinesAroundMethodBody` (rubocop 1.92.3), through the
//! [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body) mixin.
//!
//! Upstream's `on_def` (aliased for `defs`) fixes `style` to
//! `:no_empty_lines`, so `EnforcedStyle` is never read and
//! `valid_body_style?` is always false: every multi-line method is checked,
//! with or without a body.
//!
//! - A regular method calls `check(node, node.body, adjusted_first_line:
//!   node.arguments.source_range&.last_line)`. Parser's `args` has a range
//!   only when there are parentheses (then it is them) or parameters (then
//!   it spans them); in Prism, `rparen_loc` or `parameters`. Without either,
//!   the line is the `def`'s. The node's range is `def` to `end`, as
//!   Prism's `DefNode` location.
//! - An endless method (`equal_loc`) reports the line right after the `=`
//!   when it is empty and the body starts further down:
//!   `processed_source.lines[assignment.line].empty?`, with the offense at
//!   `line_range(assignment.line + 1).resize(1)` (that line's line break)
//!   and a correction removing it.

use super::mixins::empty_lines_around_body::{
    Body, Checker, MSG_EXTRA, Style, Target, first_line, last_line,
};
use crate::offense::{Edit, Offense};
use crate::source::SourceFile;
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundMethodBody";
/// `KIND`.
const KIND: &str = "method";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundMethodBody),
    status: super::Status::Verified,
    notes: "Through the shared `EmptyLinesAroundBody` mixin port (`src/cops/mixins/empty_lines_around_body.rs`).",
};

pub struct EmptyLinesAroundMethodBody;

struct Settings;

impl super::NativeCop for EmptyLinesAroundMethodBody {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `def style; :no_empty_lines; end`: no option is read.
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

impl Visitor<'_, '_> {
    /// `on_def(node)`.
    fn on_def(&mut self, node: &DefNode<'_>) {
        let src = self.src;
        if let Some(eq) = node.equal_loc() {
            self.on_endless_def(eq.start() as usize, node.body());
            return;
        }
        let loc = node.location();
        let target = Target {
            first_line: first_line(src, &loc),
            last_line: last_line(src, &loc),
            single_line: first_line(src, &loc) == last_line(src, &loc),
        };
        // `node.arguments.source_range&.last_line`.
        let adjusted = if let Some(r) = node.rparen_loc() {
            Some(last_line(src, &r))
        } else {
            node.parameters().map(|p| last_line(src, &p.location()))
        };
        let body = Body::from_prism(src, node.body());
        self.checker.check(target, body.as_ref(), adjusted);
    }

    /// `offending_endless_method?` and `register_offense_for_endless_method`,
    /// with `eq` the byte offset of `loc.assignment`.
    fn on_endless_def(&mut self, eq: usize, body: Option<Node<'_>>) {
        let src = self.src;
        let Some(body) = body else { return };
        let body = match body.as_statements_node() {
            Some(s) => match s.body().iter().next() {
                Some(n) => n,
                None => return,
            },
            None => body,
        };
        // 1-based line of the `=`, which is also the 0-based index of the
        // line after it.
        let assignment_line = src.line_index().line_of(eq) + 1;
        let body_first_line = first_line(src, &body.location());
        if body_first_line <= assignment_line + 1
            || assignment_line >= src.line_count()
            || !src.line_bytes(assignment_line).is_empty()
        {
            return;
        }
        // `line_range(assignment.line + 1).resize(1)`: the empty line's
        // line break (both bytes of a CRLF).
        let begin = src.line_index().line_start(assignment_line);
        let raw = &src.raw;
        let end = match raw.get(begin) {
            Some(b'\r') if raw.get(begin + 1) == Some(&b'\n') => begin + 2,
            Some(_) => begin + 1,
            None => begin,
        };
        let msg = self.checker.message(MSG_EXTRA, "beginning");
        let edit = Edit {
            begin,
            end,
            replacement: vec![],
            replacement_json: None,
        };
        self.checker.add_offense(begin, end, msg, vec![edit]);
    }
}

impl<'pr> Visit<'pr> for Visitor<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}
