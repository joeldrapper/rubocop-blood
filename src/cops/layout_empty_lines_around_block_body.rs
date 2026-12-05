//! `Layout/EmptyLinesAroundBlockBody` (rubocop 1.92.3), through the
//! [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body) mixin.
//!
//! Upstream's `on_block` (aliased for `numblock` and `itblock`) calls
//! `check(node, node.body, adjusted_first_line: body_start_line(node))`.
//! Parser's blocks, in Prism: every `BlockNode` (on a call, `super` or
//! `zsuper`) and every `LambdaNode`. The block's `loc.begin`/`loc.end` are
//! the `do`/`{` and `end`/`}`, so `single_line?` compares their lines and
//! the node's last line is the closing's. `body_start_line` is the opening's
//! line, or the arguments' last line when later; numbered and `it`
//! parameters are no arguments (`arguments` is `[]`), nor are empty pipes
//! (`||`, an empty `args`), so the block's flavour does not matter.

use super::mixins::empty_lines_around_body::{Body, Checker, Style, Target, first_line, last_line};
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{BlockNode, LambdaNode, Location, Node, Visit};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundBlockBody";
/// `KIND`.
const KIND: &str = "block";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundBlockBody),
    status: super::Status::Ported,
    notes: "Through the shared `EmptyLinesAroundBody` mixin port (`src/cops/mixins/empty_lines_around_body.rs`).",
};

pub struct EmptyLinesAroundBlockBody;

struct Settings {
    style: Style,
}

impl super::NativeCop for EmptyLinesAroundBlockBody {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `SupportedStyles: [empty_lines, no_empty_lines]`.
        let style = Style::from_config(cop_config, &[Style::NoEmptyLines, Style::EmptyLines])?;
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
    /// `on_block(node)`.
    fn on_block(
        &mut self,
        opening: Location<'_>,
        closing: Location<'_>,
        params: Option<Node<'_>>,
        body: Option<Node<'_>>,
    ) {
        let src = self.src;
        let begin_line = first_line(src, &opening);
        let end_line = first_line(src, &closing);
        let target = Target {
            // Unused: `adjusted_first_line` is always given.
            first_line: begin_line,
            last_line: last_line(src, &closing),
            single_line: begin_line == end_line,
        };
        let body = Body::from_prism(src, body);
        let adjusted = body_start_line(src, begin_line, params);
        self.checker.check(target, body.as_ref(), Some(adjusted));
    }
}

/// `body_start_line(node)`: `[loc.begin.line, arguments.last_line].max`
/// when the block has arguments.
fn body_start_line(src: &SourceFile, begin_line: usize, params: Option<Node<'_>>) -> usize {
    let Some(p) = params.and_then(|p| p.as_block_parameters_node()) else {
        return begin_line;
    };
    let has_args = p.locals().iter().next().is_some()
        || p.parameters().is_some_and(|ps| {
            ps.requireds().iter().next().is_some()
                || ps.optionals().iter().next().is_some()
                || ps.rest().is_some()
                || ps.posts().iter().next().is_some()
                || ps.keywords().iter().next().is_some()
                || ps.keyword_rest().is_some()
                || ps.block().is_some()
        });
    if !has_args {
        return begin_line;
    }
    begin_line.max(last_line(src, &p.location()))
}

impl<'pr> Visit<'pr> for Visitor<'_, '_> {
    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        self.on_block(
            node.opening_loc(),
            node.closing_loc(),
            node.parameters(),
            node.body(),
        );
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.on_block(
            node.opening_loc(),
            node.closing_loc(),
            node.parameters(),
            node.body(),
        );
        ruby_prism::visit_lambda_node(self, node);
    }
}

#[cfg(test)]
mod tests;
