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
//!
//! Upstream reads `processed_source.lines`, which stops at the first
//! `__END__` line at or after the last token's line. The last token is in
//! Parser's order, where a heredoc's body comes before the rest of its
//! opening line, so a heredoc opened on the last line of code whose body
//! holds a line `__END__` cuts `lines` there. A block in an interpolation
//! further down then reads `nil` and raises `NoMethodError` (`nil.empty?`).
//! The cop reproduces the error ([`super::FileContext::cop_error`]) at the
//! block node's start (Parser's: the call's, `super`'s or `->`), keeping
//! the offenses that callback added before.

use super::mixins::empty_lines_around_body::{
    Body, Checker, Style, Target, first_line, last_line, lines_len,
};
use super::util::column;
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{Location, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Layout/EmptyLinesAroundBlockBody";
/// `KIND`.
const KIND: &str = "block";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundBlockBody),
    status: super::Status::Verified,
    notes: "Through the shared `EmptyLinesAroundBody` mixin port. 0 diffs incl. -a/-A: spec corpus, 5 repos src/default, rubocop spec suite and minicorpus; both EnforcedStyles (no_empty_lines, empty_lines) on the default repos at Ruby 2.7 and 3.4 (-A bytes for empty_lines); edge dirs under both styles at 2.7 and 3.4 incl. -a/-A bytes (do/end and braces, multi-line and empty `||` params, block-locals, numblock, `it` blocks, `->`/`lambda`, super/zsuper, `&.`, rescue/ensure bodies, comments, heredocs, whitespace-only lines, CRLF, BOM, Latin-1, Shift_JIS, binary, `__END__`, directives). Reproduces upstream's NoMethodError for a block past a heredoc `__END__` line that cuts `processed_source.lines`.",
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
            file,
            src: file.source,
            checker: Checker::new(file, COP_NAME, KIND, self.style).with_lines_len(lines_len(file)),
            block_starts: HashMap::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::CallNode,
            super::nodes::Kind::SuperNode,
            super::nodes::Kind::ForwardingSuperNode,
            super::nodes::Kind::BlockNode,
            super::nodes::Kind::LambdaNode,
        ]) {
            v.on_node(nodes.node(id));
        }
        v.checker.into_offenses()
    }
}

struct Visitor<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a SourceFile,
    checker: Checker<'a, 'f>,
    /// A `BlockNode`'s start offset -> its Parser `block` node's start (the
    /// call's, `super`'s or `zsuper`'s).
    block_starts: HashMap<usize, usize>,
}

impl Visitor<'_, '_> {
    /// `on_block(node)`.
    fn on_block(
        &mut self,
        start: usize,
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
        if self.checker.take_raised() {
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(src.line_index().line_of(start) as u64 + 1),
                column: Some(column(src, start) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `empty?' for nil".into(),
            });
        }
    }

    /// Records `block`'s Parser start, `parent`'s.
    fn note_block(&mut self, parent: &Location<'_>, block: Option<Node<'_>>) {
        if let Some(b) = block.and_then(|b| b.as_block_node()) {
            self.block_starts
                .insert(b.location().start() as usize, parent.start() as usize);
        }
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

impl Visitor<'_, '_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            let node = &node;
            self.note_block(&node.location(), node.block());
        } else if let Some(node) = node.as_super_node() {
            let node = &node;
            self.note_block(&node.location(), node.block());
        } else if let Some(node) = node.as_forwarding_super_node() {
            let node = &node;
            self.note_block(&node.location(), node.block().map(|b| b.as_node()));
        } else if let Some(node) = node.as_block_node() {
            let node = &node;
            let own = node.location().start() as usize;
            let start = self.block_starts.get(&own).copied().unwrap_or(own);
            self.on_block(
                start,
                node.opening_loc(),
                node.closing_loc(),
                node.parameters(),
                node.body(),
            );
        } else if let Some(node) = node.as_lambda_node() {
            let node = &node;
            self.on_block(
                node.location().start() as usize,
                node.opening_loc(),
                node.closing_loc(),
                node.parameters(),
                node.body(),
            );
        }
    }
}

#[cfg(test)]
mod tests;
