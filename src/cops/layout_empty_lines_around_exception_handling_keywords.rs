//! `Layout/EmptyLinesAroundExceptionHandlingKeywords` (rubocop 1.92.3),
//! through the [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body)
//! mixin's `check_line` (style fixed to `no_empty_lines`).
//!
//! Upstream's callbacks are `on_def` (aliased for `defs`, `block`,
//! `numblock` and `itblock`; endless methods are skipped) with
//! `check_body(node.body, node.loc.line)`, and `on_kwbegin` with
//! `check_body(node.children.first, node.loc.line)`. Only a body of type
//! `rescue` or `ensure` has keywords. In Prism:
//!
//! - `def`/`defs`: every non-endless `DefNode`; the line is the `def`
//!   keyword's.
//! - blocks: every `BlockNode` on a call, `super` or `zsuper`, and every
//!   `LambdaNode`; the line is the start of the call (Parser's block
//!   expression starts at the send).
//! - `kwbegin`: a `BeginNode` with a `begin` keyword.
//!
//! Parser's `rescue`/`ensure` body is Prism's implicit `BeginNode` (rescue
//! clauses, `else`, `ensure`), or a lone `RescueModifierNode`: Parser's
//! modifier `rescue` is a `rescue` node too, so a method, block or `begin`
//! whose body (a `begin`'s first statement) is one `a rescue b` gets its
//! `rescue` keyword checked, as upstream does.
//!
//! Keywords are visited in upstream's order (`ensure`, then `else`, then
//! each `rescue`), "after" before "before", because a blank line between
//! two keywords is one range and only its first offense is kept.

use super::mixins::empty_lines_around_body::{Checker, Style, first_line};
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{
    BeginNode, BlockNode, CallNode, DefNode, ForwardingSuperNode, LambdaNode, Location, Node,
    StatementsNode, SuperNode, Visit,
};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundExceptionHandlingKeywords";

/// `MSG`.
const MSG: &str = "Extra empty line detected %<location>s the `%<keyword>s`.";

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundExceptionHandlingKeywords),
    status: super::Status::Ported,
    notes: "Through the shared `EmptyLinesAroundBody` mixin port. Like upstream, checks a lone modifier `rescue` body.",
    ..super::Cop::BRIDGE
};

pub struct EmptyLinesAroundExceptionHandlingKeywords;

struct Settings {
    /// `block_body_with_empty_lines_style?` without the block test:
    /// `config.for_enabled_cop('Layout/EmptyLinesAroundBlockBody')
    /// ['EnforcedStyle'] == 'empty_lines'`.
    block_body_empty_lines: bool,
}

impl super::NativeCop for EmptyLinesAroundExceptionHandlingKeywords {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        const BLOCK_BODY: &str = "Layout/EmptyLinesAroundBlockBody";
        let block_body_empty_lines = config.cop_enabled_in_config(BLOCK_BODY)
            && config
                .for_cop_owned(BLOCK_BODY)
                .get("EnforcedStyle")
                .and_then(|v| v.as_str())
                == Some("empty_lines");
        Ok(Box::new(Settings {
            block_body_empty_lines,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor {
            src: file.source,
            block_body_empty_lines: self.block_body_empty_lines,
            checker: Checker::new(file, COP_NAME, "", Style::NoEmptyLines),
        };
        v.visit(&file.parse.node());
        v.checker.into_offenses()
    }
}

struct Visitor<'a, 'f> {
    src: &'a SourceFile,
    block_body_empty_lines: bool,
    checker: Checker<'a, 'f>,
}

/// A Parser `rescue` or `ensure` body, as `check_body` reads it.
struct Handler {
    /// `keyword_locations(body)`: each keyword's line and source.
    keywords: Vec<(usize, &'static str)>,
    /// What `last_body_and_end_on_same_line?` compares with the `end`
    /// line: an `ensure`'s last line, a `rescue`'s `else` line or last
    /// `rescue` keyword line.
    last_line: usize,
}

/// The body's parent block, for `ending_left_to_block_body_cop?` and
/// `beginning_left_to_block_body_cop?`.
struct BlockInfo {
    /// `block_body_start_line(body.parent)`.
    body_start_line: usize,
}

impl Visitor<'_, '_> {
    fn line(&self, offset: u32) -> usize {
        self.src.line_index().line_of(offset as usize) + 1
    }

    /// `check_body(body, line_of_def_or_kwbegin)`. `end_line` is
    /// `body.parent.loc.end.line`.
    fn check_body(
        &mut self,
        body: Option<Handler>,
        line_of_def_or_kwbegin: usize,
        end_line: usize,
        block: Option<BlockInfo>,
    ) {
        let Some(body) = body else { return };
        // `last_body_and_end_on_same_line?(body)` is the same for every
        // keyword.
        if body.last_line == end_line {
            return;
        }
        for &(line, keyword) in &body.keywords {
            if line == line_of_def_or_kwbegin {
                continue;
            }
            // below the keyword
            if !block
                .as_ref()
                .is_some_and(|_| self.only_empty_lines_until_end(line, end_line))
            {
                let msg = message("after", keyword);
                self.checker
                    .check_line(Style::NoEmptyLines, line, &msg, |l| l.is_empty());
            }
            // above the keyword
            if !block
                .as_ref()
                .is_some_and(|b| self.only_empty_lines_since_beginning(line, b.body_start_line))
            {
                // `line` is after the opening line, so at least 2.
                let Some(above) = line.checked_sub(2) else {
                    continue;
                };
                let msg = message("before", keyword);
                self.checker
                    .check_line(Style::NoEmptyLines, above, &msg, |l| l.is_empty());
            }
        }
    }

    /// `processed_source.lines[line_number - 1].strip.empty?`.
    fn blank(&self, line_number: usize) -> bool {
        self.src
            .line_bytes(line_number - 1)
            .iter()
            .all(|b| matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' '))
    }

    /// `only_empty_lines_until_end?(body, keyword_line)`.
    fn only_empty_lines_until_end(&self, keyword_line: usize, end_line: usize) -> bool {
        ((keyword_line + 1)..=end_line).find(|&n| !self.blank(n)) == Some(end_line)
    }

    /// `only_empty_lines_since_beginning?(body, keyword_line)`.
    fn only_empty_lines_since_beginning(&self, keyword_line: usize, start_line: usize) -> bool {
        (start_line..keyword_line).rev().find(|&n| !self.blank(n)) == Some(start_line)
    }

    /// `on_def`/`on_block` for a Prism def or block body.
    fn body_handler(&self, body: Option<Node<'_>>) -> Option<Handler> {
        let body = body?;
        if let Some(begin) = body.as_begin_node() {
            if begin.begin_keyword_loc().is_some() {
                return None;
            }
            return self.begin_handler(&begin, false);
        }
        let stmts = body.as_statements_node()?;
        self.modifier_handler(sole(&stmts))
    }

    /// Parser's `rescue`/`ensure` for a Prism `BeginNode`'s parts: an
    /// implicit one (`kwbegin: false`) or a `kwbegin`'s first child.
    fn begin_handler(&self, begin: &BeginNode<'_>, kwbegin: bool) -> Option<Handler> {
        let rescue = if let Some(first) = begin.rescue_clause() {
            let mut keywords = vec![];
            if let Some(e) = begin.else_clause() {
                keywords.push((self.line(e.else_keyword_loc().start()), "else"));
            }
            let mut last_rescue = 0;
            let mut next = Some(first);
            while let Some(r) = next {
                last_rescue = self.line(r.keyword_loc().start());
                keywords.push((last_rescue, "rescue"));
                next = r.subsequent();
            }
            let last_line = match begin.else_clause() {
                Some(e) => self.line(e.else_keyword_loc().start()),
                None => last_rescue,
            };
            Some(Handler {
                keywords,
                last_line,
            })
        } else {
            let stmts = begin.statements();
            let child = if kwbegin && begin.ensure_clause().is_none() {
                // `node.children.first`
                stmts.and_then(|s| s.body().iter().next())
            } else {
                // `ensure`'s first child: the compound statement, a Parser
                // `begin` unless it has one statement.
                stmts.as_ref().and_then(sole)
            };
            self.modifier_handler(child)
        };
        let Some(ensure) = begin.ensure_clause() else {
            return rescue;
        };
        let kw = ensure.ensure_keyword_loc();
        let mut keywords = vec![(self.line(kw.start()), "ensure")];
        if let Some(r) = rescue {
            keywords.extend(r.keywords);
        }
        // `body.loc.last_line`: the `ensure` body's end, else the keyword.
        let last_line = match ensure.statements().and_then(|s| s.body().iter().last()) {
            Some(n) => self.line(n.location().end()),
            None => self.line(kw.start()),
        };
        Some(Handler {
            keywords,
            last_line,
        })
    }

    /// A modifier `rescue` (Parser's `rescue` node with one `resbody`).
    fn modifier_handler(&self, node: Option<Node<'_>>) -> Option<Handler> {
        let m = node?.as_rescue_modifier_node()?;
        let line = self.line(m.keyword_loc().start());
        Some(Handler {
            keywords: vec![(line, "rescue")],
            last_line: line,
        })
    }

    /// `on_block` for the block of a call starting at `start`.
    fn on_block(&mut self, start: u32, block: &BlockNode<'_>) {
        self.on_any_block(
            start,
            block.opening_loc(),
            block.closing_loc(),
            block.parameters(),
            block.body(),
        );
    }

    fn on_any_block(
        &mut self,
        start: u32,
        opening: Location<'_>,
        closing: Location<'_>,
        params: Option<Node<'_>>,
        body: Option<Node<'_>>,
    ) {
        let Some(handler) = self.body_handler(body) else {
            return;
        };
        let line = self.line(start);
        let end_line = first_line(self.src, &closing);
        let block = self.block_body_empty_lines.then(|| BlockInfo {
            body_start_line: body_start_line(self.src, first_line(self.src, &opening), params),
        });
        self.check_body(Some(handler), line, end_line, block);
    }
}

/// The statement of a one-statement body.
fn sole<'pr>(stmts: &StatementsNode<'pr>) -> Option<Node<'pr>> {
    let mut it = stmts.body().iter();
    match (it.next(), it.next()) {
        (Some(n), None) => Some(n),
        _ => None,
    }
}

/// `message(location, keyword)`.
fn message(location: &str, keyword: &str) -> String {
    MSG.replace("%<location>s", location)
        .replace("%<keyword>s", keyword)
}

/// `block_body_start_line(block_node)`: `[loc.begin.line,
/// arguments.last_line].max` when the block has arguments (numbered and
/// `it` parameters and empty pipes are none).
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
    let loc = p.location();
    begin_line.max(src.line_index().line_of(loc.end() as usize) + 1)
}

impl<'pr> Visit<'pr> for Visitor<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if node.equal_loc().is_none()
            && let Some(end) = node.end_keyword_loc()
        {
            let handler = self.body_handler(node.body());
            let line = self.line(node.location().start());
            let end_line = first_line(self.src, &end);
            self.check_body(handler, line, end_line, None);
        }
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if node.begin_keyword_loc().is_some()
            && let Some(end) = node.end_keyword_loc()
        {
            let handler = self.begin_handler(node, true);
            let line = self.line(node.location().start());
            let end_line = first_line(self.src, &end);
            self.check_body(handler, line, end_line, None);
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.on_block(node.location().start(), &b);
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.on_block(node.location().start(), &b);
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            self.on_block(node.location().start(), &b);
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.on_any_block(
            node.location().start(),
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
