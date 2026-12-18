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
//!
//! Upstream reads `processed_source.lines`, which stops at the first
//! `__END__` line at or after the last token's line. The last token is in
//! Parser's order, where a heredoc's body comes before the rest of its
//! opening line, so a heredoc opened on the last line of code whose body
//! holds a line `__END__` cuts `lines` there. A keyword checked further
//! down (inside an interpolation) then reads `nil`: `check_line` raises
//! `NoMethodError` (`empty?`), and with the `empty_lines` block-body style
//! `only_empty_lines_until_end?` raises it (`strip`). The cop reproduces
//! the error ([`super::FileContext::cop_error`]) at the `def`, block or
//! `begin` whose callback raised, keeping the offenses it added before and
//! skipping that callback's remaining keywords.

use super::mixins::empty_lines_around_body::{Checker, Style, first_line};
use super::nodes::Kind;
use super::util::{column, line0};
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{
    BeginNode, BlockNode, CallNode, DefNode, ForwardingSuperNode, LambdaNode, Location, Node,
    StatementsNode, SuperNode,
};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundExceptionHandlingKeywords";

/// `MSG`.
const MSG: &str = "Extra empty line detected %<location>s the `%<keyword>s`.";

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundExceptionHandlingKeywords),
    status: super::Status::Verified,
    notes: "zero diffs (offenses, -a, -A): spec corpus, 5 repos src/default, rubocop spec suite and its mini corpus; Layout/EmptyLinesAroundBlockBody EnforcedStyle empty_lines (enabled, disabled, pending, pending+NewCops) on the default repos and edge files, at 2.7 (Parser) and 3.4 (Prism); edge files: rescue/else/ensure in begin, def, defs, do blocks (params, numblock, it), lambdas, super/zsuper blocks, class/module/sclass bodies (unchecked), modifier rescue, endless defs, keywords sharing the end line, comments, =begin docs, directives, whitespace-only lines, CRLF, BOM, Latin-1, Shift_JIS, binary, heredocs, __END__; upstream's NoMethodError on keywords past a heredoc __END__ line is reproduced",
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
            file,
            lines_len: lines_len(file),
            block_body_empty_lines: self.block_body_empty_lines,
            checker: Checker::new(file, COP_NAME, "", Style::NoEmptyLines),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::DefNode,
            Kind::BeginNode,
            Kind::CallNode,
            Kind::SuperNode,
            Kind::ForwardingSuperNode,
            Kind::LambdaNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_def_node() {
                v.enter_def_node(&n);
            } else if let Some(n) = node.as_begin_node() {
                v.enter_begin_node(&n);
            } else if let Some(n) = node.as_call_node() {
                v.enter_call_node(&n);
            } else if let Some(n) = node.as_super_node() {
                v.enter_super_node(&n);
            } else if let Some(n) = node.as_forwarding_super_node() {
                v.enter_forwarding_super_node(&n);
            } else if let Some(n) = node.as_lambda_node() {
                v.enter_lambda_node(&n);
            }
        }
        v.checker.into_offenses()
    }
}

/// `processed_source.lines.size`: all of `Buffer#source_lines` unless one
/// is `__END__` (`trim_lines_after_data_marker`), then up to the first such
/// line at an index at or after the last token's (1-based) line.
fn lines_len(file: &super::FileContext<'_>) -> usize {
    let src = file.source;
    let all = src.line_count();
    let data_marker = |ix: usize| src.line_bytes(ix).as_ref() == b"__END__";
    if !src.raw.windows(7).any(|w| w == b"__END__") || !(0..all).any(data_marker) {
        return all;
    }
    let tokens = file.tokens();
    let last_token_line = tokens.as_slice().last().map_or(all, |t| tokens.line(t));
    (last_token_line..all)
        .find(|&ix| data_marker(ix))
        .unwrap_or(all)
}

/// Upstream read a line past `processed_source.lines` and raised
/// `NoMethodError`: ``undefined method `<method>' for nil``.
struct Raised(&'static str);

struct Visitor<'a, 'f> {
    src: &'a SourceFile,
    file: &'a super::FileContext<'f>,
    /// `processed_source.lines.size` (see [`lines_len`]).
    lines_len: usize,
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

    /// `check_body(body, line_of_def_or_kwbegin)` in the callback for the
    /// node starting at `at`. `end_line` is `body.parent.loc.end.line`.
    fn check_body(
        &mut self,
        at: u32,
        body: Option<Handler>,
        line_of_def_or_kwbegin: usize,
        end_line: usize,
        block: Option<BlockInfo>,
    ) {
        let Some(body) = body else { return };
        if let Err(Raised(method)) =
            self.check_keywords(body, line_of_def_or_kwbegin, end_line, block)
        {
            let src = self.src;
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line0(src, at as usize) as u64 + 1),
                column: Some(column(src, at as usize) as u64),
                class: "NoMethodError".into(),
                message: format!("undefined method `{method}' for nil"),
            });
        }
    }

    fn check_keywords(
        &mut self,
        body: Handler,
        line_of_def_or_kwbegin: usize,
        end_line: usize,
        block: Option<BlockInfo>,
    ) -> Result<(), Raised> {
        // `last_body_and_end_on_same_line?(body)` is the same for every
        // keyword.
        if body.last_line == end_line {
            return Ok(());
        }
        for &(line, keyword) in &body.keywords {
            if line == line_of_def_or_kwbegin {
                continue;
            }
            // below the keyword
            let ending_left = match block {
                Some(_) => self.only_empty_lines_until_end(line, end_line)?,
                None => false,
            };
            if !ending_left {
                self.check_line(line, &message("after", keyword))?;
            }
            // above the keyword
            let beginning_left = match &block {
                Some(b) => self.only_empty_lines_since_beginning(line, b.body_start_line)?,
                None => false,
            };
            if !beginning_left {
                // `line` is after the opening line, so at least 2.
                let Some(above) = line.checked_sub(2) else {
                    continue;
                };
                self.check_line(above, &message("before", keyword))?;
            }
        }
        Ok(())
    }

    /// `check_line(style, line, msg, &:empty?)`, which raises when
    /// `processed_source.lines[line]` is `nil`.
    fn check_line(&mut self, line: usize, msg: &str) -> Result<(), Raised> {
        if line >= self.lines_len {
            return Err(Raised("empty?"));
        }
        self.checker
            .check_line(Style::NoEmptyLines, line, msg, |l| l.is_empty());
        Ok(())
    }

    /// `processed_source.lines[line_number - 1].strip.empty?`.
    fn blank(&self, line_number: usize) -> Result<bool, Raised> {
        if line_number > self.lines_len {
            return Err(Raised("strip"));
        }
        Ok(self
            .src
            .line_bytes(line_number - 1)
            .iter()
            .all(|b| matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')))
    }

    /// `only_empty_lines_until_end?(body, keyword_line)`.
    fn only_empty_lines_until_end(
        &self,
        keyword_line: usize,
        end_line: usize,
    ) -> Result<bool, Raised> {
        for n in (keyword_line + 1)..=end_line {
            if !self.blank(n)? {
                return Ok(n == end_line);
            }
        }
        Ok(false)
    }

    /// `only_empty_lines_since_beginning?(body, keyword_line)`.
    fn only_empty_lines_since_beginning(
        &self,
        keyword_line: usize,
        start_line: usize,
    ) -> Result<bool, Raised> {
        for n in (start_line..keyword_line).rev() {
            if !self.blank(n)? {
                return Ok(n == start_line);
            }
        }
        Ok(false)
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
        self.check_body(start, Some(handler), line, end_line, block);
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

impl Visitor<'_, '_> {
    fn enter_def_node(&mut self, node: &DefNode<'_>) {
        if node.equal_loc().is_none()
            && let Some(end) = node.end_keyword_loc()
        {
            let handler = self.body_handler(node.body());
            let at = node.location().start();
            let line = self.line(at);
            let end_line = first_line(self.src, &end);
            self.check_body(at, handler, line, end_line, None);
        }
    }

    fn enter_begin_node(&mut self, node: &BeginNode<'_>) {
        if node.begin_keyword_loc().is_some()
            && let Some(end) = node.end_keyword_loc()
        {
            let handler = self.begin_handler(node, true);
            let at = node.location().start();
            let line = self.line(at);
            let end_line = first_line(self.src, &end);
            self.check_body(at, handler, line, end_line, None);
        }
    }

    fn enter_call_node(&mut self, node: &CallNode<'_>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.on_block(node.location().start(), &b);
        }
    }

    fn enter_super_node(&mut self, node: &SuperNode<'_>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.on_block(node.location().start(), &b);
        }
    }

    fn enter_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'_>) {
        if let Some(b) = node.block() {
            self.on_block(node.location().start(), &b);
        }
    }

    fn enter_lambda_node(&mut self, node: &LambdaNode<'_>) {
        self.on_any_block(
            node.location().start(),
            node.opening_loc(),
            node.closing_loc(),
            node.parameters(),
            node.body(),
        );
    }
}

#[cfg(test)]
mod tests;
