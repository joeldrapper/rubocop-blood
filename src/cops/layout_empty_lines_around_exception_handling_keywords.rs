//! `Layout/EmptyLinesAroundExceptionHandlingKeywords` (rubocop 1.92.3),
//! through the [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body)
//! mixin's `check_line` (always `:no_empty_lines`, so it never reads
//! tokens).
//!
//! Upstream's `on_def` (aliased for `defs`, `block`, `numblock`, `itblock`)
//! calls `check_body(node.body, node.loc.line)` unless the def is endless;
//! `on_kwbegin` calls `check_body(node.children.first, node.loc.line)`.
//! In Prism: `DefNode`s, `BlockNode`s on a call or `super` (the node's line
//! is the call's first line, since Parser's block starts at its send) and
//! `LambdaNode`s, and `BeginNode`s with a `begin` keyword.
//!
//! Parser's body, as `keyword_locations` reads it: an implicit `BeginNode`
//! is Parser's `ensure` (the `ensure` keyword, then its inner `rescue` or
//! single statement) or `rescue` (`else`, then each `rescue` keyword); a
//! single statement is itself, so a `RescueModifierNode` body (`a rescue b`)
//! is a `rescue` whose modifier keyword is checked (upstream quirk). For a
//! `kwbegin` the body is its first child: the first statement when it has
//! no handlers.
//!
//! `last_body_and_end_on_same_line?` skips every keyword of the body: for
//! an `ensure`, its last line (the ensure body's end, or the keyword); for a
//! `rescue`, the `else` keyword's line, else the last `rescue` keyword's.
//!
//! When `Layout/EmptyLinesAroundBlockBody` is enabled with `empty_lines`,
//! a block's keyword with only blank (`strip.empty?`) lines between it and
//! the block's end (or body start) leaves that side to the block body cop.

use super::mixins::empty_lines_around_body::{Checker, Style};
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{
    BeginNode, CallNode, DefNode, ForwardingSuperNode, LambdaNode, Location, Node,
    StatementsNode, SuperNode, Visit,
};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundExceptionHandlingKeywords";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundExceptionHandlingKeywords),
    status: super::Status::Ported,
    notes: "WIP: written, not yet compiled or verified (spec corpus g01-g07 and difftest pending).",
};

pub struct EmptyLinesAroundExceptionHandlingKeywords;

struct Settings {
    /// `config.for_enabled_cop('Layout/EmptyLinesAroundBlockBody')['EnforcedStyle'] == 'empty_lines'`.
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
        let bb = config.for_cop_owned("Layout/EmptyLinesAroundBlockBody");
        let block_body_empty_lines = bb.enabled().truthy()
            && bb.get("EnforcedStyle").and_then(|v| v.as_str()) == Some("empty_lines");
        Ok(Box::new(Settings {
            block_body_empty_lines,
        }))
    }

    // `native_autocorrect` stays off until -a/-A difftests verify clean.
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor {
            src: file.source,
            block_body_empty_lines: self.block_body_empty_lines,
            // `KIND` is unused: the cop formats its own messages.
            checker: Checker::new(file, COP_NAME, "", Style::NoEmptyLines),
        };
        v.visit(&file.parse.node());
        v.checker.into_offenses()
    }
}

/// A keyword location: its start offset and source.
struct Keyword<'pr> {
    start: usize,
    source: &'pr [u8],
}

impl<'pr> Keyword<'pr> {
    fn of(loc: Location<'pr>) -> Keyword<'pr> {
        Keyword {
            start: loc.start() as usize,
            source: loc.as_slice(),
        }
    }
}

/// Parser's body node, as `check_body` reads it.
enum Handler<'pr> {
    /// An `ensure` node (an implicit or `kwbegin` `BeginNode` with an
    /// `ensure` clause).
    Ensure(BeginNode<'pr>),
    /// A `rescue` node from a `BeginNode` with `rescue` clauses.
    Rescue(BeginNode<'pr>),
    /// A `rescue` node from a modifier `rescue`.
    Modifier(ruby_prism::RescueModifierNode<'pr>),
}

/// The enclosing block, for the `EmptyLinesAroundBlockBody` hand-off.
struct BlockInfo {
    /// `block_body_start_line(block_node)`.
    body_start_line: usize,
}

struct Visitor<'a, 'f> {
    src: &'a SourceFile,
    block_body_empty_lines: bool,
    checker: Checker<'a, 'f>,
}

fn line_of(src: &SourceFile, offset: usize) -> usize {
    src.line_index().line_of(offset) + 1
}

/// A single statement's handler: Parser's compound statement is the
/// statement itself only when there is exactly one.
fn single_modifier<'pr>(stmts: Option<StatementsNode<'pr>>) -> Option<Handler<'pr>> {
    let stmts = stmts?;
    let mut it = stmts.body().iter();
    match (it.next(), it.next()) {
        (Some(n), None) => n.as_rescue_modifier_node().map(Handler::Modifier),
        _ => None,
    }
}

/// The Parser body for a def's or block's Prism body.
fn body_handler<'pr>(body: Option<Node<'pr>>) -> Option<Handler<'pr>> {
    let body = body?;
    if let Some(stmts) = body.as_statements_node() {
        return single_modifier(Some(stmts));
    }
    if let Some(b) = body.as_begin_node()
        && b.begin_keyword_loc().is_none()
    {
        return begin_handler(b);
    }
    None
}

/// The `rescue`/`ensure` node of a `BeginNode` with handlers.
fn begin_handler(b: BeginNode<'_>) -> Option<Handler<'_>> {
    if b.ensure_clause().is_some() {
        Some(Handler::Ensure(b))
    } else if b.rescue_clause().is_some() {
        Some(Handler::Rescue(b))
    } else {
        None
    }
}

/// `keyword_locations_in_rescue(node)` for a `BeginNode`.
fn rescue_keywords<'pr>(b: &BeginNode<'pr>, out: &mut Vec<Keyword<'pr>>) {
    if let Some(e) = b.else_clause() {
        out.push(Keyword::of(e.else_keyword_loc()));
    }
    let mut next = b.rescue_clause();
    while let Some(r) = next {
        out.push(Keyword::of(r.keyword_loc()));
        next = r.subsequent();
    }
}

/// `keyword_locations(node)`.
fn keyword_locations<'pr>(h: &Handler<'pr>) -> Vec<Keyword<'pr>> {
    let mut out = vec![];
    match h {
        Handler::Ensure(b) => {
            let e = b.ensure_clause().expect("ensure clause");
            out.push(Keyword::of(e.ensure_keyword_loc()));
            // `keyword_locations(node.children.first)`.
            if b.rescue_clause().is_some() {
                rescue_keywords(b, &mut out);
            } else if let Some(Handler::Modifier(m)) = single_modifier(b.statements()) {
                out.push(Keyword::of(m.keyword_loc()));
            }
        }
        Handler::Rescue(b) => rescue_keywords(b, &mut out),
        Handler::Modifier(m) => out.push(Keyword::of(m.keyword_loc())),
    }
    out
}

/// Ruby's `String#strip.empty?`.
fn blank(line: &[u8]) -> bool {
    line.iter()
        .all(|b| matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' '))
}

impl Visitor<'_, '_> {
    /// `last_body_and_end_on_same_line?(body)`.
    fn last_body_and_end_on_same_line(&self, h: &Handler<'_>, end_line: usize) -> bool {
        let src = self.src;
        let last_body_line = match h {
            Handler::Ensure(b) => {
                let e = b.ensure_clause().expect("ensure clause");
                let end = e
                    .statements()
                    .and_then(|s| s.body().iter().last())
                    .map_or(e.ensure_keyword_loc().end() as usize, |n| {
                        n.location().end() as usize
                    });
                line_of(src, end)
            }
            Handler::Rescue(b) => {
                if let Some(e) = b.else_clause() {
                    line_of(src, e.else_keyword_loc().start() as usize)
                } else {
                    let mut last = b.rescue_clause().expect("rescue clause");
                    while let Some(n) = last.subsequent() {
                        last = n;
                    }
                    line_of(src, last.keyword_loc().start() as usize)
                }
            }
            Handler::Modifier(m) => line_of(src, m.keyword_loc().start() as usize),
        };
        last_body_line == end_line
    }

    /// `check_body(body, line_of_def_or_kwbegin)`; `end_line` is
    /// `body.parent.loc.end.line`, `block` the parent when it is a block.
    fn check_body(
        &mut self,
        body: Option<Handler<'_>>,
        node_line: usize,
        end_line: usize,
        block: Option<BlockInfo>,
    ) {
        let Some(h) = body else { return };
        let locations = keyword_locations(&h);
        if locations.is_empty() {
            return;
        }
        let src = self.src;
        let block = block.filter(|_| self.block_body_empty_lines);
        for loc in locations {
            let line = line_of(src, loc.start);
            if line == node_line || self.last_body_and_end_on_same_line(&h, end_line) {
                continue;
            }
            let keyword = String::from_utf8_lossy(loc.source);

            // below the keyword
            let ending_left = block
                .as_ref()
                .is_some_and(|_| self.only_empty_lines_until_end(end_line, line));
            if !ending_left {
                let msg = message("after", &keyword);
                self.checker
                    .check_line(Style::NoEmptyLines, line, &msg, |l| l.is_empty());
            }

            // above the keyword
            let beginning_left = block
                .as_ref()
                .is_some_and(|b| self.only_empty_lines_since_beginning(b.body_start_line, line));
            if !beginning_left && line >= 2 {
                let msg = message("before", &keyword);
                self.checker
                    .check_line(Style::NoEmptyLines, line - 2, &msg, |l| l.is_empty());
            }
        }
    }

    /// `only_empty_lines_until_end?(body, keyword_line)`.
    fn only_empty_lines_until_end(&self, end_line: usize, keyword_line: usize) -> bool {
        let src = self.src;
        let next_line = (keyword_line + 1..=end_line).find(|&n| !blank(&src.line_bytes(n - 1)));
        next_line == Some(end_line)
    }

    /// `only_empty_lines_since_beginning?(body, keyword_line)`.
    fn only_empty_lines_since_beginning(&self, start_line: usize, keyword_line: usize) -> bool {
        let src = self.src;
        if keyword_line <= start_line {
            return false;
        }
        let previous_line = (start_line..keyword_line)
            .rev()
            .find(|&n| !blank(&src.line_bytes(n - 1)));
        previous_line == Some(start_line)
    }

    /// `on_block` for a block whose Parser node starts at `start`.
    fn on_block(
        &mut self,
        start: usize,
        opening: Location<'_>,
        closing: Location<'_>,
        params: Option<Node<'_>>,
        body: Option<Node<'_>>,
    ) {
        let src = self.src;
        let begin_line = line_of(src, opening.start() as usize);
        let end_line = line_of(src, closing.start() as usize);
        let info = BlockInfo {
            body_start_line: body_start_line(src, begin_line, params),
        };
        self.check_body(
            body_handler(body),
            line_of(src, start),
            end_line,
            Some(info),
        );
    }

    fn call_block(&mut self, start: usize, block: Option<Node<'_>>) {
        if let Some(b) = block.and_then(|b| b.as_block_node()) {
            self.on_block(
                start,
                b.opening_loc(),
                b.closing_loc(),
                b.parameters(),
                b.body(),
            );
        }
    }
}

/// `message(location, keyword)`.
fn message(location: &str, keyword: &str) -> String {
    format!("Extra empty line detected {location} the `{keyword}`.")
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
    begin_line.max(line_of(src, p.location().end() as usize))
}

impl<'pr> Visit<'pr> for Visitor<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        // `return if node.endless?`.
        if node.equal_loc().is_none()
            && let Some(end) = node.end_keyword_loc()
        {
            let src = self.src;
            self.check_body(
                body_handler(node.body()),
                line_of(src, node.location().start() as usize),
                line_of(src, end.start() as usize),
                None,
            );
        }
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if node.begin_keyword_loc().is_some()
            && let Some(end) = node.end_keyword_loc()
        {
            // `node.children.first`.
            let body = node.as_node().as_begin_node().and_then(begin_handler).or_else(|| {
                node.statements()
                    .and_then(|s| s.body().iter().next())
                    .and_then(|n| n.as_rescue_modifier_node())
                    .map(Handler::Modifier)
            });
            let src = self.src;
            self.check_body(
                body,
                line_of(src, node.location().start() as usize),
                line_of(src, end.start() as usize),
                None,
            );
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.call_block(node.location().start() as usize, node.block());
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        self.call_block(node.location().start() as usize, node.block());
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        self.call_block(
            node.location().start() as usize,
            node.block().map(|b| b.as_node()),
        );
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.on_block(
            node.location().start() as usize,
            node.opening_loc(),
            node.closing_loc(),
            node.parameters(),
            node.body(),
        );
        ruby_prism::visit_lambda_node(self, node);
    }
}
