//! `MultilineLiteralBraceLayout` and its `MultilineLiteralBraceCorrector`
//! (rubocop 1.92.3), shared by `Layout/MultilineArrayBraceLayout`,
//! `Layout/MultilineHashBraceLayout`, `Layout/MultilineMethodCallBraceLayout`
//! and `Layout/MultilineMethodDefinitionBraceLayout`.
//!
//! The logic is generic over the literal's shape: a cop describes each node
//! upstream calls `check_brace_layout` on as a [`Literal`] (its range, its
//! braces, its children as Parser sees them, its relation to its Parser
//! parent) and asks a [`BraceLayout`] for the offense.
//!
//! API:
//!
//! - [`Style::from_config`]: `EnforcedStyle` (`symmetrical`, `new_line`,
//!   `same_line`); `Err` for anything else (the cop then runs in the bridge,
//!   which reproduces upstream's `Unknown style` error).
//! - [`Messages`]: the cop's `SAME_LINE_MESSAGE`, `NEW_LINE_MESSAGE`,
//!   `ALWAYS_NEW_LINE_MESSAGE` and `ALWAYS_SAME_LINE_MESSAGE`.
//! - [`BraceLayout::new`] once per file, with whether
//!   `config.cop_enabled?('Lint/HeredocMethodCallPosition')` holds (read it
//!   in `configure` with `Config::cop_enabled_in_config`).
//! - [`BraceLayout::check_brace_layout`]`(literal, nested)`: upstream's
//!   `check_brace_layout(node)`. Returns the offense (at `node.loc.end`,
//!   with its correction as a [`Corrector`], `correctable: false` when the
//!   corrector stays empty) or `None`. `nested` holds a [`Literal`] for
//!   each of the node's Parser descendants of the same kind (the
//!   corrector's `same_kind_as_node?`: the same node type, or any
//!   `send`/`csend` for a call), in any order; only those with a closing
//!   brace matter, and they need no `nested` of their own. A cop that adds
//!   to `ignored_literal?` upstream (`MultilineMethodCallBraceLayout`'s
//!   `single_line_ignoring_receiver?`) skips those nodes itself.
//! - [`BraceLayout::reaches_heredoc_argument_method_chain`]`(literal,
//!   nested)`: whether the corrector of that offense reaches
//!   `correct_heredoc_argument_method_chain`, which raises upstream for a
//!   parent with no `loc.dot` or one the node is an argument of
//!   (`MultilineMethodCallBraceLayout` reproduces the error).
//!
//! What a cop fills in for a [`Literal`] (all ranges are byte ranges into
//! `SourceFile::raw`, as Parser's `source_range`s):
//!
//! - `begin`/`end`: `node.source_range`;
//! - `open`/`close`: `node.loc.begin` / `node.loc.end` (`None` for an
//!   implicit literal, which is ignored);
//! - `children`: what `node.children` is for the corrector and the
//!   mixin's default `children(node)` (array elements, hash pairs, a send's
//!   arguments including a block pass, the args of an `args` node), each
//!   with its Parser range and the Prism node whose subtree holds the
//!   child's Parser descendants. A cop that overrides `children` upstream
//!   (`MultilineMethodCallBraceLayout`: `node.arguments`) passes that list
//!   when it gives the same first and last child;
//! - `descendants`: Prism roots of the node's other Parser descendants
//!   (a call's receiver), scanned with the children for heredocs
//!   (`heredoc_opened_on_closing_brace_line?`);
//! - `chained` / `argument`: rubocop-ast's `node.chained?` (the parent is a
//!   `send`/`csend` whose receiver is the node) and `node.argument?` (the
//!   parent is a `send`, not a `csend`, with the node among its arguments);
//! - `heredoc_argument_method_chain`: when upstream's
//!   `use_heredoc_argument_method_chain?(node.parent)` holds (only a `send`
//!   responds to `first_argument`), the range from `parent.loc.dot` to the
//!   end of `parent.source_range`, which the corrector moves after the
//!   closing brace.
//!
//! Lines and comments are those of the buffer upstream sees: a CRLF is one
//! line break, comments are Prism's (`=begin` blocks included), indexed by
//! the line they start on as `processed_source.comment_index` does.

use crate::cops::FileContext;
use crate::cops::util::{self, line0};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{
    CallNode, InterpolatedStringNode, InterpolatedXStringNode, Location, Node, StringNode, Visit,
    XStringNode,
};
use std::cell::OnceCell;
use std::collections::HashSet;

/// `EnforcedStyle` of the four cops.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Style {
    Symmetrical,
    NewLine,
    SameLine,
}

impl Style {
    /// `ConfigurableEnforcedStyle#style` with the cops' supported styles.
    pub fn from_config(cop_config: &crate::config::CopConfig) -> Result<Style, String> {
        match cop_config.str("EnforcedStyle") {
            Some("symmetrical") => Ok(Style::Symmetrical),
            Some("new_line") => Ok(Style::NewLine),
            Some("same_line") => Ok(Style::SameLine),
            other => Err(format!("unsupported EnforcedStyle {other:?}")),
        }
    }
}

/// The cop's offense messages (`self.class::..._MESSAGE`).
pub struct Messages {
    pub same_line: &'static str,
    pub new_line: &'static str,
    pub always_new_line: &'static str,
    pub always_same_line: &'static str,
}

/// One child of a [`Literal`]: its Parser range and the Prism node whose
/// subtree is the child's.
pub struct Element<'pr> {
    pub begin: usize,
    pub end: usize,
    pub node: Node<'pr>,
}

/// A node upstream calls `check_brace_layout` on (see the module docs).
pub struct Literal<'pr> {
    pub begin: usize,
    pub end: usize,
    pub open: Option<(usize, usize)>,
    pub close: Option<(usize, usize)>,
    pub children: Vec<Element<'pr>>,
    pub descendants: Vec<Node<'pr>>,
    pub chained: bool,
    pub argument: bool,
    pub heredoc_argument_method_chain: Option<(usize, usize)>,
}

/// The mixin for one cop on one file.
pub struct BraceLayout<'a, 'f> {
    file: &'a FileContext<'f>,
    cop_name: &'static str,
    style: Style,
    messages: &'a Messages,
    /// `config.cop_enabled?('Lint/HeredocMethodCallPosition')`.
    heredoc_method_call_position: bool,
    /// `processed_source.comment_index`: the 0-based lines comments start on.
    comment_lines: OnceCell<HashSet<usize>>,
}

impl<'a, 'f> BraceLayout<'a, 'f> {
    pub fn new(
        file: &'a FileContext<'f>,
        cop_name: &'static str,
        style: Style,
        messages: &'a Messages,
        heredoc_method_call_position: bool,
    ) -> Self {
        BraceLayout {
            file,
            cop_name,
            style,
            messages,
            heredoc_method_call_position,
            comment_lines: OnceCell::new(),
        }
    }

    fn src(&self) -> &'a [u8] {
        &self.file.source.raw
    }

    /// `Range#line` of a position.
    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    /// `processed_source.comment_at_line(line)` is not nil.
    fn comment_at_line(&self, line: usize) -> bool {
        self.comment_lines
            .get_or_init(|| {
                self.file
                    .parse
                    .comments()
                    .map(|c| line0(self.file.source, c.location().start() as usize))
                    .collect()
            })
            .contains(&line)
    }

    /// `check_brace_layout(node)`.
    pub fn check_brace_layout(
        &self,
        node: &Literal<'_>,
        nested: &[Literal<'_>],
    ) -> Option<Offense> {
        if self.ignored_literal(node) {
            return None;
        }
        let last = node.children.last()?;
        // If the last node is or contains a conflicting HEREDOC, we don't want
        // to adjust the brace layout because this will result in invalid code.
        if self.last_line_heredoc(last) {
            return None;
        }
        if self.heredoc_opened_on_closing_brace_line(node) {
            return None;
        }
        if self.heredoc_method_call_to_be_repositioned(last) {
            return None;
        }
        self.check(node, nested)
    }

    /// `ignored_literal?`: implicit, empty or single-line.
    fn ignored_literal(&self, node: &Literal<'_>) -> bool {
        node.open.is_none()
            || node.close.is_none()
            || node.children.is_empty()
            || self.line(node.begin) == self.line(node.end)
    }

    /// `check(node)` and `check_symmetrical`/`check_new_line`/`check_same_line`.
    fn check(&self, node: &Literal<'_>, nested: &[Literal<'_>]) -> Option<Offense> {
        let same = self.closing_brace_on_same_line(node);
        let message = match self.style {
            Style::Symmetrical => {
                if self.opening_brace_on_same_line(node) {
                    if same {
                        return None;
                    }
                    self.messages.same_line
                } else {
                    if !same {
                        return None;
                    }
                    self.messages.new_line
                }
            }
            Style::NewLine => {
                if !same {
                    return None;
                }
                self.messages.always_new_line
            }
            Style::SameLine => {
                if same {
                    return None;
                }
                self.messages.always_same_line
            }
        };
        let (b, e) = node.close?;
        let mut o = util::offense(
            self.cop_name,
            Severity::Convention,
            message.to_string(),
            b,
            e,
            None,
        );
        let mut corrector = Corrector::new(self.src().len());
        // A clobbering correction would raise upstream; ours are disjoint or
        // crossing deletions, which the corrector accepts.
        if self.correct(&mut corrector, node, nested).is_ok() && !corrector.is_empty() {
            o.correctable = true;
            o.corrector = Some(corrector);
        }
        Some(o)
    }

    /// `opening_brace_on_same_line?`: `same_line?(node.loc.begin, children.first)`.
    fn opening_brace_on_same_line(&self, node: &Literal<'_>) -> bool {
        match (node.open, node.children.first()) {
            (Some((b, _)), Some(first)) => self.line(b) == self.line(first.begin),
            _ => false,
        }
    }

    /// `closing_brace_on_same_line?`: `node.loc.end.line == children.last.last_line`.
    fn closing_brace_on_same_line(&self, node: &Literal<'_>) -> bool {
        match (node.close, node.children.last()) {
            (Some((b, _)), Some(last)) => self.line(b) == self.line(last.end),
            _ => false,
        }
    }

    /// `last_line_heredoc?(node)`: the child, or a node in it, is a heredoc
    /// whose `heredoc_end` ends on or below the child's last line.
    fn last_line_heredoc(&self, child: &Element<'_>) -> bool {
        let last_line = self.line(child.end);
        any_heredoc(self.src(), &child.node, &mut |h| {
            self.line(h.end_end) >= last_line
        })
    }

    /// `heredoc_opened_on_closing_brace_line?(node)`: a heredoc among the
    /// node's descendants starts on the closing brace's line.
    fn heredoc_opened_on_closing_brace_line(&self, node: &Literal<'_>) -> bool {
        let Some((close, _)) = node.close else {
            return false;
        };
        let line = self.line(close);
        let mut opened_there = |h: Heredoc| self.line(h.open) == line;
        node.children
            .iter()
            .any(|c| any_heredoc(self.src(), &c.node, &mut opened_there))
            || node
                .descendants
                .iter()
                .any(|d| any_heredoc(self.src(), d, &mut opened_there))
    }

    /// `heredoc_method_call_to_be_repositioned?(node)`: with
    /// `Lint/HeredocMethodCallPosition` enabled, a call in the child (or the
    /// child itself) has a heredoc receiver and ends after the heredoc.
    fn heredoc_method_call_to_be_repositioned(&self, child: &Element<'_>) -> bool {
        if !self.heredoc_method_call_position {
            return false;
        }
        let mut v = HeredocCalls {
            src: self.src(),
            found: false,
        };
        v.visit(&child.node);
        v.found
    }

    // -- MultilineLiteralBraceCorrector ---------------------------------

    /// `MultilineLiteralBraceCorrector#call`.
    fn correct(
        &self,
        corrector: &mut Corrector,
        node: &Literal<'_>,
        nested: &[Literal<'_>],
    ) -> Result<(), crate::corrector::CorrectorError> {
        let Some((close_b, close_e)) = node.close else {
            return Ok(());
        };
        if self.closing_brace_on_same_line(node) {
            // correct_same_line_brace
            return corrector.insert_before(close_b, close_e, "\n");
        }
        // When a comment immediately before the closing brace gets in the
        // way of an easy correction, the offense is reported but not
        // corrected.
        if self.new_line_needed_before_closing_brace(node) {
            return Ok(());
        }
        if self.nested_closing_bracket_moved_before_comment(node, nested) {
            return Ok(());
        }
        let Some(end_range) = self.last_element_range_with_trailing_comma(node) else {
            return Ok(());
        };
        let end_pos = end_range.1;
        // correct_next_line_brace
        let (rb, re) = self.space_before_closing_brace(node, end_pos);
        corrector.remove(rb, re)?;
        let content = self.content_if_comment_present(corrector, node)?;
        corrector.insert_before(end_pos, end_pos, content)?;
        // correct_heredoc_argument_method_chain
        if let Some((cb, ce)) = node.heredoc_argument_method_chain {
            corrector.remove(cb, ce)?;
            corrector.insert_after(end_pos, end_pos, self.file.source.text(cb, ce).into_owned())?;
        }
        Ok(())
    }

    /// Whether `MultilineLiteralBraceCorrector#call`, for an offense
    /// [`Self::check_brace_layout`] reported on `node`, gets as far as
    /// `correct_heredoc_argument_method_chain` (it moves the closing brace
    /// to the last element's line). A cop whose upstream corrector raises
    /// there for some parents reproduces that error with this.
    pub fn reaches_heredoc_argument_method_chain(
        &self,
        node: &Literal<'_>,
        nested: &[Literal<'_>],
    ) -> bool {
        !node.children.is_empty()
            && !self.closing_brace_on_same_line(node)
            && !self.new_line_needed_before_closing_brace(node)
            && !self.nested_closing_bracket_moved_before_comment(node, nested)
    }

    /// `new_line_needed_before_closing_brace?(node)`: the last element's
    /// line (after its trailing comma) has a comment and the literal is a
    /// receiver or an argument.
    fn new_line_needed_before_closing_brace(&self, node: &Literal<'_>) -> bool {
        let Some((_, end)) = self.last_element_range_with_trailing_comma(node) else {
            return false;
        };
        self.comment_at_line(self.line(end)) && (node.chained || node.argument)
    }

    /// `nested_closing_bracket_moved_before_comment?`.
    fn nested_closing_bracket_moved_before_comment(
        &self,
        node: &Literal<'_>,
        nested: &[Literal<'_>],
    ) -> bool {
        let Some(last) = node.children.last() else {
            return false;
        };
        let line = self.line(last.end);
        nested.iter().any(|d| {
            self.closing_bracket_on_own_line(d, line)
                && self.closing_bracket_moved_before_comment(d)
        })
    }

    /// `closing_bracket_on_own_line?(descendant, line)`: a `}`, `]` or `)`
    /// on `line`, with only whitespace before it on its line.
    fn closing_bracket_on_own_line(&self, d: &Literal<'_>, line: usize) -> bool {
        let Some((b, e)) = d.close else {
            return false;
        };
        let src = self.src();
        if !matches!(&src[b..e], b"}" | b"]" | b")") || self.line(b) != line {
            return false;
        }
        // `source_line[0...column].strip.empty?`
        let start = util::line_start_of(self.file.source, b);
        src[start..b].iter().all(|&c| util::is_space(c) || c == 0)
    }

    /// `closing_bracket_moved_before_comment?(literal)`.
    fn closing_bracket_moved_before_comment(&self, d: &Literal<'_>) -> bool {
        let Some(last) = d.children.last() else {
            return false;
        };
        if self.new_line_needed_before_closing_brace(d) {
            return false;
        }
        self.comment_before_closing_brace(d, last)
    }

    /// `space_before_closing_brace(end_range)`: the closing brace with the
    /// spaces, line continuations and newlines before it, starting no
    /// earlier than `end_pos`.
    fn space_before_closing_brace(&self, node: &Literal<'_>, end_pos: usize) -> (usize, usize) {
        let (b, e) = node.close.unwrap_or_default();
        let begin = space_left(self.src(), b);
        (begin.max(end_pos), e)
    }

    /// `content_if_comment_present(corrector, node)`.
    fn content_if_comment_present(
        &self,
        corrector: &mut Corrector,
        node: &Literal<'_>,
    ) -> Result<String, crate::corrector::CorrectorError> {
        let (b, e) = node.close.unwrap_or_default();
        match node.children.last() {
            Some(last) if self.comment_before_closing_brace(node, last) => {
                // select_content_to_be_inserted_after_last_element: from the
                // brace to the end of the node's last line, removed.
                let stop = util::line_end_of(self.src(), node.end);
                corrector.remove(b, stop)?;
                Ok(self.file.source.text(b, stop).into_owned())
            }
            _ => Ok(self.file.source.text(b, e).into_owned()),
        }
    }

    /// `comment_before_closing_brace?(literal, last_element)`: a comment
    /// starts on a line from the last element's last line up to, not
    /// including, the closing brace's line.
    fn comment_before_closing_brace(&self, literal: &Literal<'_>, last: &Element<'_>) -> bool {
        let Some((close, _)) = literal.close else {
            return false;
        };
        (self.line(last.end)..self.line(close)).any(|l| self.comment_at_line(l))
    }

    /// `last_element_range_with_trailing_comma(node)`.
    fn last_element_range_with_trailing_comma(&self, node: &Literal<'_>) -> Option<(usize, usize)> {
        let last = node.children.last()?;
        // last_element_trailing_comma_range: the character after
        // `range_with_surrounding_space(last, side: :right)`.
        let after = space_right(self.src(), last.end);
        if self.src().get(after) == Some(&b',') {
            Some((last.begin, after + 1))
        } else {
            Some((last.begin, last.end))
        }
    }
}

/// `range_with_surrounding_space(range, side: :right)` end: spaces and
/// tabs, then newlines (a CRLF is one newline of the buffer).
fn space_right(s: &[u8], mut e: usize) -> usize {
    while e < s.len() && matches!(s[e], b' ' | b'\t') {
        e += 1;
    }
    loop {
        if s.get(e) == Some(&b'\n') {
            e += 1;
        } else if s.get(e) == Some(&b'\r') && s.get(e + 1) == Some(&b'\n') {
            e += 2;
        } else {
            return e;
        }
    }
}

/// `range_with_surrounding_space(range, side: :left, continuations: true)`
/// begin: spaces and tabs, then `\` line continuations, then newlines.
fn space_left(s: &[u8], mut b: usize) -> usize {
    while b > 0 && matches!(s[b - 1], b' ' | b'\t') {
        b -= 1;
    }
    // A line break before `b`: `\n`, or `\r\n` in the raw source.
    let newline_before = |b: usize| -> Option<usize> {
        if b >= 1 && s[b - 1] == b'\n' {
            Some(if b >= 2 && s[b - 2] == b'\r' {
                b - 2
            } else {
                b - 1
            })
        } else {
            None
        }
    };
    while let Some(nb) = newline_before(b) {
        if nb >= 1 && s[nb - 1] == b'\\' {
            b = nb - 1;
        } else {
            break;
        }
    }
    while let Some(nb) = newline_before(b) {
        b = nb;
    }
    b
}

/// A heredoc string node: where it opens and Parser's
/// `loc.heredoc_end.end_pos` (the terminator, without its line break).
#[derive(Clone, Copy)]
struct Heredoc {
    open: usize,
    end_end: usize,
}

fn heredoc(
    src: &[u8],
    opening: Option<Location<'_>>,
    closing: Option<Location<'_>>,
) -> Option<Heredoc> {
    let opening = opening?;
    if !opening.as_slice().starts_with(b"<<") {
        return None;
    }
    let closing = closing?;
    let mut end = closing.end() as usize;
    if end > closing.start() as usize && src[end - 1] == b'\n' {
        end -= 1;
        if end > closing.start() as usize && src[end - 1] == b'\r' {
            end -= 1;
        }
    }
    Some(Heredoc {
        open: opening.start() as usize,
        end_end: end,
    })
}

/// The heredoc a Parser `str`/`dstr`/`xstr` node is, if any.
fn heredoc_of(src: &[u8], node: &Node<'_>) -> Option<Heredoc> {
    if let Some(n) = node.as_string_node() {
        heredoc(src, n.opening_loc(), n.closing_loc())
    } else if let Some(n) = node.as_interpolated_string_node() {
        heredoc(src, n.opening_loc(), n.closing_loc())
    } else if let Some(n) = node.as_x_string_node() {
        heredoc(src, Some(n.opening_loc()), Some(n.closing_loc()))
    } else if let Some(n) = node.as_interpolated_x_string_node() {
        heredoc(src, Some(n.opening_loc()), Some(n.closing_loc()))
    } else {
        None
    }
}

/// Whether `node` or a node in it is a heredoc for which `f` holds.
fn any_heredoc(src: &[u8], node: &Node<'_>, f: &mut dyn FnMut(Heredoc) -> bool) -> bool {
    let mut v = Heredocs {
        src,
        f,
        found: false,
    };
    v.visit(node);
    v.found
}

struct Heredocs<'s, 'f> {
    src: &'s [u8],
    f: &'f mut dyn FnMut(Heredoc) -> bool,
    found: bool,
}

impl Heredocs<'_, '_> {
    fn check(&mut self, node: Node<'_>) {
        if !self.found
            && let Some(h) = heredoc_of(self.src, &node)
        {
            self.found = (self.f)(h);
        }
    }
}

impl<'pr> Visit<'pr> for Heredocs<'_, '_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.check(node.as_node());
    }

    fn visit_x_string_node(&mut self, node: &XStringNode<'pr>) {
        self.check(node.as_node());
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.check(node.as_node());
        if !self.found {
            ruby_prism::visit_interpolated_string_node(self, node);
        }
    }

    fn visit_interpolated_x_string_node(&mut self, node: &InterpolatedXStringNode<'pr>) {
        self.check(node.as_node());
        if !self.found {
            ruby_prism::visit_interpolated_x_string_node(self, node);
        }
    }
}

/// `node.each_node(:call)` looking for a call on a heredoc receiver that
/// ends after the heredoc's terminator.
struct HeredocCalls<'s> {
    src: &'s [u8],
    found: bool,
}

impl<'pr> Visit<'pr> for HeredocCalls<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.found {
            return;
        }
        if let Some(recv) = node.receiver()
            && let Some(h) = heredoc_of(self.src, &recv)
            && h.end_end < util::send_range(node).1
        {
            self.found = true;
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }
}
