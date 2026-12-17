//! `Layout::EmptyLinesAroundBody` (rubocop 1.92.3,
//! `lib/rubocop/cop/mixin/empty_lines_around_body.rb`), shared by the
//! `Layout/EmptyLinesAround{Block,Class,Module,Method,Begin}Body` cops and
//! `Layout/EmptyLinesAroundExceptionHandlingKeywords`.
//!
//! # API
//!
//! - [`Style`]: the mixin's `style` values, read with [`Style::from_config`]
//!   (`ConfigurableEnforcedStyle#style`) or fixed by the cop (upstream's
//!   `def style; :no_empty_lines; end` overrides).
//! - [`Body`], built with [`Body::from_prism`]: Parser's body node (`nil`, a
//!   statement, a `begin`, a `rescue`/`ensure`) as the mixin reads it: its
//!   first and last line, and for the `empty_lines_special` and
//!   `empty_lines_except_namespace` styles its children.
//! - [`Target`]: the node being checked (`node.single_line?`,
//!   `node.source_range.first_line`/`last_line`).
//! - [`Checker`]: one per file and cop; holds the cop's offenses and
//!   `current_offense_locations`. Its methods carry upstream's names:
//!   [`Checker::check`] (`check(node, body, adjusted_first_line:)`),
//!   [`Checker::check_line`] (for cops with their own messages, such as
//!   `EmptyLinesAroundExceptionHandlingKeywords`), [`Checker::message`] and
//!   [`Checker::add_offense`] (for offenses of the cop's own, such as
//!   `EmptyLinesAroundMethodBody`'s endless-method one).
//!
//! Lines are 1-based where upstream's are (`node.first_line`), and 0-based
//! indices into `processed_source.lines` where upstream indexes it
//! (`check_line`'s `line`). Emptiness is `String#empty?` on
//! `Buffer#source_lines` (`SourceFile::line_bytes`): a whitespace-only line
//! is not empty, a CRLF (or `\r\r\n`) line is.
//!
//! # Quirks kept
//!
//! - `check_line` reports `source_range(buffer, line + offset, 0)`, one
//!   character at the start of a line. Under `no_empty_lines` that is the
//!   empty line's line break (both bytes of a CRLF); the correction removes
//!   it. Under `empty_lines` it is the first character of the line that
//!   needs a blank line above it, and the correction replaces the line break
//!   before it with `"\n\n"`.
//! - The offset is 2 only when the message includes `"end."`, which is how
//!   upstream tells an `end` check from a `beginning` one.
//! - `empty_lines` skips a line whose first token is `.` or `&.`
//!   (`leading_dot_line?`), so it reads tokens only under that style.
//! - `MSG_DEFERRED` has no final period.

#![allow(dead_code)] // not every cop uses every part

use crate::config::CopConfig;
use crate::cops::FileContext;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use crate::tokens::Kind;
use ruby_prism::{BeginNode, Location, Node};
use std::collections::HashSet;

/// `MSG_EXTRA`, formatted by [`Checker::message`].
pub const MSG_EXTRA: &str = "Extra empty line detected at %<kind>s body %<location>s.";
/// `MSG_MISSING`, formatted by [`Checker::message`].
pub const MSG_MISSING: &str = "Empty line missing at %<kind>s body %<location>s.";

/// `EnforcedStyle` values the mixin understands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Style {
    NoEmptyLines,
    EmptyLines,
    EmptyLinesExceptNamespace,
    EmptyLinesSpecial,
    BeginningOnly,
    EndingOnly,
}

impl Style {
    pub fn parse(name: &str) -> Option<Style> {
        Some(match name {
            "no_empty_lines" => Style::NoEmptyLines,
            "empty_lines" => Style::EmptyLines,
            "empty_lines_except_namespace" => Style::EmptyLinesExceptNamespace,
            "empty_lines_special" => Style::EmptyLinesSpecial,
            "beginning_only" => Style::BeginningOnly,
            "ending_only" => Style::EndingOnly,
            _ => return None,
        })
    }

    /// `ConfigurableEnforcedStyle#style`: `EnforcedStyle`, which must be in
    /// `SupportedStyles` (upstream raises otherwise) and in `native` (the
    /// styles the calling cop handles natively). `Err` sends the cop to the
    /// bridge, which reproduces upstream's behaviour.
    pub fn from_config(cop_config: &CopConfig, native: &[Style]) -> Result<Style, String> {
        let name = cop_config
            .get("EnforcedStyle")
            .and_then(|v| v.as_str())
            .ok_or("EnforcedStyle is not a string")?;
        let style = Style::parse(name)
            .filter(|s| native.contains(s))
            .ok_or_else(|| format!("unsupported EnforcedStyle {name}"))?;
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| s == name)
        {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        Ok(style)
    }
}

/// The node whose body is checked, as `check` reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    /// `node.source_range.first_line`.
    pub first_line: usize,
    /// `node.source_range.last_line`.
    pub last_line: usize,
    /// `node.single_line?`. A Parser block's is `loc.begin.same_line?(loc.end)`,
    /// any other node's is `first_line == last_line`.
    pub single_line: bool,
}

/// Parser's (non-`nil`) body node as the mixin reads it.
pub struct Body<'pr> {
    /// `body.first_line`.
    pub first_line: usize,
    /// `body.last_line`.
    pub last_line: usize,
    shape: Shape<'pr>,
}

enum Shape<'pr> {
    /// `begin_type?`, with its children.
    Begin(Vec<Node<'pr>>),
    /// A single statement.
    Node(Node<'pr>),
    /// A `rescue`/`ensure` node: never a constant definition, never a
    /// statement that requires an empty line.
    Handler,
}

/// A child statement, as `empty_lines_special` reads it.
struct Child {
    first_line: usize,
    last_line: usize,
    constant_definition: bool,
    /// `node.type` when `empty_line_required?(node)`.
    empty_line_required: Option<&'static str>,
}

impl<'pr> Body<'pr> {
    /// Parser's body node for a Prism body (`BlockNode#body`,
    /// `ClassNode#body`, ...): `None` for an empty body, a `StatementsNode`
    /// (one statement, or Parser's implicit `begin` for several), or an
    /// implicit `BeginNode` (Parser's `rescue`/`ensure`).
    pub fn from_prism(src: &SourceFile, body: Option<Node<'pr>>) -> Option<Body<'pr>> {
        let body = body?;
        let line = |offset: usize| src.line_index().line_of(offset) + 1;
        if let Some(stmts) = body.as_statements_node() {
            let list: Vec<Node<'pr>> = stmts.body().iter().collect();
            let first = list.first()?;
            let last = list.last()?;
            let first_line = line(first.location().start() as usize);
            let last_line = line(last.location().end() as usize);
            let shape = if list.len() == 1 {
                Shape::node(list.into_iter().next().expect("one statement"))
            } else {
                Shape::Begin(list)
            };
            return Some(Body {
                first_line,
                last_line,
                shape,
            });
        }
        if let Some(begin) = body.as_begin_node()
            && begin.begin_keyword_loc().is_none()
        {
            let (first, last) = handler_range(&begin)?;
            return Some(Body {
                first_line: line(first),
                last_line: line(last),
                shape: Shape::Handler,
            });
        }
        let loc = body.location();
        Some(Body {
            first_line: line(loc.start() as usize),
            last_line: line(loc.end() as usize),
            shape: Shape::node(body),
        })
    }

    fn begin_type(&self) -> bool {
        matches!(self.shape, Shape::Begin(_))
    }

    /// `namespace?(body, with_one_child:)`.
    fn namespace(&self, with_one_child: bool) -> bool {
        match &self.shape {
            Shape::Begin(children) => {
                !with_one_child && children.iter().all(|c| constant_definition(c))
            }
            Shape::Node(n) => constant_definition(n),
            Shape::Handler => false,
        }
    }

    /// `first_child_requires_empty_line?(body)`.
    fn first_child_requires_empty_line(&self) -> bool {
        match &self.shape {
            // `empty_line_required?(nil)` for `()` is false.
            Shape::Begin(children) => children
                .first()
                .is_some_and(|c| empty_line_required(c).is_some()),
            Shape::Node(n) => empty_line_required(n).is_some(),
            Shape::Handler => false,
        }
    }

    /// `first_empty_line_required_child(body)` with its `left_sibling`'s
    /// last line, as `check_deferred_empty_line` reads them.
    fn first_empty_line_required_child(&self, src: &SourceFile) -> Option<(Child, Option<usize>)> {
        match &self.shape {
            Shape::Begin(children) => {
                let i = children
                    .iter()
                    .position(|c| empty_line_required(c).is_some())?;
                let prev = i.checked_sub(1).map(|j| child(src, &children[j]).last_line);
                Some((child(src, &children[i]), prev))
            }
            // Unreachable upstream (`first_child_requires_empty_line?` was
            // true), where `left_sibling` would be the parent's child.
            Shape::Node(n) if empty_line_required(n).is_some() => Some((child(src, n), None)),
            _ => None,
        }
    }
}

impl<'pr> Shape<'pr> {
    /// A single statement; `(...)` is Parser's `begin` with the statements
    /// inside.
    fn node(n: Node<'pr>) -> Shape<'pr> {
        if let Some(parens) = n.as_parentheses_node() {
            let children = match parens.body() {
                None => vec![],
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().collect(),
                    None => vec![b],
                },
            };
            return Shape::Begin(children);
        }
        Shape::Node(n)
    }
}

/// Parser's `rescue`/`ensure` expression (`eh_keyword_map`) for an implicit
/// Prism `BeginNode`: from the statements (or the first `rescue`, or the
/// `ensure` keyword) to the `ensure` body (or keyword), else the `else` body
/// (or keyword), else the last `rescue` clause.
fn handler_range(begin: &BeginNode<'_>) -> Option<(usize, usize)> {
    let stmts_range = |s: Option<ruby_prism::StatementsNode<'_>>| {
        let s = s?;
        let list: Vec<Node<'_>> = s.body().iter().collect();
        Some((
            list.first()?.location().start() as usize,
            list.last()?.location().end() as usize,
        ))
    };
    let body = stmts_range(begin.statements());
    let mut rescues = vec![];
    let mut next = begin.rescue_clause();
    while let Some(r) = next {
        next = r.subsequent();
        rescues.push(r);
    }
    let first = match (body, rescues.first(), begin.ensure_clause()) {
        (Some((b, _)), _, _) => b,
        (None, Some(r), _) => r.keyword_loc().start() as usize,
        (None, None, Some(e)) => e.ensure_keyword_loc().start() as usize,
        (None, None, None) => return None,
    };
    let last = if let Some(e) = begin.ensure_clause() {
        stmts_range(e.statements()).map_or(e.ensure_keyword_loc().end() as usize, |(_, e)| e)
    } else if let Some(e) = begin.else_clause() {
        stmts_range(e.statements()).map_or(e.else_keyword_loc().end() as usize, |(_, e)| e)
    } else if let Some(r) = rescues.last() {
        // `rescue_body_map`: the body, else `then`, else the variable, else
        // the exception list, else the keyword.
        stmts_range(r.statements())
            .map(|(_, e)| e)
            .or_else(|| r.then_keyword_loc().map(|l| l.end() as usize))
            .or_else(|| r.reference().map(|n| n.location().end() as usize))
            .or_else(|| {
                r.exceptions()
                    .iter()
                    .last()
                    .map(|n| n.location().end() as usize)
            })
            .unwrap_or(r.keyword_loc().end() as usize)
    } else {
        body?.1
    };
    Some((first, last))
}

fn child(src: &SourceFile, n: &Node<'_>) -> Child {
    let loc = n.location();
    Child {
        first_line: src.line_index().line_of(loc.start() as usize) + 1,
        last_line: src.line_index().line_of(loc.end() as usize) + 1,
        constant_definition: constant_definition(n),
        empty_line_required: empty_line_required(n),
    }
}

/// `constant_definition?`: `{class module}`.
fn constant_definition(n: &Node<'_>) -> bool {
    n.as_class_node().is_some() || n.as_module_node().is_some()
}

/// `access_modifier_send?`: `(send nil? {:private :protected :public})`,
/// with no arguments (a `&blk` is one in Parser) and no block literal
/// (Parser's `block` wraps the `send`).
fn access_modifier_send(n: &Node<'_>) -> bool {
    n.as_call_node().is_some_and(|c| {
        c.receiver().is_none()
            && c.arguments().is_none()
            && c.block().is_none()
            && matches!(c.name().as_slice(), b"private" | b"protected" | b"public")
    })
}

/// `empty_line_required?`: `{any_def class module #access_modifier_send?
/// [{(if _ #access_modifier_send? nil?) (if _ nil? #access_modifier_send?)}
/// modifier_form?]}`, as the matched node's Parser type.
fn empty_line_required(n: &Node<'_>) -> Option<&'static str> {
    if let Some(d) = n.as_def_node() {
        return Some(if d.receiver().is_some() {
            "defs"
        } else {
            "def"
        });
    }
    if n.as_class_node().is_some() {
        return Some("class");
    }
    if n.as_module_node().is_some() {
        return Some("module");
    }
    if access_modifier_send(n) {
        return Some("send");
    }
    let single = |s: Option<ruby_prism::StatementsNode<'_>>| {
        s.is_some_and(|s| {
            let mut it = s.body().iter();
            matches!((it.next(), it.next()), (Some(x), None) if access_modifier_send(&x))
        })
    };
    if let Some(i) = n.as_if_node()
        && i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
        && i.end_keyword_loc().is_none()
        && i.subsequent().is_none()
        && single(i.statements())
    {
        return Some("if");
    }
    if let Some(u) = n.as_unless_node()
        && u.end_keyword_loc().is_none()
        && u.else_clause().is_none()
        && single(u.statements())
    {
        return Some("if");
    }
    None
}

/// The mixin's state for one cop over one file.
pub struct Checker<'a, 'f> {
    file: &'a FileContext<'f>,
    cop_name: &'static str,
    /// `self.class::KIND`.
    kind: &'static str,
    /// The cop's `style` (what `valid_body_style?` reads).
    style: Style,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    /// `processed_source.lines.size` when the cop opted in with
    /// [`Checker::with_lines_len`]; `None` reads every buffer line.
    lines_len: Option<usize>,
    /// The current [`Checker::check`] read a line past `lines_len`, where
    /// upstream raises `NoMethodError` (`nil.empty?`) and stops.
    raised: bool,
}

impl<'a, 'f> Checker<'a, 'f> {
    pub fn new(
        file: &'a FileContext<'f>,
        cop_name: &'static str,
        kind: &'static str,
        style: Style,
    ) -> Checker<'a, 'f> {
        Checker {
            file,
            cop_name,
            kind,
            style,
            offenses: vec![],
            seen: HashSet::new(),
            lines_len: None,
            raised: false,
        }
    }

    /// Opts in to upstream's `NoMethodError` on a line past
    /// `processed_source.lines` (see [`lines_len`]): [`Checker::check`] then
    /// stops at that read, and [`Checker::take_raised`] reports it.
    pub fn with_lines_len(mut self, lines_len: usize) -> Self {
        self.lines_len = Some(lines_len);
        self
    }

    /// Whether the last [`Checker::check`] raised (clears the flag).
    pub fn take_raised(&mut self) -> bool {
        std::mem::take(&mut self.raised)
    }

    /// A read of the 0-based `line` in `processed_source.lines` returns
    /// `nil` (only with [`Checker::with_lines_len`]).
    fn past_lines(&self, line: usize) -> bool {
        self.lines_len.is_some_and(|n| line >= n)
    }

    pub fn into_offenses(self) -> Vec<Offense> {
        self.offenses
    }

    fn src(&self) -> &'a SourceFile {
        self.file.source
    }

    /// `check(node, body, adjusted_first_line:)`.
    pub fn check(
        &mut self,
        node: Target,
        body: Option<&Body<'_>>,
        adjusted_first_line: Option<usize>,
    ) {
        self.raised = false;
        if self.valid_body_style(body) {
            return;
        }
        if node.single_line {
            return;
        }
        let first_line = adjusted_first_line.unwrap_or(node.first_line);
        let last_line = node.last_line;
        if first_line >= last_line {
            return;
        }
        match self.style {
            Style::EmptyLinesExceptNamespace => {
                self.check_empty_lines_except_namespace(body, first_line, last_line)
            }
            Style::EmptyLinesSpecial => self.check_empty_lines_special(body, first_line, last_line),
            style => self.check_both(style, body, first_line, last_line),
        }
    }

    fn check_empty_lines_except_namespace(
        &mut self,
        body: Option<&Body<'_>>,
        first_line: usize,
        last_line: usize,
    ) {
        // `namespace?(nil)` raises upstream; `valid_body_style?` already
        // returned for a nil body under this style.
        let Some(b) = body else { return };
        if b.namespace(true) {
            self.check_both(Style::NoEmptyLines, body, first_line, last_line);
        } else {
            self.check_both(Style::EmptyLines, body, first_line, last_line);
        }
    }

    fn check_empty_lines_special(
        &mut self,
        body: Option<&Body<'_>>,
        first_line: usize,
        last_line: usize,
    ) {
        let Some(b) = body else { return };
        if b.namespace(true) {
            self.check_both(Style::NoEmptyLines, body, first_line, last_line);
        } else {
            if b.first_child_requires_empty_line() {
                self.check_beginning(Style::EmptyLines, body, first_line);
            } else {
                self.check_beginning(Style::NoEmptyLines, body, first_line);
                self.check_deferred_empty_line(b);
            }
            self.check_ending(Style::EmptyLines, body, last_line);
        }
    }

    fn check_both(
        &mut self,
        style: Style,
        body: Option<&Body<'_>>,
        first_line: usize,
        last_line: usize,
    ) {
        match style {
            Style::BeginningOnly => {
                self.check_beginning(Style::EmptyLines, body, first_line);
                self.check_ending(Style::NoEmptyLines, body, last_line);
            }
            Style::EndingOnly => {
                self.check_beginning(Style::NoEmptyLines, body, first_line);
                self.check_ending(Style::EmptyLines, body, last_line);
            }
            _ => {
                self.check_beginning(style, body, first_line);
                self.check_ending(style, body, last_line);
            }
        }
    }

    fn check_beginning(&mut self, style: Style, body: Option<&Body<'_>>, first_line: usize) {
        if style == Style::EmptyLines && body.is_some_and(|b| b.first_line == first_line) {
            return;
        }
        self.check_source(style, first_line, "beginning");
    }

    fn check_ending(&mut self, style: Style, body: Option<&Body<'_>>, last_line: usize) {
        if style == Style::EmptyLines && body.is_some_and(|b| b.last_line == last_line) {
            return;
        }
        self.check_source(style, last_line - 2, "end");
    }

    fn check_source(&mut self, style: Style, line_no: usize, desc: &str) {
        if self.raised {
            return;
        }
        match style {
            Style::NoEmptyLines => {
                let msg = self.message(MSG_EXTRA, desc);
                self.check_line(style, line_no, &msg, |l| l.is_empty());
            }
            Style::EmptyLines => {
                let msg = self.message(MSG_MISSING, desc);
                self.check_line(style, line_no, &msg, |l| !l.is_empty());
            }
            _ => {}
        }
    }

    /// `check_line(style, line, msg) { |line| ... }`: `line` is a 0-based
    /// index into `processed_source.lines` (non-negative here; upstream's
    /// negative index would read from the end); `pred` gets that line.
    pub fn check_line(
        &mut self,
        style: Style,
        line: usize,
        msg: &str,
        pred: impl FnOnce(&[u8]) -> bool,
    ) {
        let src = self.src();
        if self.past_lines(line) {
            self.raised = true;
            return;
        }
        if line >= src.line_count() || !pred(&src.line_bytes(line)) {
            return;
        }
        let offset = if style == Style::EmptyLines && msg.contains("end.") {
            2
        } else {
            1
        };
        if style == Style::EmptyLines && self.leading_dot_line(line + offset) {
            return;
        }
        let (begin, end) = line_char(src, line + offset);
        let edit = empty_line_correction(src, style, begin, end);
        self.add_offense(begin, end, msg.to_string(), edit.into_iter().collect());
    }

    /// `leading_dot_line?(line)`: the first token on the 1-based `line` is
    /// `.` or `&.`.
    fn leading_dot_line(&self, line: usize) -> bool {
        let src = self.src();
        if line == 0 || line > src.line_index().line_count() {
            return false;
        }
        let tokens = self.file.tokens();
        let start = src.line_index().line_start(line - 1);
        tokens.first_index_of(start).is_some_and(|i| {
            let t = tokens.sorted_at(i);
            tokens.line(t) == line && matches!(t.kind, Kind::tDOT | Kind::tANDDOT)
        })
    }

    /// `check_deferred_empty_line(body)`.
    fn check_deferred_empty_line(&mut self, body: &Body<'_>) {
        if self.raised {
            return;
        }
        let src = self.src();
        let Some((node, left_last_line)) = body.first_empty_line_required_child(src) else {
            return;
        };
        // `same_line_as_previous_statement?`
        if left_last_line == Some(node.first_line) {
            return;
        }
        let line = previous_line_ignoring_comments(src, node.first_line, self.lines_len);
        if self.past_lines(line) {
            self.raised = true;
            return;
        }
        if src.line_bytes(line).is_empty() {
            return;
        }
        let (begin, end) = line_char(src, line + 2);
        let edit = empty_line_correction(src, Style::EmptyLines, begin, end);
        let msg = format!(
            "Empty line missing before first {} definition",
            node.empty_line_required.unwrap_or_default()
        );
        self.add_offense(begin, end, msg, edit.into_iter().collect());
    }

    /// `message(type, desc)`: `MSG_EXTRA` or `MSG_MISSING` with the cop's
    /// `KIND`.
    pub fn message(&self, template: &str, desc: &str) -> String {
        template
            .replace("%<kind>s", self.kind)
            .replace("%<location>s", desc)
    }

    /// `valid_body_style?(body)`.
    fn valid_body_style(&self, body: Option<&Body<'_>>) -> bool {
        body.is_none() && self.style != Style::NoEmptyLines
    }

    /// `add_offense(range, message:)` with a corrector's edits: drops a
    /// range already reported. Returns whether it was added.
    pub fn add_offense(
        &mut self,
        begin: usize,
        end: usize,
        message: String,
        edits: Vec<Edit>,
    ) -> bool {
        if !self.seen.insert((begin, end)) {
            return false;
        }
        self.offenses.push(Offense {
            cop_name: self.cop_name.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits,
            ..Default::default()
        });
        true
    }
}

/// `previous_line_ignoring_comments(send_line)`: the 0-based index of the
/// last line before the 1-based `send_line` that is not a comment line (a
/// line past `lines_len` reads `nil`, which `comment_line?` rejects).
fn previous_line_ignoring_comments(
    src: &SourceFile,
    send_line: usize,
    lines_len: Option<usize>,
) -> usize {
    let Some(start) = send_line.checked_sub(2) else {
        return 0;
    };
    (0..=start)
        .rev()
        .find(|&l| lines_len.is_some_and(|n| l >= n) || !comment_line(&src.line_bytes(l)))
        .unwrap_or(0)
}

/// `processed_source.lines.size`: all of `Buffer#source_lines` unless one
/// is `__END__` (`trim_lines_after_data_marker`), then up to the first such
/// line at an index at or after the last token's (1-based) line.
pub fn lines_len(file: &FileContext<'_>) -> usize {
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

/// `comment_line?(line)`: `/^\s*#/` (the line holds no line break).
fn comment_line(line: &[u8]) -> bool {
    line.iter()
        .find(|&&b| !matches!(b, b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c))
        == Some(&b'#')
}

/// `source_range(buffer, line, 0)`: the first character of the 1-based
/// `line` (a CRLF is one character), as raw byte offsets.
fn line_char(src: &SourceFile, line: usize) -> (usize, usize) {
    let begin = if line == 0 {
        0
    } else {
        src.line_index().line_start(line - 1)
    };
    (begin, char_end(src, begin))
}

/// The byte after the buffer character at `b`.
fn char_end(src: &SourceFile, b: usize) -> usize {
    let raw = &src.raw;
    match raw.get(b) {
        None => b,
        Some(b'\n') => b + 1,
        Some(b'\r') if raw.get(b + 1) == Some(&b'\n') => b + 2,
        Some(_) => {
            let line0 = src.line_index().line_of(b);
            let col = src.line_index().line_col(b).1;
            src.byte_at(line0, col + 1).max(b + 1)
        }
    }
}

/// `EmptyLineCorrector.correct(corrector, [style, range])`.
fn empty_line_correction(src: &SourceFile, style: Style, begin: usize, end: usize) -> Option<Edit> {
    match style {
        Style::NoEmptyLines => Some(Edit {
            begin,
            end,
            replacement: vec![],
            replacement_json: None,
        }),
        Style::EmptyLines => {
            // `range.begin.adjust(begin_pos: -1)`: the character before.
            let raw = &src.raw;
            let prev = if begin >= 2 && raw[begin - 1] == b'\n' && raw[begin - 2] == b'\r' {
                begin - 2
            } else {
                begin.saturating_sub(1)
            };
            Some(Edit {
                begin: prev,
                end: begin,
                replacement: b"\n\n".to_vec(),
                replacement_json: None,
            })
        }
        _ => None,
    }
}

/// The 1-based line of a Prism location's start.
pub fn first_line(src: &SourceFile, loc: &Location<'_>) -> usize {
    src.line_index().line_of(loc.start() as usize) + 1
}

/// The 1-based line of a Prism location's end (`Range#last_line`: the
/// line of `end_pos`).
pub fn last_line(src: &SourceFile, loc: &Location<'_>) -> usize {
    src.line_index().line_of(loc.end() as usize) + 1
}

#[cfg(test)]
mod tests;
