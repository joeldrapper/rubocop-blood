//! `PrecedingFollowingAlignment` (rubocop 1.92.3), shared by the `Layout`
//! cops that allow extra spacing for alignment (`Layout/ExtraSpacing` and
//! `Layout/SpaceAroundOperators`).
//!
//! Build one [`Alignment`] per file with [`Alignment::new`]; everything it
//! derives (lines, token positions, comment lines, assignment tokens,
//! definition boundaries, alignment groups) is computed on first use and
//! cached for the file, as upstream's `@ivar ||=` memoization does.
//!
//! API (upstream's method names; lines are 1-based unless noted, ranges are
//! [`Rng`] byte ranges into `SourceFile::raw`, tokens are indices into
//! `Tokens::as_slice()`):
//!
//! - [`Alignment::aligned_with_something`], [`Alignment::aligned_with_operator`]:
//!   `aligned_with_something?(range)` / `aligned_with_operator?(range)`.
//! - [`Alignment::aligned_with_preceding_equals_operator`],
//!   [`Alignment::aligned_with_subsequent_equals_operator`]: take a token
//!   index, return [`EqualsAlignment`] (`:yes`/`:no`/`:none`);
//!   [`Alignment::aligned_with_preceding_equals_range`] and
//!   [`Alignment::aligned_with_subsequent_equals_range`] take a range, for
//!   upstream's `Token.new(range, nil, range.source)`.
//! - [`Alignment::assignment_tokens`] (in token order) and
//!   [`Alignment::is_assignment_token`]; [`Alignment::relevant_assignment_lines`],
//!   [`Alignment::alignment_lines`] (with upstream's per-line cache: a line
//!   gets the group of the first line in it that was asked about),
//!   [`Alignment::definition_boundary_lines`], [`Alignment::aligned_comment_lines`].
//! - Helpers the cops share: [`Alignment::pos`] (a token's line, column,
//!   last column and character offsets), [`Alignment::lines_len`]
//!   (`processed_source.lines.size`, which stops at `__END__`),
//!   [`Alignment::line_indentation`], [`Alignment::line_blank`],
//!   [`Alignment::line_char_len`].
//!
//! Columns and lengths are counted in characters, as upstream does.

#![allow(dead_code)] // not every cop uses every part

use crate::cops::FileContext;
use crate::source::SourceFile;
use crate::tokens::{Kind, Tokens};
use ruby_prism::{DefNode, Node, OptionalParameterNode, Visit};
use std::borrow::Cow;
use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// `ASSIGNMENT_OR_COMPARISON_TOKENS`.
pub const ASSIGNMENT_OR_COMPARISON_TOKENS: [Kind; 8] = [
    Kind::tEQL,
    Kind::tEQ,
    Kind::tEQQ,
    Kind::tNEQ,
    Kind::tLEQ,
    Kind::tGEQ,
    Kind::tOP_ASGN,
    Kind::tLSHFT,
];

pub fn assignment_or_comparison(k: Kind) -> bool {
    ASSIGNMENT_OR_COMPARISON_TOKENS.contains(&k)
}

/// A source range (`Parser::Source::Range`) as byte offsets into the raw source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rng {
    pub begin: usize,
    pub end: usize,
}

/// The result of `aligned_with_equals_sign`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EqualsAlignment {
    Yes,
    No,
    None,
}

/// A token's (or range's) position as upstream sees it.
#[derive(Clone, Copy, Debug, Default)]
pub struct TokPos {
    /// `line` (1-based), `column` and `last_column` (characters).
    pub line: usize,
    pub col: usize,
    pub last_col: usize,
    /// `begin_pos` / `end_pos` (characters from the start of the buffer).
    pub begin_c: usize,
    pub end_c: usize,
}

/// One buffer line (`processed_source.lines[i]`): UTF-8 text, or raw bytes
/// for a binary file (then one byte is one character).
pub struct Line<'f> {
    text: Cow<'f, [u8]>,
    /// Bytes are characters (ASCII text or a binary file).
    bytewise: bool,
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

impl<'f> Line<'f> {
    pub fn bytes(&self) -> &[u8] {
        &self.text
    }

    pub fn char_len(&self) -> usize {
        if self.bytewise {
            self.text.len()
        } else {
            self.text.iter().filter(|&&b| (b & 0xC0) != 0x80).count()
        }
    }

    /// Byte offset of character `c` (`c` may be the length).
    fn byte_of_char(&self, c: usize) -> Option<usize> {
        if self.bytewise {
            return (c <= self.text.len()).then_some(c);
        }
        let mut n = 0;
        for (i, &b) in self.text.iter().enumerate() {
            if (b & 0xC0) != 0x80 {
                if n == c {
                    return Some(i);
                }
                n += 1;
            }
        }
        (n == c).then_some(self.text.len())
    }

    /// Ruby's `line[start, len]`: `None` when `start` is out of range.
    pub fn slice(&self, start: i64, len: usize) -> Option<&[u8]> {
        let total = self.char_len() as i64;
        let start = if start < 0 { start + total } else { start };
        if start < 0 || start > total {
            return None;
        }
        let b = self.byte_of_char(start as usize)?;
        let end_c = (start as usize + len).min(total as usize);
        let e = self.byte_of_char(end_c)?;
        Some(&self.text[b..e])
    }

    /// `line =~ /\S/` (a character index; the prefix is ASCII whitespace).
    pub fn first_non_space(&self) -> Option<usize> {
        self.text.iter().position(|&b| !is_space(b))
    }

    /// `line.match(/^(\s*)/)[1].length`.
    pub fn indentation(&self) -> usize {
        self.text.iter().take_while(|&&b| is_space(b)).count()
    }

    /// RuboCop's `String#blank?`: `empty? || lstrip.empty?` (`lstrip` also
    /// removes NUL).
    pub fn blank(&self) -> bool {
        self.text.iter().all(|&b| is_space(b) || b == 0)
    }
}

/// A line range iterated as `a.downto(b)` or `a.upto(b)`.
#[derive(Clone, Copy, Debug)]
pub struct LineRange {
    pub first: i64,
    pub last: i64,
    pub down: bool,
}

impl LineRange {
    pub fn downto(first: usize, last: usize) -> LineRange {
        LineRange {
            first: first as i64,
            last: last as i64,
            down: true,
        }
    }

    pub fn upto(first: usize, last: usize) -> LineRange {
        LineRange {
            first: first as i64,
            last: last as i64,
            down: false,
        }
    }

    pub fn iter(self) -> impl Iterator<Item = usize> {
        let (a, b, down) = (self.first, self.last, self.down);
        let n = if down { a - b + 1 } else { b - a + 1 }.max(0);
        (0..n).map(move |k| (if down { a - k } else { a + k }) as usize)
    }
}

/// Which `aligned_with_adjacent_line?` predicate to use.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Predicate {
    /// `aligned_token?`: `aligned_words?` or `aligned_equals_operator?`.
    Token,
    /// `aligned_operator?`: `aligned_identical?` or `aligned_equals_operator?`.
    Operator,
}

/// What `assignment_tokens` and its derived sets hold.
struct Assignments {
    tokens: Vec<usize>,
    set: HashSet<usize>,
    lines: HashSet<usize>,
    interrupting: HashSet<usize>,
}

/// An alignment group: an id (equal ids, equal groups) and its lines.
pub type Group = (usize, Rc<Vec<usize>>);

/// `PrecedingFollowingAlignment` for one file.
pub struct Alignment<'f> {
    pub src: &'f SourceFile,
    pub toks: &'f Tokens<'f>,
    root: Node<'f>,
    data_start: Option<usize>,
    binary: bool,
    pos: Vec<TokPos>,
    lines: OnceCell<Vec<Line<'f>>>,
    lines_len: OnceCell<usize>,
    aligned_comment_lines: OnceCell<HashSet<usize>>,
    definition_boundary_lines: OnceCell<HashSet<usize>>,
    first_operator_by_line: OnceCell<HashMap<usize, usize>>,
    assignments: OnceCell<Assignments>,
    /// `@alignment_lines_by_line`: line -> (group id, group).
    alignment_cache: RefCell<HashMap<usize, Group>>,
    next_group: std::cell::Cell<usize>,
}

impl<'f> Alignment<'f> {
    pub fn new(file: &'f FileContext<'_>) -> Alignment<'f> {
        let toks: &'f Tokens<'f> = file.tokens();
        let idx = file.source.line_index();
        let pos = toks
            .as_slice()
            .iter()
            .map(|t| {
                let (line, col) = idx.line_col(t.begin);
                let (_, last_col) = idx.line_col(t.end);
                TokPos {
                    line,
                    col,
                    last_col,
                    begin_c: idx.char_offset(t.begin),
                    end_c: idx.char_offset(t.end),
                }
            })
            .collect();
        Alignment {
            src: file.source,
            toks,
            root: file.parse.node(),
            data_start: file.parse.data_loc().map(|l| l.start() as usize),
            binary: file.source.encoding().is_binary(),
            pos,
            lines: OnceCell::new(),
            lines_len: OnceCell::new(),
            aligned_comment_lines: OnceCell::new(),
            definition_boundary_lines: OnceCell::new(),
            first_operator_by_line: OnceCell::new(),
            assignments: OnceCell::new(),
            alignment_cache: RefCell::new(HashMap::new()),
            next_group: std::cell::Cell::new(0),
        }
    }

    /// The Prism root node.
    pub fn root(&self) -> &Node<'f> {
        &self.root
    }

    /// Position of token `i`.
    pub fn pos(&self, i: usize) -> &TokPos {
        &self.pos[i]
    }

    /// Position of a range.
    pub fn range_pos(&self, r: Rng) -> TokPos {
        let idx = self.src.line_index();
        let (line, col) = idx.line_col(r.begin);
        let (_, last_col) = idx.line_col(r.end);
        TokPos {
            line,
            col,
            last_col,
            begin_c: idx.char_offset(r.begin),
            end_c: idx.char_offset(r.end),
        }
    }

    /// `range.source`, as UTF-8 (raw bytes for a binary file), CRLF as LF.
    pub fn source(&self, r: Rng) -> Cow<'_, [u8]> {
        if self.binary {
            let s = &self.src.raw[r.begin..r.end];
            if s.windows(2).any(|w| w == b"\r\n") {
                let mut v = Vec::with_capacity(s.len());
                for (i, &b) in s.iter().enumerate() {
                    if !(b == b'\r' && s.get(i + 1) == Some(&b'\n')) {
                        v.push(b);
                    }
                }
                return Cow::Owned(v);
            }
            return Cow::Borrowed(s);
        }
        match self.src.text(r.begin, r.end) {
            Cow::Borrowed(s) => Cow::Borrowed(s.as_bytes()),
            Cow::Owned(s) => Cow::Owned(s.into_bytes()),
        }
    }

    fn char_count(&self, s: &[u8]) -> usize {
        if self.binary {
            s.len()
        } else {
            s.iter().filter(|&&b| (b & 0xC0) != 0x80).count()
        }
    }

    /// The buffer's lines (`buffer.source_lines`, 0-based).
    pub fn buffer_lines(&self) -> &[Line<'f>] {
        self.lines.get_or_init(|| {
            (0..self.src.line_count())
                .map(|l| {
                    let text = self.src.line_bytes(l);
                    let bytewise = self.binary || text.is_ascii();
                    Line { text, bytewise }
                })
                .collect()
        })
    }

    /// `processed_source.lines.size` (the lines before a `__END__`).
    pub fn lines_len(&self) -> usize {
        *self.lines_len.get_or_init(|| match self.data_start {
            Some(p) => self.src.line_index().line_of(p),
            None => self.src.line_count(),
        })
    }

    /// `processed_source.lines[line - 1]` (1-based).
    pub fn line(&self, line: usize) -> Option<&Line<'f>> {
        if line == 0 || line > self.lines_len() {
            return None;
        }
        self.buffer_lines().get(line - 1)
    }

    /// `processed_source.line_indentation(line)`.
    pub fn line_indentation(&self, line: usize) -> usize {
        self.line(line).map_or(0, Line::indentation)
    }

    /// `processed_source.lines[line - 1].blank?`.
    pub fn line_blank(&self, line: usize) -> bool {
        self.line(line).is_none_or(Line::blank)
    }

    /// `processed_source.lines[line - 1].length`.
    pub fn line_char_len(&self, line: usize) -> usize {
        self.line(line).map_or(0, Line::char_len)
    }

    /// Indices of the comment tokens, by position (`processed_source.comments`).
    pub fn comment_tokens(&self) -> impl Iterator<Item = usize> + '_ {
        let toks = self.toks.as_slice();
        let mut v: Vec<usize> = (0..toks.len()).filter(|&i| toks[i].comment()).collect();
        v.sort_by_key(|&i| toks[i].begin);
        v.into_iter()
    }

    /// `aligned_comment_lines`: lines of comments that begin their line.
    pub fn aligned_comment_lines(&self) -> &HashSet<usize> {
        self.aligned_comment_lines.get_or_init(|| {
            let buf = self.buffer_lines();
            self.comment_tokens()
                .filter_map(|i| {
                    let p = self.pos[i];
                    let line = buf.get(p.line - 1)?;
                    (line.first_non_space() == Some(p.col)).then_some(p.line)
                })
                .collect()
        })
    }

    pub fn aligned_with_something(&self, range: Rng) -> bool {
        self.aligned_with_adjacent_line(range, Predicate::Token)
    }

    pub fn aligned_with_operator(&self, range: Rng) -> bool {
        self.aligned_with_adjacent_line(range, Predicate::Operator)
    }

    /// `aligned_with_preceding_equals_operator(token)`.
    pub fn aligned_with_preceding_equals_operator(&self, token: usize) -> EqualsAlignment {
        let (r, p) = self.token_range_pos(token);
        self.aligned_with_equals_sign(r, &p, LineRange::downto(p.line, 1))
    }

    /// `aligned_with_subsequent_equals_operator(token)`.
    pub fn aligned_with_subsequent_equals_operator(&self, token: usize) -> EqualsAlignment {
        let (r, p) = self.token_range_pos(token);
        self.aligned_with_equals_sign(r, &p, LineRange::upto(p.line, self.lines_len()))
    }

    /// `aligned_with_preceding_equals_operator(Token.new(range, nil, range.source))`:
    /// the same question for a range that need not be a token of the file.
    pub fn aligned_with_preceding_equals_range(&self, range: Rng) -> EqualsAlignment {
        let p = self.range_pos(range);
        self.aligned_with_equals_sign(range, &p, LineRange::downto(p.line, 1))
    }

    /// `aligned_with_subsequent_equals_operator(Token.new(range, nil, range.source))`.
    pub fn aligned_with_subsequent_equals_range(&self, range: Rng) -> EqualsAlignment {
        let p = self.range_pos(range);
        self.aligned_with_equals_sign(range, &p, LineRange::upto(p.line, self.lines_len()))
    }

    fn token_range_pos(&self, token: usize) -> (Rng, TokPos) {
        let t = &self.toks.as_slice()[token];
        (
            Rng {
                begin: t.begin,
                end: t.end,
            },
            self.pos[token],
        )
    }

    fn aligned_with_adjacent_line(&self, range: Rng, predicate: Predicate) -> bool {
        let p = self.range_pos(range);
        let n = self.lines_len() as i64;
        // 0-based line numbers.
        let pre = LineRange {
            first: p.line as i64 - 2,
            last: 0,
            down: true,
        };
        let post = LineRange {
            first: p.line as i64,
            last: n - 1,
            down: false,
        };
        let ranges = [pre, post];
        if self.aligned_with_any_line(&ranges, range, &p, None, predicate) {
            return true;
        }
        let Some(base) = self.line(p.line).and_then(Line::first_non_space) else {
            // Upstream compares with nil and raises; no token line is blank.
            return false;
        };
        self.aligned_with_any_line(&ranges, range, &p, Some(base), predicate)
    }

    fn aligned_with_any_line(
        &self,
        ranges: &[LineRange],
        range: Rng,
        p: &TokPos,
        indent: Option<usize>,
        predicate: Predicate,
    ) -> bool {
        ranges
            .iter()
            .any(|r| self.aligned_with_line(*r, range, p, indent, predicate))
    }

    fn aligned_with_line(
        &self,
        line_nos: LineRange,
        range: Rng,
        p: &TokPos,
        indent: Option<usize>,
        predicate: Predicate,
    ) -> bool {
        let comments = self.aligned_comment_lines();
        for lineno in line_nos.iter() {
            if comments.contains(&(lineno + 1)) {
                continue;
            }
            let Some(line) = self.line(lineno + 1) else {
                continue;
            };
            let Some(index) = line.first_non_space() else {
                continue;
            };
            if let Some(indent) = indent {
                if index < indent {
                    break;
                }
                if index > indent {
                    continue;
                }
            }
            return match predicate {
                Predicate::Token => {
                    self.aligned_words(range, p, line)
                        || self.aligned_equals_operator(range, p, lineno + 1)
                }
                Predicate::Operator => {
                    self.aligned_identical(range, p, line)
                        || self.aligned_equals_operator(range, p, lineno + 1)
                }
            };
        }
        false
    }

    fn aligned_words(&self, range: Rng, p: &TokPos, line: &Line<'_>) -> bool {
        let left_edge = p.col as i64;
        if let Some(two) = line.slice(left_edge - 1, 2) {
            // `/\s\S/.match?`: two characters, a space and a non-space.
            if two.len() >= 2 && is_space(two[0]) && !is_space(two[1]) {
                return true;
            }
        }
        let token = self.source(range);
        line.slice(left_edge, self.char_count(&token)) == Some(&token[..])
    }

    fn aligned_identical(&self, range: Rng, p: &TokPos, line: &Line<'_>) -> bool {
        let token = self.source(range);
        line.slice(p.col as i64, self.char_count(&token)) == Some(&token[..])
    }

    /// `buffer.line_range(lineno)` in raw byte offsets, consistent with the
    /// tokens' mapping of CRLF sources.
    fn buffer_line_range(&self, lineno: usize) -> Option<Rng> {
        let idx = self.src.line_index();
        let n = idx.line_count();
        if lineno == 0 || lineno > n {
            return None;
        }
        let begin = idx.line_start(lineno - 1);
        let end = if lineno < n {
            let next = idx.line_start(lineno);
            let mut e = next - 1;
            if e > begin && self.src.raw[e - 1] == b'\r' {
                e -= 1;
            }
            e
        } else {
            self.src.raw.len()
        };
        Some(Rng { begin, end })
    }

    /// `aligned_equals_operator?(range, lineno)`.
    fn aligned_equals_operator(&self, range: Rng, p: &TokPos, lineno: usize) -> bool {
        let Some(lr) = self.buffer_line_range(lineno) else {
            return false;
        };
        let Some(op) = self
            .toks
            .within(lr.begin, lr.end)
            .find(|t| assignment_or_comparison(t.kind))
        else {
            return false;
        };
        let op_last_col = self.src.line_index().line_col(op.end).1;
        let source = self.source(range);
        let ends_eq = source.last() == Some(&b'=');
        // aligned_with_preceding_equals?
        if ends_eq && p.last_col == op_last_col {
            return true;
        }
        // aligned_with_append_operator?
        ((&source[..] == b"<<" && op.equal_sign()) || (ends_eq && op.kind == Kind::tLSHFT))
            && p.last_col == op_last_col
    }

    fn aligned_with_equals_sign(
        &self,
        r: Rng,
        p: &TokPos,
        line_range: LineRange,
    ) -> EqualsAlignment {
        let token_line_indent = self.line_indentation(p.line);
        let lines = self.relevant_assignment_lines(line_range);
        let Some(&relevant) = lines.get(1) else {
            return EqualsAlignment::None;
        };
        if self.line_indentation(relevant) < token_line_indent {
            return EqualsAlignment::None;
        }
        if self.line(relevant).is_none() {
            return EqualsAlignment::None;
        }
        if self.aligned_equals_operator(r, p, relevant) {
            EqualsAlignment::Yes
        } else {
            EqualsAlignment::No
        }
    }

    fn assignments(&self) -> &Assignments {
        self.assignments.get_or_init(|| {
            let toks = self.toks.as_slice();
            let ignore = equals_in_def(&self.root);
            let first_op = self.first_operator_by_line();
            let mut seen_lines = HashSet::new();
            let mut tokens = Vec::new();
            for (i, t) in toks.iter().enumerate() {
                if !t.equal_sign() || ignore.contains(&t.begin) {
                    continue;
                }
                let line = self.pos[i].line;
                if !seen_lines.insert(line) {
                    continue;
                }
                if first_op.get(&line) == Some(&i) {
                    tokens.push(i);
                }
            }
            let set: HashSet<usize> = tokens.iter().copied().collect();
            let lines: HashSet<usize> = tokens.iter().map(|&i| self.pos[i].line).collect();
            let interrupting = toks
                .iter()
                .enumerate()
                .filter(|(_, t)| assignment_or_comparison(t.kind))
                .map(|(i, _)| self.pos[i].line)
                .filter(|l| !lines.contains(l))
                .collect();
            Assignments {
                tokens,
                set,
                lines,
                interrupting,
            }
        })
    }

    /// `assignment_tokens`, in token order.
    pub fn assignment_tokens(&self) -> &[usize] {
        &self.assignments().tokens
    }

    /// `assignment_tokens.include?(token)`.
    pub fn is_assignment_token(&self, token: usize) -> bool {
        self.assignments().set.contains(&token)
    }

    /// `assignment_lines.include?(line)`.
    pub fn is_assignment_line(&self, line: usize) -> bool {
        self.assignments().lines.contains(&line)
    }

    fn first_operator_by_line(&self) -> &HashMap<usize, usize> {
        self.first_operator_by_line.get_or_init(|| {
            let mut m = HashMap::new();
            for (i, t) in self.toks.as_slice().iter().enumerate() {
                if assignment_or_comparison(t.kind) {
                    m.entry(self.pos[i].line).or_insert(i);
                }
            }
            m
        })
    }

    /// `first_operator_on_line(line)`.
    pub fn first_operator_on_line(&self, line: usize) -> Option<usize> {
        self.first_operator_by_line().get(&line).copied()
    }

    /// `relevant_assignment_lines(line_range)`.
    pub fn relevant_assignment_lines(&self, line_range: LineRange) -> Vec<usize> {
        let a = self.assignments();
        self.relevant_lines(line_range, &a.interrupting, |l| a.lines.contains(&l))
    }

    /// `alignment_lines(line)`: the group id (stable for a cached group;
    /// fresh when the line is not in its own group, as upstream recomputes
    /// it then) and the group's lines, sorted.
    pub fn alignment_lines(&self, line: usize) -> Group {
        if let Some(g) = self.alignment_cache.borrow().get(&line) {
            return g.clone();
        }
        let comments = self.aligned_comment_lines();
        let bounds = self.definition_boundary_lines();
        let last = self.lines_len();
        let mut lines = self.relevant_lines(LineRange::downto(line, 1), bounds, |l| {
            !comments.contains(&l)
        });
        lines.extend(
            self.relevant_lines(LineRange::upto(line, last), bounds, |l| {
                !comments.contains(&l)
            }),
        );
        lines.sort_unstable();
        lines.dedup();
        let id = self.next_group.get();
        self.next_group.set(id + 1);
        let group = Rc::new(lines);
        let mut cache = self.alignment_cache.borrow_mut();
        for &l in group.iter() {
            cache.insert(l, (id, group.clone()));
        }
        (id, group)
    }

    /// `definition_boundary_lines`: first and last lines of every `def`/`defs`.
    pub fn definition_boundary_lines(&self) -> &HashSet<usize> {
        self.definition_boundary_lines.get_or_init(|| {
            let mut v = DefLines {
                idx: self.src.line_index(),
                lines: HashSet::new(),
            };
            v.visit(&self.root);
            v.lines
        })
    }

    /// `relevant_lines(line_range, boundary_lines) { |line| pred }`.
    pub fn relevant_lines(
        &self,
        line_range: LineRange,
        boundary_lines: &HashSet<usize>,
        pred: impl Fn(usize) -> bool,
    ) -> Vec<usize> {
        let mut result = Vec::new();
        let original_line = line_range.first as usize;
        let original_indent = self.line_indentation(original_line);
        let mut at_level = true;
        for line in line_range.iter() {
            let indent = self.line_indentation(line);
            let blank = self.line_blank(line);
            if (line != original_line && boundary_lines.contains(&line))
                || (indent < original_indent && !blank)
                || (at_level && blank)
            {
                break;
            }
            if pred(line) && indent == original_indent {
                result.push(line);
            }
            if !blank {
                at_level = indent == original_indent;
            }
        }
        result
    }
}

/// `remove_equals_in_def`'s positions: the `=` of every optional argument
/// and of every endless `def` (not `def self.x =`, a `defs`).
fn equals_in_def(root: &Node<'_>) -> HashSet<usize> {
    struct V(HashSet<usize>);
    impl<'pr> Visit<'pr> for V {
        fn visit_optional_parameter_node(&mut self, node: &OptionalParameterNode<'pr>) {
            self.0.insert(node.operator_loc().start() as usize);
            ruby_prism::visit_optional_parameter_node(self, node);
        }
        fn visit_def_node(&mut self, node: &DefNode<'pr>) {
            if node.receiver().is_none()
                && node.end_keyword_loc().is_none()
                && let Some(eq) = node.equal_loc()
            {
                self.0.insert(eq.start() as usize);
            }
            ruby_prism::visit_def_node(self, node);
        }
    }
    let mut v = V(HashSet::new());
    v.visit(root);
    v.0
}

struct DefLines<'i> {
    idx: &'i crate::source::LineIndex,
    lines: HashSet<usize>,
}

impl<'pr> Visit<'pr> for DefLines<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        let loc = node.location();
        self.lines
            .insert(self.idx.line_of(loc.start() as usize) + 1);
        self.lines.insert(self.idx.line_of(loc.end() as usize) + 1);
        ruby_prism::visit_def_node(self, node);
    }
}
