//! Upstream's `RuboCop::Cop::AlignmentCorrector.correct`: shifts every line
//! of a node by a column delta, leaving the insides of strings and heredocs
//! alone, as byte-range edits into the raw source.
//!
//! Positions: upstream works on Parser's buffer (CRLF as LF, characters);
//! the edits here only ever insert or remove spaces and tabs at line
//! starts, so byte arithmetic on the raw source gives the same edits.
//!
//! Two outputs: `correct`/`correct_range` give the flattened `edits` (what
//! `Offense#corrections` shows), and `correct_into`/`correct_range_into`/
//! `align_end_into` make upstream's corrector calls one by one
//! (`insert_before`, `remove`, `replace`, `insert_after`) on a
//! [`Corrector`], so the team's merge combines or clobbers them the way
//! upstream's does (two cops inserting two spaces at one line start make
//! four). [`corrector`] wraps one of those into an `Offense::corrector`.

use crate::corrector::{Corrector, CorrectorError};
use crate::offense::Edit;
use ruby_prism::{CommentType, Node, ParseResult, Visit};

/// The `taboo_ranges` of a file: for every Parser `str`/`dstr`/`xstr` node
/// that has them, the range `inside_string_range` gives (a heredoc's body
/// through its terminator, or a delimited literal's content), keyed by the
/// node's start so a node's descendants can be found by position.
pub struct StringRanges {
    /// `(node start, begin, end)`, sorted by node start.
    ranges: Vec<(usize, usize, usize)>,
    /// `=begin`/`=end` comments, `(begin, end)`.
    doc_comments: Vec<(usize, usize)>,
}

impl StringRanges {
    pub fn new(src: &[u8], parse: &ParseResult<'_>) -> StringRanges {
        let mut v = Collector {
            src,
            ranges: vec![],
        };
        v.visit(&parse.node());
        let mut ranges = v.ranges;
        ranges.sort_unstable();
        let doc_comments = parse
            .comments()
            .filter(|c| c.type_() == CommentType::EmbDocComment)
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        StringRanges {
            ranges,
            doc_comments,
        }
    }

    /// `inside_string_ranges(node)` for a node spanning `begin..end`.
    fn within(&self, begin: usize, end: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
        let i = self.ranges.partition_point(|r| r.0 < begin);
        self.ranges[i..]
            .iter()
            .take_while(move |r| r.0 < end)
            .map(|r| (r.1, r.2))
    }

    /// `block_comment_within?(expr)`.
    fn block_comment_within(&self, begin: usize, end: usize) -> bool {
        self.doc_comments
            .iter()
            .any(|&(b, e)| b >= begin && e <= end)
    }
}

struct Collector<'s> {
    src: &'s [u8],
    ranges: Vec<(usize, usize, usize)>,
}

impl Collector<'_> {
    fn add(
        &mut self,
        node_start: usize,
        opening: Option<ruby_prism::Location<'_>>,
        content_start: Option<usize>,
        closing: Option<ruby_prism::Location<'_>>,
    ) {
        let (Some(open), Some(close)) = (opening, closing) else {
            return;
        };
        if open.as_slice().starts_with(b"<<") {
            // `heredoc_body.join(heredoc_end)`: the body through the
            // terminator, without the terminator's line break.
            let mut end = close.end() as usize;
            if end > 0 && self.src[end - 1] == b'\n' {
                end -= 1;
                if end > 0 && self.src[end - 1] == b'\r' {
                    end -= 1;
                }
            }
            // The body starts at the start of the line holding its first
            // part (a squiggly heredoc's parts may start after indentation).
            let first = content_start.unwrap_or(close.start() as usize);
            let begin = self.src[..first]
                .iter()
                .rposition(|&b| b == b'\n')
                .map_or(0, |p| p + 1);
            self.ranges.push((node_start, begin, end));
        } else {
            self.ranges
                .push((node_start, open.end() as usize, close.start() as usize));
        }
    }
}

impl<'pr> Visit<'pr> for Collector<'_> {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.add(
            node.location().start() as usize,
            node.opening_loc(),
            Some(node.content_loc().start() as usize),
            node.closing_loc(),
        );
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        let content = node
            .parts()
            .iter()
            .next()
            .map(|p| p.location().start() as usize);
        self.add(
            node.location().start() as usize,
            node.opening_loc(),
            content,
            node.closing_loc(),
        );
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.add(
            node.location().start() as usize,
            Some(node.opening_loc()),
            Some(node.content_loc().start() as usize),
            Some(node.closing_loc()),
        );
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        let content = node
            .parts()
            .iter()
            .next()
            .map(|p| p.location().start() as usize);
        self.add(
            node.location().start() as usize,
            Some(node.opening_loc()),
            content,
            Some(node.closing_loc()),
        );
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

/// How lines are re-indented.
#[derive(Clone, Copy, Debug)]
pub struct Indentation {
    /// `Layout/IndentationStyle: EnforcedStyle: tabs`.
    pub using_tabs: bool,
    /// `Layout/IndentationWidth: Width` (default 2), for tab conversion.
    pub width: i64,
}

/// `AlignmentCorrector.correct(corrector, processed_source, node, delta,
/// tab_indentation:)` for the node spanning `begin..end`; the edits it
/// makes (none: upstream's corrector stays empty).
pub fn correct(
    src: &[u8],
    strings: &StringRanges,
    begin: usize,
    end: usize,
    column_delta: i64,
    tab_indentation: bool,
    ind: Indentation,
) -> Vec<Edit> {
    let taboo: Vec<(usize, usize)> = strings.within(begin, end).collect();
    correct_with(
        src,
        strings,
        begin,
        end,
        column_delta,
        tab_indentation,
        ind,
        taboo,
    )
}

/// `AlignmentCorrector.correct` given a source range rather than a node
/// (`inside_string_ranges` then takes every string of the file,
/// `source_string_ranges`, not just the node's own).
pub fn correct_range(
    src: &[u8],
    strings: &StringRanges,
    begin: usize,
    end: usize,
    column_delta: i64,
    tab_indentation: bool,
    ind: Indentation,
) -> Vec<Edit> {
    let taboo: Vec<(usize, usize)> = strings.ranges.iter().map(|r| (r.1, r.2)).collect();
    correct_with(
        src,
        strings,
        begin,
        end,
        column_delta,
        tab_indentation,
        ind,
        taboo,
    )
}

#[allow(clippy::too_many_arguments)]
fn correct_with(
    src: &[u8],
    strings: &StringRanges,
    begin: usize,
    end: usize,
    column_delta: i64,
    tab_indentation: bool,
    ind: Indentation,
    taboo: Vec<(usize, usize)>,
) -> Vec<Edit> {
    ops(
        src,
        strings,
        begin,
        end,
        column_delta,
        tab_indentation,
        ind,
        taboo,
    )
    .into_iter()
    .map(Op::edit)
    .collect()
}

/// One corrector call upstream's `AlignmentCorrector` makes.
enum Op {
    /// `corrector.insert_before(range, ' ' * column_delta)` on the empty
    /// range at a line start.
    InsertBefore(usize, Vec<u8>),
    /// `corrector.remove(range)`.
    Remove(usize, usize),
    /// `corrector.replace(leading_range, target)` (tab indentation).
    Replace(usize, usize, Vec<u8>),
}

impl Op {
    fn edit(self) -> Edit {
        let (begin, end, replacement) = match self {
            Op::InsertBefore(p, t) => (p, p, t),
            Op::Remove(b, e) => (b, e, vec![]),
            Op::Replace(b, e, t) => (b, e, t),
        };
        Edit {
            begin,
            end,
            replacement,
            replacement_json: None,
        }
    }

    fn apply(self, corrector: &mut Corrector) -> Result<(), CorrectorError> {
        match self {
            Op::InsertBefore(p, t) => corrector.insert_before(p, p, t),
            Op::Remove(b, e) => corrector.remove(b, e),
            Op::Replace(b, e, t) => corrector.replace(b, e, t),
        }
    }
}

/// `AlignmentCorrector.correct(corrector, ...)` for the node spanning
/// `begin..end`, made on `corrector` action by action (see [`correct`]).
#[allow(clippy::too_many_arguments)]
pub fn correct_into(
    corrector: &mut Corrector,
    src: &[u8],
    strings: &StringRanges,
    begin: usize,
    end: usize,
    column_delta: i64,
    tab_indentation: bool,
    ind: Indentation,
) -> Result<(), CorrectorError> {
    let taboo: Vec<(usize, usize)> = strings.within(begin, end).collect();
    ops(
        src,
        strings,
        begin,
        end,
        column_delta,
        tab_indentation,
        ind,
        taboo,
    )
    .into_iter()
    .try_for_each(|op| op.apply(corrector))
}

/// [`correct_range`] made on `corrector` action by action.
#[allow(clippy::too_many_arguments)]
pub fn correct_range_into(
    corrector: &mut Corrector,
    src: &[u8],
    strings: &StringRanges,
    begin: usize,
    end: usize,
    column_delta: i64,
    tab_indentation: bool,
    ind: Indentation,
) -> Result<(), CorrectorError> {
    let taboo: Vec<(usize, usize)> = strings.ranges.iter().map(|r| (r.1, r.2)).collect();
    ops(
        src,
        strings,
        begin,
        end,
        column_delta,
        tab_indentation,
        ind,
        taboo,
    )
    .into_iter()
    .try_for_each(|op| op.apply(corrector))
}

/// `AlignmentCorrector.align_end(corrector, processed_source, node,
/// align_to)`: `whitespace` is `begin..end_begin`, from the start of the
/// `end` keyword's line to the keyword, and `indentation` the
/// `indentation_string` of the alignment column. A blank `whitespace` is
/// replaced by it, otherwise `"\n" + indentation` is inserted after it.
pub fn align_end_into(
    corrector: &mut Corrector,
    src: &[u8],
    begin: usize,
    end_begin: usize,
    indentation: &[u8],
) -> Result<(), CorrectorError> {
    // `whitespace.source.strip.empty?` (`strip` also drops NULs).
    let blank = src[begin..end_begin]
        .iter()
        .all(|&b| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | 0));
    if blank {
        corrector.replace(begin, end_begin, indentation)
    } else {
        let mut text = vec![b'\n'];
        text.extend_from_slice(indentation);
        corrector.insert_after(begin, end_begin, text)
    }
}

/// A new corrector over `src` with `f`'s corrections, for
/// `Offense::corrector`; `None` when a call fails (upstream would raise),
/// which leaves the offense to its `edits`.
pub fn corrector(
    src: &[u8],
    f: impl FnOnce(&mut Corrector) -> Result<(), CorrectorError>,
) -> Option<Corrector> {
    let mut c = Corrector::new(src.len());
    f(&mut c).ok()?;
    Some(c)
}

/// The corrector calls `AlignmentCorrector.correct` makes, in order.
#[allow(clippy::too_many_arguments)]
fn ops(
    src: &[u8],
    strings: &StringRanges,
    begin: usize,
    end: usize,
    column_delta: i64,
    tab_indentation: bool,
    ind: Indentation,
    taboo: Vec<(usize, usize)>,
) -> Vec<Op> {
    let mut edits = vec![];
    if strings.block_comment_within(begin, end) {
        return edits;
    }
    let in_taboo = |b: usize, e: usize| taboo.iter().any(|&(tb, te)| b >= tb && e <= te);
    if ind.using_tabs {
        if !tab_indentation {
            return edits;
        }
        for pos in line_begins(src, begin, end) {
            correct_tab_line(src, pos, column_delta, ind.width, &in_taboo, &mut edits);
        }
        return edits;
    }
    for pos in line_begins(src, begin, end) {
        let (b, e) = if column_delta > 0 {
            (pos, pos)
        } else if src.get(pos) == Some(&b' ') {
            (pos, pos + column_delta.unsigned_abs() as usize)
        } else {
            match pos.checked_sub(column_delta.unsigned_abs() as usize) {
                Some(b) => (b, pos),
                None => continue,
            }
        };
        if in_taboo(b, e) {
            continue;
        }
        if column_delta > 0 {
            let at_newline = match src.get(pos) {
                Some(b'\n') => true,
                Some(b'\r') => src.get(pos + 1) == Some(&b'\n'),
                _ => false,
            };
            if !at_newline {
                edits.push(Op::InsertBefore(pos, vec![b' '; column_delta as usize]));
            }
        } else if e <= src.len() && e > b && src[b..e].iter().all(|&c| c == b' ' || c == b'\t') {
            edits.push(Op::Remove(b, e));
        }
    }
    edits
}

/// `each_line(expr)`: where each line of `begin..end` starts (the first at
/// `begin`).
fn line_begins(src: &[u8], begin: usize, end: usize) -> Vec<usize> {
    let mut v = vec![begin];
    for (i, &b) in src[begin..end].iter().enumerate() {
        if b == b'\n' && begin + i + 1 < end {
            v.push(begin + i + 1);
        }
    }
    v
}

fn correct_tab_line(
    src: &[u8],
    pos: usize,
    column_delta: i64,
    width: i64,
    in_taboo: &dyn Fn(usize, usize) -> bool,
    edits: &mut Vec<Op>,
) {
    let start = src[..pos]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |p| p + 1);
    let end = super::line_end_of(src, start);
    let leading = src[start..end]
        .iter()
        .take_while(|&&b| b == b' ' || b == b'\t')
        .count();
    if leading == end - start {
        return;
    }
    if in_taboo(start, start + leading) {
        return;
    }
    let lead = &src[start..start + leading];
    let target = if width > 0 {
        let visual: i64 = lead
            .iter()
            .map(|&b| if b == b'\t' { width } else { 1 })
            .sum();
        vec![b'\t'; ((visual + column_delta).max(0) / width) as usize]
    } else {
        lead.to_vec()
    };
    if target != lead {
        edits.push(Op::Replace(start, start + leading, target));
    }
}

/// The start offset of a node, for callers holding a Prism node.
pub fn node_range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPACES: Indentation = Indentation {
        using_tabs: false,
        width: 2,
    };

    fn shift(src: &[u8], begin: usize, end: usize, delta: i64) -> (Vec<Edit>, Corrector) {
        let parse = ruby_prism::parse(src);
        let strings = StringRanges::new(src, &parse);
        let edits = correct(src, &strings, begin, end, delta, false, SPACES);
        let c = corrector(src, |c| {
            correct_into(c, src, &strings, begin, end, delta, false, SPACES)
        })
        .unwrap();
        (edits, c)
    }

    #[test]
    fn insertions_from_two_cops_combine() {
        let src = b"if a\nb\nend\n";
        let (edits, one) = shift(src, 5, 6, 2);
        assert_eq!(edits.len(), 1);
        assert_eq!(one.rewrite(src), b"if a\n  b\nend\n");
        // `calculate_range` gives a positive shift the empty range at the
        // line start, and `insert_before` combines on that range.
        let n = &one.nodes()[0];
        assert_eq!((n.begin, n.end, &n.insert_before[..]), (5, 5, &b"  "[..]));
        let (_, two) = shift(src, 5, 6, 2);
        let mut team = one.clone();
        team.merge(&two).unwrap();
        // Upstream's `insert_before`s combine (flattened empty-range
        // replacements would dedupe to two spaces).
        assert_eq!(team.rewrite(src), b"if a\n    b\nend\n");
    }

    #[test]
    fn removals_and_heredocs() {
        let src = b"x(\n    a,\n    <<~T\n    body\n    T\n)\n";
        let b = src.iter().position(|&c| c == b'a').unwrap();
        let e = src.len() - 3;
        let (edits, c) = shift(src, b, e, -2);
        assert_eq!(edits.len(), 2);
        assert_eq!(c.rewrite(src), b"x(\n  a,\n  <<~T\n    body\n    T\n)\n");
    }

    #[test]
    fn align_end_inserts_after_the_whitespace() {
        let src = b"if a\n  b end\n";
        let ls = 5;
        let kw = 9;
        let c = corrector(src, |c| align_end_into(c, src, ls, kw, b"")).unwrap();
        assert_eq!(c.rewrite(src), b"if a\n  b \nend\n");
        assert_eq!(c.nodes()[0].begin, ls);
        assert_eq!(c.nodes()[0].insert_after, b"\n");
        let src = b"if a\n  end\n";
        let c = corrector(src, |c| align_end_into(c, src, 5, 7, b"")).unwrap();
        assert_eq!(c.rewrite(src), b"if a\nend\n");
    }
}
