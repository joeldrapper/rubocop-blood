//! Upstream's `RuboCop::Cop::AlignmentCorrector.correct`: shifts every line
//! of a node by a column delta, leaving the insides of strings and heredocs
//! alone, as byte-range edits into the raw source.
//!
//! Positions: upstream works on Parser's buffer (CRLF as LF, characters);
//! the edits here only ever insert or remove spaces and tabs at line
//! starts, so byte arithmetic on the raw source gives the same edits.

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
                edits.push(Edit {
                    begin: pos,
                    end: pos,
                    replacement: vec![b' '; column_delta as usize],
                    replacement_json: None,
                });
            }
        } else if e <= src.len() && e > b && src[b..e].iter().all(|&c| c == b' ' || c == b'\t') {
            edits.push(Edit {
                begin: b,
                end: e,
                replacement: vec![],
                replacement_json: None,
            });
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
    edits: &mut Vec<Edit>,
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
        edits.push(Edit {
            begin: start,
            end: start + leading,
            replacement: target,
            replacement_json: None,
        });
    }
}

/// The start offset of a node, for callers holding a Prism node.
pub fn node_range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}
