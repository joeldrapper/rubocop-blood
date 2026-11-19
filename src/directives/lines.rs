//! Line facts `CommentConfig` and `RedundantCopDisableDirective` need about
//! a source: Parser's line list, which lines hold a non-comment token, and
//! the statement extent `disable-next` directives scope to.

use super::comments::Comment;
use super::directive::is_space;
use ruby_prism::{BeginNode, BlockArgumentNode, Location, Node, ParseResult, RescueNode, Visit};

/// Lines are 1-based here, as upstream counts them.
pub(crate) struct SourceLines {
    /// Byte offset where each line starts (0-based index).
    line_starts: Vec<usize>,
    len: usize,
    /// `buffer.source_lines.size`: one more than the number of newlines,
    /// zero for an empty source.
    buffer_line_count: usize,
    /// `processed_source.lines.size`: the buffer's lines up to a `__END__`.
    lines_count: usize,
    /// `token_line[l]`: line `l` holds a non-comment token.
    token_line: Vec<bool>,
    /// `blank_line[i]`: buffer line `i` (0-based) is whitespace only.
    blank_line: Vec<bool>,
}

impl SourceLines {
    pub(crate) fn new(src: &[u8], comments: &[Comment], data_start: Option<usize>) -> SourceLines {
        let mut line_starts = vec![0];
        for (i, b) in src.iter().enumerate() {
            if *b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        let buffer_line_count = if src.is_empty() { 0 } else { line_starts.len() };
        let line_of = |byte: usize| match line_starts.binary_search(&byte) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        let lines_count = match data_start {
            Some(pos) => line_of(pos),
            None => buffer_line_count,
        };

        // A line has a token when it has a byte that is neither whitespace nor
        // part of a comment, before any data section. Parser's lexer emits a
        // token for every line of a multi-line string, so string contents count.
        let code_end = data_start.unwrap_or(src.len());
        let mut token_line = vec![false; line_starts.len() + 2];
        let mut pos = if src.starts_with(b"\xEF\xBB\xBF") {
            3
        } else {
            0
        };
        let mut ci = 0;
        while pos < code_end {
            if ci < comments.len() && pos >= comments[ci].begin {
                pos = pos.max(comments[ci].end);
                ci += 1;
                continue;
            }
            let next_comment = comments.get(ci).map_or(code_end, |c| c.begin.min(code_end));
            while pos < next_comment {
                if !is_space(src[pos]) {
                    let line = line_of(pos);
                    token_line[line + 1] = true;
                    // Skip to the end of this line (or the next comment).
                    let line_end = line_starts.get(line + 1).copied().unwrap_or(src.len());
                    pos = line_end.min(next_comment);
                } else {
                    pos += 1;
                }
            }
        }
        let blank_line = (0..buffer_line_count)
            .map(|i| {
                let end = line_starts.get(i + 1).map_or(src.len(), |n| n - 1);
                src[line_starts[i]..end]
                    .iter()
                    .all(|c| is_space(*c) || *c == 0)
            })
            .collect();
        SourceLines {
            line_starts,
            len: src.len(),
            buffer_line_count,
            lines_count,
            token_line,
            blank_line,
        }
    }

    /// `processed_source.lines.size`
    pub(crate) fn lines_count(&self) -> i64 {
        self.lines_count as i64
    }

    /// 1-based line of a byte offset (`Parser::Source::Buffer#line_for_position`).
    pub(crate) fn line_of(&self, byte: usize) -> i64 {
        (match self.line_starts.binary_search(&byte) {
            Ok(i) => i,
            Err(i) => i - 1,
        }) as i64
            + 1
    }

    pub(crate) fn line_start(&self, line: i64) -> usize {
        self.line_starts[(line - 1) as usize]
    }

    /// `comment_only_line?`: no non-comment token on the line.
    pub(crate) fn comment_only_line(&self, line: i64) -> bool {
        if line < 1 {
            return true;
        }
        !self.token_line.get(line as usize).copied().unwrap_or(false)
    }

    /// The text of `buffer.source_line(line)` as a byte range (without the
    /// newline). Like `Array#fetch`, line 0 is the last line.
    pub(crate) fn source_line(&self, line: i64) -> Option<(usize, usize)> {
        let count = self.buffer_line_count as i64;
        let idx = if line - 1 < 0 {
            count + line - 1
        } else {
            line - 1
        };
        if idx < 0 || idx >= count {
            return None;
        }
        let idx = idx as usize;
        let begin = self.line_starts[idx];
        let end = match self.line_starts.get(idx + 1) {
            Some(next) => next - 1,
            None => self.len,
        };
        Some((begin, end))
    }

    /// `source_line(line).blank?` (a CRLF line's `\r` counts as blank).
    /// Like `source_line`, line 0 is the last line.
    pub(crate) fn blank(&self, line: i64) -> bool {
        let count = self.buffer_line_count as i64;
        let idx = if line - 1 < 0 {
            count + line - 1
        } else {
            line - 1
        };
        idx >= 0 && idx < count && self.blank_line[idx as usize]
    }
}

/// The node line extents `CommentConfig#statement_bounds_at` looks at,
/// reconstructed from Prism's tree in the shape of the Parser AST that
/// upstream walks (see `NodeLines`).
pub(crate) struct StatementIndex {
    nodes: Vec<NodeLines>,
    /// line -> index of the node starting there with the greatest last line
    /// (the first in pre-order on ties, as `max_by` picks).
    best: Vec<Option<usize>>,
}

/// One Parser-AST node: first and last line of its expression, and the
/// greatest line its subtree reaches (a heredoc reaches its terminator).
#[derive(Debug, Clone, Copy)]
struct NodeLines {
    first: i64,
    last: i64,
    sub_end: i64,
}

impl StatementIndex {
    pub(crate) fn new(parse: &ParseResult<'_>) -> StatementIndex {
        let mut b = Builder {
            nodes: Vec::new(),
            best: Vec::new(),
            frames: Vec::new(),
        };
        b.visit(&parse.node());
        StatementIndex {
            nodes: b.nodes,
            best: b.best,
        }
    }

    /// `statement_bounds_at(line)`.
    pub(crate) fn bounds_at(&self, line: i64) -> (i64, i64) {
        match self.best.get(line as usize).copied().flatten() {
            Some(i) => (line, self.nodes[i].sub_end),
            None => (line, line),
        }
    }
}

struct Frame {
    node: Option<usize>,
    max_end: i64,
}

struct Builder {
    nodes: Vec<NodeLines>,
    best: Vec<Option<usize>>,
    frames: Vec<Frame>,
}

fn start_line(loc: &Location<'_>) -> i64 {
    loc.start_line() as i64
}

fn end_line(loc: &Location<'_>) -> i64 {
    loc.end_line() as i64
}

impl Builder {
    fn push_transparent(&mut self) {
        self.frames.push(Frame {
            node: None,
            max_end: i64::MIN,
        });
    }

    fn push_node(&mut self, first: i64, last: i64, reach: i64) {
        let idx = self.nodes.len();
        self.nodes.push(NodeLines {
            first,
            last,
            sub_end: last,
        });
        if first >= 0 {
            let f = first as usize;
            if self.best.len() <= f {
                self.best.resize(f + 1, None);
            }
            match self.best[f] {
                Some(b) if self.nodes[b].last >= last => {}
                _ => self.best[f] = Some(idx),
            }
        }
        self.frames.push(Frame {
            node: Some(idx),
            max_end: last.max(reach),
        });
    }

    fn pop(&mut self) {
        let Some(frame) = self.frames.pop() else {
            return;
        };
        if let Some(idx) = frame.node {
            self.nodes[idx].sub_end = frame.max_end;
        }
        if let Some(parent) = self.frames.last_mut() {
            parent.max_end = parent.max_end.max(frame.max_end);
        }
    }

    fn enter(&mut self, node: &Node<'_>) {
        let loc = node.location();
        match node {
            // No Parser node, or Parser's `begin` (sequences, parentheses,
            // interpolation), which `statement_start_line?` skips; or a Prism
            // node standing for Parser children (`else`/`ensure` bodies, the
            // `do ... end` of a block, whose Parser node is the call's).
            Node::ProgramNode { .. }
            | Node::StatementsNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::ParenthesesNode { .. }
            | Node::EmbeddedStatementsNode { .. }
            | Node::BlockNode { .. }
            | Node::ElseNode { .. }
            | Node::EnsureNode { .. }
            | Node::ParametersNode { .. }
            | Node::NumberedParametersNode { .. }
            | Node::ItParametersNode { .. }
            // Handled by the overrides below.
            | Node::RescueNode { .. }
            | Node::BlockArgumentNode { .. } => self.push_transparent(),
            Node::BeginNode { .. } => {
                let begin = node.as_begin_node().expect("begin node");
                if begin.begin_keyword_loc().is_some() {
                    self.push_node(start_line(&loc), end_line(&loc), i64::MIN);
                } else {
                    // A body with `rescue`/`ensure` but no `begin`: Parser has
                    // the `rescue`/`ensure` nodes added in `visit_begin_node`.
                    self.push_transparent();
                }
            }
            Node::IfNode { .. } => {
                let n = node.as_if_node().expect("if node");
                let elsif = n
                    .if_keyword_loc()
                    .is_some_and(|k| k.as_slice() == b"elsif");
                let last = if elsif { elsif_last_line(&n) } else { end_line(&loc) };
                self.push_node(start_line(&loc), last, i64::MIN);
            }
            _ => {
                let reach = heredoc_end_line(node).unwrap_or(i64::MIN);
                self.push_node(start_line(&loc), end_line(&loc), reach);
            }
        }
    }
}

/// Parser's `last_line` of an `elsif` node, which ends with its last branch
/// (Prism's runs to the outer `end`).
fn elsif_last_line(n: &ruby_prism::IfNode<'_>) -> i64 {
    if let Some(sub) = n.subsequent() {
        if let Some(e) = sub.as_else_node() {
            return match e.statements() {
                Some(s) => end_line(&s.location()),
                None => start_line(&e.else_keyword_loc()),
            };
        }
        if let Some(i) = sub.as_if_node() {
            return elsif_last_line(&i);
        }
    }
    if let Some(s) = n.statements() {
        return end_line(&s.location());
    }
    if let Some(t) = n.then_keyword_loc() {
        return end_line(&t);
    }
    end_line(&n.predicate().location())
}

/// The heredoc terminator's line, when the node is a heredoc.
fn heredoc_end_line(node: &Node<'_>) -> Option<i64> {
    let (opening, closing) = match node {
        Node::StringNode { .. } => {
            let n = node.as_string_node()?;
            (n.opening_loc(), n.closing_loc())
        }
        Node::InterpolatedStringNode { .. } => {
            let n = node.as_interpolated_string_node()?;
            (n.opening_loc(), n.closing_loc())
        }
        Node::XStringNode { .. } => {
            let n = node.as_x_string_node()?;
            (Some(n.opening_loc()), Some(n.closing_loc()))
        }
        Node::InterpolatedXStringNode { .. } => {
            let n = node.as_interpolated_x_string_node()?;
            (Some(n.opening_loc()), Some(n.closing_loc()))
        }
        _ => return None,
    };
    if opening?.as_slice().starts_with(b"<<") {
        closing.map(|c| start_line(&c))
    } else {
        None
    }
}

/// Parser's `resbody` extent: the `rescue` keyword through the body, or
/// the last thing present before it.
fn resbody_lines(r: &RescueNode<'_>) -> (i64, i64) {
    let first = start_line(&r.keyword_loc());
    let last = if let Some(s) = r.statements() {
        end_line(&s.location())
    } else if let Some(t) = r.then_keyword_loc() {
        end_line(&t)
    } else if let Some(v) = r.reference() {
        end_line(&v.location())
    } else if let Some(e) = r.exceptions().iter().last() {
        end_line(&e.location())
    } else {
        end_line(&r.keyword_loc())
    };
    (first, last)
}

fn last_resbody_end(r: &RescueNode<'_>) -> i64 {
    match r.subsequent() {
        Some(next) => last_resbody_end(&next),
        None => resbody_lines(r).1,
    }
}

/// The start of a statements body, when it has statements.
fn body_start(s: &Option<ruby_prism::StatementsNode<'_>>) -> Option<i64> {
    s.as_ref()
        .filter(|s| s.body().iter().next().is_some())
        .map(|s| start_line(&s.location()))
}

fn body_end(s: &Option<ruby_prism::StatementsNode<'_>>) -> Option<i64> {
    s.as_ref()
        .filter(|s| s.body().iter().next().is_some())
        .map(|s| end_line(&s.location()))
}

impl<'pr> Visit<'pr> for Builder {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(&node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.pop();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.enter(&node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.pop();
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        let statements = node.statements();
        let rescue = node.rescue_clause();
        let rescue_lines = rescue.as_ref().map(|r| {
            let first = body_start(&statements).unwrap_or_else(|| start_line(&r.keyword_loc()));
            let last = match node.else_clause() {
                Some(e) => {
                    body_end(&e.statements()).unwrap_or_else(|| start_line(&e.else_keyword_loc()))
                }
                None => last_resbody_end(r),
            };
            (first, last)
        });
        let ensure = node.ensure_clause();
        if let Some(e) = &ensure {
            let first = rescue_lines
                .map(|(f, _)| f)
                .or_else(|| body_start(&statements))
                .unwrap_or_else(|| start_line(&e.ensure_keyword_loc()));
            let last =
                body_end(&e.statements()).unwrap_or_else(|| start_line(&e.ensure_keyword_loc()));
            self.push_node(first, last, i64::MIN);
        }
        if let Some((first, last)) = rescue_lines {
            self.push_node(first, last, i64::MIN);
        }
        if let Some(s) = &statements {
            self.visit_statements_node(s);
        }
        if let Some(r) = &rescue {
            self.visit_rescue_node(r);
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if rescue_lines.is_some() {
            self.pop();
        }
        if let Some(e) = &ensure {
            self.visit_ensure_node(e);
            self.pop();
        }
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        let (first, last) = resbody_lines(node);
        self.push_node(first, last, i64::MIN);
        for e in node.exceptions().iter() {
            self.visit(&e);
        }
        if let Some(r) = node.reference() {
            self.visit(&r);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        self.pop();
        if let Some(next) = node.subsequent() {
            self.visit_rescue_node(&next);
        }
    }

    fn visit_block_argument_node(&mut self, node: &BlockArgumentNode<'pr>) {
        let loc = node.location();
        self.push_node(start_line(&loc), end_line(&loc), i64::MIN);
        ruby_prism::visit_block_argument_node(self, node);
        self.pop();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bounds(src: &str) -> Vec<String> {
        let parse = ruby_prism::parse(src.as_bytes());
        let idx = StatementIndex::new(&parse);
        let comments = super::super::comments::comments(&parse);
        let lines = SourceLines::new(
            src.as_bytes(),
            &comments,
            parse.data_loc().map(|l| l.start() as usize),
        );
        (1..=lines.lines_count())
            .filter(|l| !lines.comment_only_line(*l))
            .map(|l| {
                let (b, e) = idx.bounds_at(l);
                format!("{b}-{e}")
            })
            .collect()
    }

    #[test]
    fn statement_bounds_follow_parser_ranges() {
        // Expected values from upstream's `statement_bounds_at` (Parser).
        let src = "def foo\n  bar\nrescue A => e\n  baz\nelse\n  q\nensure\n  z\nend\nif a\n  b\nelsif c\n  d\nelse\n  e\nend\nx = <<~EOS\n  hi #{1}\nEOS\ncase a\nwhen 1\n  2\nelse\n  3\nend\nbegin\n  1\nrescue\nend\n";
        let expected = "1-9 2-8 3-4 4-4 5-5 6-6 7-7 8-8 9-9 10-16 11-11 12-15 13-13 14-14 15-15 16-16 17-19 18-19 19-19 20-25 21-22 22-22 23-23 24-24 25-25 26-29 27-28 28-28 29-29";
        assert_eq!(bounds(src).join(" "), expected);
    }

    #[test]
    fn token_lines() {
        let src = b"x = 1 # c\n# only\n  \n=begin\ny\n=end\nz = \"a\n# no\nb\"\n__END__\nfoo\n";
        let parse = ruby_prism::parse(src);
        let comments = super::super::comments::comments(&parse);
        let lines = SourceLines::new(src, &comments, parse.data_loc().map(|l| l.start() as usize));
        let only: Vec<i64> = (1..=12).filter(|l| lines.comment_only_line(*l)).collect();
        assert_eq!(only, [2, 3, 4, 5, 6, 10, 11, 12]);
        assert_eq!(lines.lines_count(), 9);
    }
}
