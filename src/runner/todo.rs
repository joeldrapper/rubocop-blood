//! `--disable-uncorrectable` for the offenses Rust corrects itself
//! (`Lint/RedundantCopDisableDirective`): `AutocorrectLogic#disable_offense`,
//! the `# rubocop:todo` comment `Base#attempt_correction` puts in place of
//! a correction the cop cannot make.
//!
//! Positions are byte offsets into the source Prism parsed, as the cop's
//! offenses are. Parser's buffer drops the `\r` of `\r\n`, so a line's text
//! (`source_line`) ends before it here too, and "the line with its newline"
//! ends after the whole line break.

use ruby_prism::{Node, Visit};

/// What `disable_offense(range)` does, as corrector calls.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Todo {
    /// `insert_after(range_of_first_line(range), eol_comment)`: insert
    /// `text` at `at`.
    Eol { at: usize, text: String },
    /// `wrap(range_with_newline, before, after)` over `begin..end`.
    Wrap {
        begin: usize,
        end: usize,
        before: String,
        after: String,
    },
}

/// An exception `disable_offense` raises (the caller reports it as a cop
/// error, as `Commissioner` does).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Raised;

/// The source's lines: `(start, end of text)`, the text without its line
/// break.
struct Lines {
    lines: Vec<(usize, usize)>,
    len: usize,
}

impl Lines {
    fn new(src: &[u8]) -> Lines {
        let mut lines = vec![];
        let mut start = 0;
        for (i, &c) in src.iter().enumerate() {
            if c == b'\n' {
                let end = if i > start && src[i - 1] == b'\r' {
                    i - 1
                } else {
                    i
                };
                lines.push((start, end));
                start = i + 1;
            }
        }
        lines.push((start, src.len()));
        Lines {
            lines,
            len: src.len(),
        }
    }

    /// 0-based line of `pos` (`Buffer#line_for_position`).
    fn line(&self, pos: usize) -> usize {
        self.lines
            .partition_point(|&(s, _)| s <= pos)
            .saturating_sub(1)
    }

    fn text<'a>(&self, src: &'a [u8], line: usize) -> &'a [u8] {
        let (s, e) = self.lines[line];
        &src[s..e]
    }

    /// Where the line after `line` starts (past its line break), or the
    /// end of the source.
    fn next_start(&self, line: usize) -> usize {
        self.lines.get(line + 1).map_or(self.len, |l| l.0)
    }
}

/// `Range#overlaps?` of two non-empty ranges.
fn overlaps(a: (usize, usize), b: (usize, usize)) -> bool {
    if a.0 == a.1 && b.0 == b.1 {
        return a.0 == b.0;
    }
    a.0 < b.1 && b.0 < a.1
}

/// `AutocorrectLogic#disable_offense` for an offense of `cop` at
/// `begin..end` of `src` (parsed as `parse`). `max_line_length` is
/// `AutocorrectLogic#max_line_length` (`None` when `Layout/LineLength` is
/// not enabled).
pub fn disable_offense(
    src: &[u8],
    parse: &ruby_prism::ParseResult<'_>,
    begin: usize,
    end: usize,
    cop: &str,
    max_line_length: Option<f64>,
) -> Result<Todo, Raised> {
    let lines = Lines::new(src);
    let eol_comment = format!(" # rubocop:todo {cop}");
    // `line_with_eol_comment_too_long?`: the offense's first line.
    let first = lines.line(begin);
    let too_long = max_line_length.is_some_and(|max| {
        let text = String::from_utf8_lossy(lines.text(src, first));
        (text.chars().count() + eol_comment.chars().count()) as f64 > max
    });
    // `multiline_ranges(offense_range)&.find { ... }`, which upstream only
    // asks for a non-empty offense; `processed_source.ast` is `nil` (and
    // `each_node` raises) for a file without code.
    let unbreakable = if begin == end {
        None
    } else {
        let program = parse.node();
        let empty = program
            .as_program_node()
            .is_some_and(|p| p.statements().body().iter().next().is_none());
        if empty {
            return Err(Raised);
        }
        let mut finder = Finder {
            src,
            lines: &lines,
            offense: (begin, end),
            offense_line: first,
            too_long,
            found: None,
        };
        finder.visit(&program);
        finder.found
    };
    let by_lines = |(b, e): (usize, usize)| {
        let first = lines.line(b);
        let last = lines.line(e);
        (first, last, lines.lines[first].0, lines.lines[last].1)
    };
    let surround = |(first, last, b, _e): (usize, usize, usize, usize)| {
        // `range_by_lines.resize(size + 1)`: through the last line's break,
        // which must exist (`TreeRewriter` checks the range).
        let end = lines.next_start(last);
        if lines.lines[last].1 == lines.len {
            return Err(Raised);
        }
        let text = lines.text(src, first);
        let ws: Vec<u8> = text
            .iter()
            .copied()
            .take_while(|c| matches!(c, b' ' | b'\t' | b'\x0b' | b'\x0c' | b'\r'))
            .collect();
        let ws = String::from_utf8_lossy(&ws);
        Ok(Todo::Wrap {
            begin: b,
            end,
            before: format!("{ws}# rubocop:todo {cop}\n"),
            after: format!("{ws}# rubocop:enable {cop}\n"),
        })
    };
    if let Some(range) = unbreakable {
        return surround(by_lines(range));
    }
    if too_long {
        return surround(by_lines((begin, end)));
    }
    Ok(Todo::Eol {
        at: lines.lines[first].1,
        text: eol_comment,
    })
}

/// Walks the tree as `processed_source.ast.each_node` does, for the first
/// range of `multiline_ranges` that the offense overlaps and that a comment
/// at the end of the offense's line would end up inside
/// (`eol_comment_would_be_inside_literal?`).
struct Finder<'s> {
    src: &'s [u8],
    lines: &'s Lines,
    offense: (usize, usize),
    offense_line: usize,
    too_long: bool,
    found: Option<(usize, usize)>,
}

impl Finder<'_> {
    fn consider(&mut self, range: (usize, usize)) {
        if self.found.is_some() || !overlaps(self.offense, range) {
            return;
        }
        let inside = self.too_long || {
            let first = self.lines.line(range.0);
            let last = self.lines.line(range.1);
            self.offense_line >= first && self.offense_line < last
        };
        if inside {
            self.found = Some(range);
        }
    }

    /// `range_by_lines(range)`.
    fn by_lines(&self, (b, e): (usize, usize)) -> (usize, usize) {
        let first = self.lines.line(b);
        let last = self.lines.line(e);
        (self.lines.lines[first].0, self.lines.lines[last].1)
    }

    /// A string node of Parser's (`any_str_type?`): its range in
    /// `multiline_ranges`, if any.
    fn string(&mut self, loc: ruby_prism::Location<'_>, opening: Option<&[u8]>, dstr: bool) {
        let (b, e) = (loc.start() as usize, loc.end() as usize);
        if opening.is_some_and(|o| o.starts_with(b"<<")) {
            // `heredoc_range`: the opener through the terminator line.
            return;
        }
        if continuation(&self.src[b..e]) {
            let r = self.by_lines((b, e));
            self.consider(r);
        } else if dstr && self.lines.line(b) != self.lines.line(e) {
            self.consider((b, e));
        }
    }

    fn heredoc(
        &mut self,
        loc: ruby_prism::Location<'_>,
        closing: Option<ruby_prism::Location<'_>>,
    ) {
        let b = loc.start() as usize;
        let e = match closing {
            Some(c) => {
                let line = self.lines.line(c.start() as usize);
                self.lines.lines[line].1
            }
            None => loc.end() as usize,
        };
        self.consider((b, e));
    }
}

/// `node.source.match?(/\\\s*$/)`.
fn continuation(source: &[u8]) -> bool {
    source.iter().enumerate().any(|(i, &c)| {
        c == b'\\' && {
            let rest = &source[i + 1..];
            let ws = rest
                .iter()
                .take_while(|c| matches!(c, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r'))
                .count();
            // `$` matches at the end, or before any `\n` the run crosses.
            ws == rest.len() || rest[..ws].contains(&b'\n')
        }
    })
}

fn is_heredoc(opening: Option<&[u8]>) -> bool {
    opening.is_some_and(|o| o.starts_with(b"<<"))
}

impl<'pr> Visit<'pr> for Finder<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.enter(&node);
    }
}

impl Finder<'_> {
    fn enter(&mut self, node: &Node<'_>) {
        if self.found.is_some() {
            return;
        }
        let loc = node.location();
        match node {
            Node::StringNode { .. } => {
                let n = node.as_string_node().unwrap();
                let opening = n.opening_loc().map(|l| l.as_slice());
                if is_heredoc(opening) {
                    self.heredoc(loc, n.closing_loc());
                } else {
                    // A string on several lines is a `dstr` in Parser, but
                    // no comment can be inside one.
                    self.string(loc, opening, false);
                }
            }
            Node::InterpolatedStringNode { .. } => {
                let n = node.as_interpolated_string_node().unwrap();
                let opening = n.opening_loc().map(|l| l.as_slice());
                if is_heredoc(opening) {
                    self.heredoc(loc, n.closing_loc());
                } else {
                    self.string(loc, opening, true);
                }
            }
            Node::XStringNode { .. } => {
                let n = node.as_x_string_node().unwrap();
                let opening = n.opening_loc().as_slice();
                if is_heredoc(Some(opening)) {
                    self.heredoc(loc, Some(n.closing_loc()));
                } else {
                    self.string(loc, Some(opening), false);
                }
            }
            Node::InterpolatedXStringNode { .. } => {
                let n = node.as_interpolated_x_string_node().unwrap();
                let opening = n.opening_loc().as_slice();
                if is_heredoc(Some(opening)) {
                    self.heredoc(loc, Some(n.closing_loc()));
                } else {
                    self.string(loc, Some(opening), false);
                }
            }
            Node::ArrayNode { .. } => {
                let n = node.as_array_node().unwrap();
                if n.opening_loc()
                    .is_some_and(|o| o.as_slice().starts_with(b"%"))
                {
                    self.consider((loc.start() as usize, loc.end() as usize));
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn todo(src: &str, needle: &str, max: Option<f64>) -> Result<Todo, Raised> {
        let parse = ruby_prism::parse(src.as_bytes());
        let begin = src.find(needle).unwrap();
        disable_offense(
            src.as_bytes(),
            &parse,
            begin,
            begin + needle.len(),
            "Lint/RedundantCopDisableDirective",
            max,
        )
    }

    #[test]
    fn eol_comment() {
        let src = "x = 1\n# rubocop:disable Foo/Bar\ny = 2\n";
        assert_eq!(
            todo(src, "# rubocop:disable Foo/Bar", Some(120.0)),
            Ok(Todo::Eol {
                at: 31,
                text: " # rubocop:todo Lint/RedundantCopDisableDirective".into()
            })
        );
    }

    #[test]
    fn too_long_line_is_wrapped() {
        let src = "x = 1\n  # rubocop:disable Foo/Bar\ny = 2\n";
        assert_eq!(
            todo(src, "# rubocop:disable Foo/Bar", Some(40.0)),
            Ok(Todo::Wrap {
                begin: 6,
                end: 34,
                before: "  # rubocop:todo Lint/RedundantCopDisableDirective\n".into(),
                after: "  # rubocop:enable Lint/RedundantCopDisableDirective\n".into(),
            })
        );
    }

    #[test]
    fn heredoc_opener_line_is_wrapped() {
        let src = "foo(<<~A) # rubocop:disable Foo/Bar\n  a\nA\nz\n";
        assert_eq!(
            todo(src, "# rubocop:disable Foo/Bar", None),
            Ok(Todo::Wrap {
                begin: 0,
                end: 42,
                before: "# rubocop:todo Lint/RedundantCopDisableDirective\n".into(),
                after: "# rubocop:enable Lint/RedundantCopDisableDirective\n".into(),
            })
        );
    }

    #[test]
    fn comment_only_file_raises() {
        let src = "# rubocop:disable Foo/Bar\n";
        assert_eq!(todo(src, "# rubocop:disable Foo/Bar", None), Err(Raised));
    }

    #[test]
    fn continuation_regex() {
        assert!(continuation(b"\"a\" \\\n \"b\""));
        assert!(continuation(b"'a\\  \nb'"));
        assert!(continuation(b"'a\\'"[..3].as_ref()));
        assert!(!continuation(b"\"a\\\"b\""));
        assert!(!continuation(b"\"a\\nb\""));
    }
}
