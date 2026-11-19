//! `Layout/CommentIndentation`, on the file's lines and comment list.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! never looks at tokens or nodes except for `AlignmentCorrector`'s taboo
//! ranges: it walks `processed_source.comments` and compares each own-line
//! comment's column with the indentation of the next non-blank line of
//! `processed_source.lines` (the buffer's lines, CRLF as LF, up to a
//! `__END__` data marker).
//!
//! * Columns are characters; lines are matched with Ruby's ASCII `\s`, and
//!   `\b` after a keyword is Unicode-aware (`elseé` is no `else`).
//! * `String#blank?` is `lstrip.empty?`, so NUL counts as blank.
//! * The correction shifts the comment and every preceding comment at the
//!   same column separated from it only by blank lines, by the same delta.
//!   `AlignmentCorrector` skips a comment whose shift range lies inside a
//!   string literal or heredoc body (a comment in `#{}`), and corrects
//!   nothing under `Layout/IndentationStyle: tabs`; an empty correction
//!   makes the offense uncorrectable.
//!
//! The string ranges are a minimal private copy of `AlignmentCorrector`'s
//! `inside_string_ranges` (to be replaced by the shared helper once it
//! lands).

use crate::directives::{Comment, comments};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, ParseResult, Visit};
use std::borrow::Cow;

pub const COP_NAME: &str = "Layout/CommentIndentation";

/// The native-cop hook ([`super::NativeCop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&CommentIndentation),
    notes: "0 diffs incl. edits: spec corpus (g01-g16, 34 offenses, AllowForAlignment and outdent exercised) and all 10 corpus variants (1 offense)",
};

pub struct CommentIndentation;

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    /// `configured_indentation_width`.
    width: i64,
    /// `AllowForAlignment`.
    allow_for_alignment: bool,
    /// `Layout/AccessModifierIndentation: EnforcedStyle: outdent`.
    outdent: bool,
    /// `Layout/IndentationStyle: EnforcedStyle: tabs`: no corrections.
    tabs: bool,
}

/// An integer parameter read as Ruby's `x || fallback` would: `None` for
/// nil/false, `Err` for anything that is not an integer.
fn int_param(v: Option<&crate::config::value::Value>) -> Result<Option<i64>, String> {
    use crate::config::value::Value;
    match v {
        None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
        Some(Value::Int(i)) => Ok(Some(*i)),
        Some(other) => Err(format!("unsupported integer parameter {}", other.to_s())),
    }
}

impl super::NativeCop for CommentIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let own = int_param(cop_config.get("IndentationWidth"))?;
        let base = match own {
            Some(_) => None,
            None => int_param(
                config
                    .for_cop("Layout/IndentationWidth")
                    .and_then(|c| c.get("Width")),
            )?,
        };
        let width = own.or(base).unwrap_or(2);
        let allow_for_alignment = cop_config
            .get("AllowForAlignment")
            .is_some_and(|v| v.truthy());
        let outdent = config
            .for_cop("Layout/AccessModifierIndentation")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("outdent");
        let tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        Ok(Box::new(Settings {
            width,
            allow_for_alignment,
            outdent,
            tabs,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.parse, self)
    }
}

/// Ruby's `\s`.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// `String#blank?` (`empty? || lstrip.empty?`; `lstrip` also strips NUL).
fn blank(line: &str) -> bool {
    line.bytes().all(|b| is_space(b) || b == 0)
}

/// `/\A\s*#/`.
fn own_line(line: &str) -> bool {
    line.bytes().find(|&b| !is_space(b)) == Some(b'#')
}

/// The rest of `line` after its leading `\s*`.
fn after_space(line: &str) -> &str {
    let n = line.bytes().take_while(|&b| is_space(b)).count();
    &line[n..]
}

/// Whether `rest` starts with `word` followed by Ruby's `\b` (the end of the
/// string or a non-word character; Onigmo's word characters are Unicode).
fn starts_with_word(rest: &str, word: &str) -> bool {
    rest.strip_prefix(word)
        .is_some_and(|tail| !tail.chars().next().is_some_and(is_word_char))
}

fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// `less_indented?`.
fn less_indented(line: &str, outdent: bool) -> bool {
    let rest = after_space(line);
    if starts_with_word(rest, "end") || rest.starts_with([')', '}', ']']) {
        return true;
    }
    outdent && bare_access_modifier(rest)
}

/// `bare_access_modifier?`: `/\A\s*(private|protected|public)\s*(#.*)?\z/`
/// on the line after its leading space.
fn bare_access_modifier(rest: &str) -> bool {
    ["private", "protected", "public"].iter().any(|kw| {
        rest.strip_prefix(kw).is_some_and(|tail| {
            let tail = after_space(tail);
            tail.is_empty() || tail.starts_with('#')
        })
    })
}

/// `two_alternatives?`.
fn two_alternatives(line: &str) -> bool {
    let rest = after_space(line);
    ["else", "elsif", "when", "in", "rescue", "ensure"]
        .iter()
        .any(|kw| starts_with_word(rest, kw))
}

/// `correct_indentation(next_line)`.
fn correct_indentation(next_line: Option<&str>, s: &Settings) -> i64 {
    let Some(line) = next_line else {
        return 0;
    };
    // `next_line =~ /\S/`: the leading `\s` are single-byte characters.
    let ind = line.bytes().take_while(|&b| is_space(b)).count() as i64;
    ind + if less_indented(line, s.outdent) {
        s.width
    } else {
        0
    }
}

/// One comment with the facts the cop needs.
struct Info {
    c: Comment,
    /// 0-based line.
    line0: usize,
    /// Character column.
    column: i64,
    own_line: bool,
}

pub fn check(source: &SourceFile, parse: &ParseResult<'_>, s: &Settings) -> Vec<Offense> {
    let list = comments(parse);
    if list.is_empty() {
        return vec![];
    }
    let idx = source.line_index();
    // `processed_source.lines`: the buffer's lines up to a `__END__`.
    let nlines = match parse.data_loc() {
        Some(l) => idx.line_of(l.start() as usize),
        None => source.line_count(),
    };
    let line = |l0: usize| -> Option<Cow<'_, str>> {
        if l0 < nlines {
            Some(source.line_text(l0))
        } else {
            None
        }
    };
    let infos: Vec<Info> = list
        .iter()
        .map(|&c| {
            let (l1, col) = idx.line_col(c.begin);
            let line0 = l1 - 1;
            Info {
                c,
                line0,
                column: col as i64,
                own_line: line(line0).is_some_and(|t| own_line(&t)),
            }
        })
        .collect();

    let src = &source.raw[..];
    let mut taboo: Option<Vec<(usize, usize)>> = None;
    let mut offenses = vec![];
    for (ix, info) in infos.iter().enumerate() {
        if !info.own_line {
            continue;
        }
        // `line_after_comment`.
        let next_line = (info.line0 + 1..nlines)
            .map(|l| source.line_text(l))
            .find(|t| !blank(t));
        let mut correct = correct_indentation(next_line.as_deref(), s);
        let column = info.column;
        let delta = correct - column;
        if delta == 0 {
            continue;
        }
        if next_line.as_deref().is_some_and(two_alternatives) {
            correct += s.width;
            if column == correct {
                continue;
            }
        }
        if s.allow_for_alignment && aligned_with_preceding(&infos[..ix], column) {
            continue;
        }

        // `autocorrect`: the preceding comments of the chain, then this one.
        let mut edits = vec![];
        if !s.tabs {
            let taboo = taboo.get_or_insert_with(|| string_ranges(src, parse));
            let mut below = info;
            for above in infos[..ix].iter().rev() {
                if !should_correct(above, below, &line) {
                    break;
                }
                correct_one(src, above.c.begin, delta, taboo, &mut edits);
                below = above;
            }
            correct_one(src, info.c.begin, delta, taboo, &mut edits);
            // The corrector's edits come out in source order.
            edits.sort_by_key(|e| (e.begin, e.end));
        }
        offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Incorrect indentation detected (column {column} instead of {correct})."
            ),
            begin: info.c.begin,
            end: info.c.end,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
    }
    offenses
}

/// `correctly_aligned_with_preceding_comment?` (with `AllowForAlignment`).
fn aligned_with_preceding(preceding: &[Info], column: i64) -> bool {
    preceding
        .iter()
        .rev()
        .find(|o| !o.own_line)
        .is_some_and(|o| o.column == column)
}

/// `should_correct?(preceding_comment, reference_comment)`.
fn should_correct<'a>(
    above: &Info,
    below: &Info,
    line: &impl Fn(usize) -> Option<Cow<'a, str>>,
) -> bool {
    if above.column != below.column || !above.own_line {
        return false;
    }
    (above.line0 + 1..below.line0).all(|l| line(l).is_some_and(|t| blank(&t)))
}

/// `AlignmentCorrector.correct` for a one-line `#` comment starting at
/// `pos` (its first character is `#`, never a space or line break).
fn correct_one(
    src: &[u8],
    pos: usize,
    delta: i64,
    taboo: &[(usize, usize)],
    edits: &mut Vec<Edit>,
) {
    let n = delta.unsigned_abs() as usize;
    let (b, e) = if delta > 0 {
        (pos, pos)
    } else {
        match pos.checked_sub(n) {
            Some(b) => (b, pos),
            None => return,
        }
    };
    if taboo.iter().any(|&(tb, te)| b >= tb && e <= te) {
        return;
    }
    if delta > 0 {
        edits.push(Edit {
            begin: pos,
            end: pos,
            replacement: vec![b' '; n],
            replacement_json: None,
        });
    } else if src[b..e].iter().all(|&c| c == b' ' || c == b'\t') {
        // A run of `n` spaces/tabs is `n` characters, as upstream counts.
        edits.push(Edit {
            begin: b,
            end: e,
            replacement: vec![],
            replacement_json: None,
        });
    }
}

/// `source_string_ranges`: for every Parser `str`/`dstr`/`xstr` node with a
/// `begin` and an `end`, a heredoc's body through its terminator or a
/// delimited literal's contents.
fn string_ranges(src: &[u8], parse: &ParseResult<'_>) -> Vec<(usize, usize)> {
    let mut v = Strings {
        src,
        ranges: vec![],
    };
    v.visit(&parse.node());
    v.ranges
}

struct Strings<'s> {
    src: &'s [u8],
    ranges: Vec<(usize, usize)>,
}

impl Strings<'_> {
    fn add(
        &mut self,
        open: Option<Location<'_>>,
        first: Option<usize>,
        close: Option<Location<'_>>,
    ) {
        let (Some(open), Some(close)) = (open, close) else {
            return;
        };
        if open.as_slice().starts_with(b"<<") {
            // `heredoc_body.join(heredoc_end)`: from the start of the body's
            // first line through the terminator, without its line break.
            let mut end = close.end() as usize;
            while end > close.start() as usize && matches!(self.src[end - 1], b'\n' | b'\r') {
                end -= 1;
            }
            let first = first.unwrap_or(close.start() as usize);
            let begin = self.src[..first]
                .iter()
                .rposition(|&b| b == b'\n')
                .map_or(0, |p| p + 1);
            self.ranges.push((begin, end));
        } else {
            self.ranges
                .push((open.end() as usize, close.start() as usize));
        }
    }
}

impl<'pr> Visit<'pr> for Strings<'_> {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.add(
            node.opening_loc(),
            Some(node.content_loc().start() as usize),
            node.closing_loc(),
        );
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        let first = node
            .parts()
            .iter()
            .next()
            .map(|p| p.location().start() as usize);
        self.add(node.opening_loc(), first, node.closing_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.add(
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
        let first = node
            .parts()
            .iter()
            .next()
            .map(|p| p.location().start() as usize);
        self.add(Some(node.opening_loc()), first, Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn settings() -> Settings {
        Settings {
            width: 2,
            allow_for_alignment: false,
            outdent: false,
            tabs: false,
        }
    }

    fn run(src: &str, s: &Settings) -> Vec<(String, usize, Vec<(usize, usize, Vec<u8>)>)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        check(&file, &parse, s)
            .into_iter()
            .map(|o| {
                (
                    o.message,
                    o.begin,
                    o.edits
                        .into_iter()
                        .map(|e| (e.begin, e.end, e.replacement))
                        .collect(),
                )
            })
            .collect()
    }

    #[test]
    fn misindented_comment() {
        let offs = run("  # c\ndef m\nend\n", &settings());
        assert_eq!(offs.len(), 1);
        assert_eq!(
            offs[0].0,
            "Incorrect indentation detected (column 2 instead of 0)."
        );
        assert_eq!(offs[0].2, vec![(0, 2, vec![])]);
    }

    #[test]
    fn preceding_chain_and_keywords() {
        let offs = run("if a\n  b\n    # x\n\n    # y\nelse\nend\n", &settings());
        assert_eq!(offs.len(), 1);
        assert_eq!(
            offs[0].0,
            "Incorrect indentation detected (column 4 instead of 2)."
        );
        assert_eq!(offs[0].2, vec![(9, 13, vec![]), (18, 22, vec![])]);
        assert!(run("if a\n  b\n  # c\nelse\nend\n", &settings()).is_empty());
        assert!(run("if a\n  b\n  # c\nelseé\nend\n", &settings()).len() == 1);
    }

    #[test]
    fn heredoc_interpolation_comment_is_not_corrected() {
        let offs = run("x = <<~X\n  #{\n      # c\n    y\n  }\nX\n", &settings());
        assert_eq!(offs.len(), 1);
        assert!(offs[0].2.is_empty());
    }

    #[test]
    fn allow_for_alignment() {
        let s = Settings {
            allow_for_alignment: true,
            ..settings()
        };
        assert!(run("a = 1 # x\n      # y\n", &s).is_empty());
        assert_eq!(run("a = 1 # x\n      # y\n", &settings()).len(), 1);
    }
}
