//! `Style/CommentedKeyword`, on the file's comment list and lines.
//!
//! Upstream (rubocop 1.92.3) never looks at the AST: `on_new_investigation`
//! walks `processed_source.comments` and tests the *line* each comment
//! starts on (`comment.source_range.source_line`, the buffer's line) with
//! regexps:
//!
//! * `KEYWORD_REGEXES`: the line starts with `\s*` and one of `begin`,
//!   `class`, `def`, `end`, `module` followed by a `\s` (`end#x` and a
//!   keyword at the end of the line are no match). Ruby's `\s` is ASCII.
//! * `ALLOWED_COMMENT_REGEXES`, anywhere on the line (inside a string too):
//!   `#\s*:nodoc:`, `#\s*:yields:`, or `DirectiveComment::DIRECTIVE_COMMENT_REGEXP`,
//!   which for `match?` is `#\s*rubocop\s*:\s*` and a mode followed by `\b`;
//!   every `-next` mode starts with a plain mode followed by `-`, so the
//!   modes reduce to `disable|enable|todo|push|pop|next`. `\b` is
//!   Unicode-aware in Ruby (`crate::unicode::is_boundary_word`).
//! * RBS::Inline: a line matching `\A\s*class\s+(\w|::)+\s*<\s*(\w|::)+`
//!   (ASCII `\w`) allows a comment whose text starts with `#[`, one or more
//!   characters, `]`; otherwise a line matching `\A\s*(def\s|end)` (so also
//!   `ending`, which the keyword test then rejects) allows text starting
//!   with `#:`.
//! * Steep: a comment text containing `#\ssteep:ignore` followed by `\s` or
//!   the end of the text.
//!
//! The message names `REGEXP`'s `keyword` capture (`(\S+).*#`), which on a
//! line that passed the keyword test is always the keyword itself.
//!
//! The correction (unsafe: `SafeAutoCorrect: false`) removes the comment
//! with the spaces and tabs around it (`range_with_surrounding_space(newlines:
//! false)`) and, unless the keyword is `end`, inserts the comment's text and
//! a newline before the comment's line (at column 0, without indentation:
//! upstream quirk, `  def x # c` becomes `# c\n  def x`).

use crate::directives::{Comment, comments};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;

pub const COP_NAME: &str = "Style/CommentedKeyword";

/// The native-cop hook ([`super::NativeCop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CommentedKeyword),
    notes: "Verified: 0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture; text-based like upstream (keyword lines inside strings count); the moved comment is inserted at column 0 (upstream quirk)",
};

pub struct CommentedKeyword;

impl super::NativeCop for CommentedKeyword {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity`, `AutoCorrect` and `SafeAutoCorrect` are
        // applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &comments(file.parse))
    }
}

const KEYWORDS: [&str; 5] = ["begin", "class", "def", "end", "module"];
const DIRECTIVE_MODES: [&str; 6] = ["disable", "enable", "todo", "push", "pop", "next"];

/// Ruby's ASCII `\s`.
fn is_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\u{0b}' | '\u{0c}' | '\r')
}

/// `s` without its leading `\s*`.
fn skip_space(s: &str) -> &str {
    s.trim_start_matches(is_space)
}

fn check(src: &SourceFile, comments: &[Comment]) -> Vec<Offense> {
    let mut out = Vec::new();
    for c in comments {
        let line0 = crate::cops::util::line0(src, c.begin);
        let line = src.line_text(line0);
        let text = src.text(c.begin, c.end);
        let Some(keyword) = offensive(&line, &text) else {
            continue;
        };
        out.push(offense(src, c, keyword, &text));
    }
    out
}

/// `offensive?(comment)`, giving the line's keyword (`match[:keyword]`).
fn offensive(line: &str, text: &str) -> Option<&'static str> {
    if rbs_inline_annotation(line, text) || steep_annotation(text) {
        return None;
    }
    let rest = skip_space(line);
    let keyword = KEYWORDS.into_iter().find(|k| {
        rest.strip_prefix(k)
            .is_some_and(|t| t.starts_with(is_space))
    })?;
    if allowed_comment(line) {
        return None;
    }
    // `REGEXP` (`(?<keyword>\S+).*#`): the first `\S+` run of the line is
    // the keyword (it is followed by `\s`), and the comment's `#` follows.
    line[line.len() - rest.len() + keyword.len()..]
        .contains('#')
        .then_some(keyword)
}

/// `ALLOWED_COMMENT_REGEXES.any? { |r| r.match?(line) }`.
fn allowed_comment(line: &str) -> bool {
    line.match_indices('#').any(|(i, _)| {
        let after = skip_space(&line[i + 1..]);
        if after.starts_with(":nodoc:") || after.starts_with(":yields:") {
            return true;
        }
        directive_after_hash(after)
    })
}

/// `rubocop\s*:\s*(?:modes)\b` at the start of `s`.
fn directive_after_hash(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("rubocop") else {
        return false;
    };
    let Some(rest) = skip_space(rest).strip_prefix(':') else {
        return false;
    };
    let rest = skip_space(rest);
    DIRECTIVE_MODES.into_iter().any(|m| {
        rest.strip_prefix(m).is_some_and(|t| {
            !t.chars()
                .next()
                .is_some_and(crate::unicode::is_boundary_word)
        })
    })
}

/// `rbs_inline_annotation?(line, comment)`.
fn rbs_inline_annotation(line: &str, text: &str) -> bool {
    if subclass_definition(line) {
        // `comment.text.start_with?(/#\[.+\]/)`.
        let Some(rest) = text.strip_prefix("#[") else {
            return false;
        };
        let mut chars = rest.chars();
        match chars.next() {
            Some(c) if c != '\n' => {}
            _ => return false,
        }
        let tail = chars.as_str();
        let upto = tail.find('\n').map_or(tail, |n| &tail[..n]);
        upto.contains(']')
    } else if method_or_end_definition(line) {
        text.starts_with("#:")
    } else {
        false
    }
}

/// `SUBCLASS_DEFINITION`: `\A\s*class\s+(\w|::)+\s*<\s*(\w|::)+`.
fn subclass_definition(line: &str) -> bool {
    let Some(rest) = skip_space(line).strip_prefix("class") else {
        return false;
    };
    let after = skip_space(rest);
    if after.len() == rest.len() {
        return false;
    }
    let Some(after) = name_run(after) else {
        return false;
    };
    let Some(after) = skip_space(after).strip_prefix('<') else {
        return false;
    };
    name_run(skip_space(after)).is_some()
}

/// One or more `(\w|::)` at the start of `s`, the rest after the longest
/// run (backtracking to a shorter run never helps the rest of the
/// pattern: `\s*<` cannot start with a word character or `:`).
fn name_run(s: &str) -> Option<&str> {
    let b = s.as_bytes();
    let mut i = 0;
    loop {
        if i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
            i += 1;
        } else if b[i..].starts_with(b"::") {
            i += 2;
        } else {
            break;
        }
    }
    (i > 0).then(|| &s[i..])
}

/// `METHOD_OR_END_DEFINITIONS`: `\A\s*(def\s|end)`.
fn method_or_end_definition(line: &str) -> bool {
    let rest = skip_space(line);
    rest.starts_with("end")
        || rest
            .strip_prefix("def")
            .is_some_and(|t| t.starts_with(is_space))
}

/// `steep_annotation?`: `#\ssteep:ignore(\s|\z)` anywhere in the text.
fn steep_annotation(text: &str) -> bool {
    text.match_indices('#').any(|(i, _)| {
        let mut chars = text[i + 1..].chars();
        if !chars.next().is_some_and(is_space) {
            return false;
        }
        chars
            .as_str()
            .strip_prefix("steep:ignore")
            .is_some_and(|t| t.is_empty() || t.starts_with(is_space))
    })
}

/// `register_offense`.
fn offense(src: &SourceFile, c: &Comment, keyword: &str, text: &str) -> Offense {
    let raw = &src.raw;
    let mut b = c.begin;
    while b > 0 && matches!(raw[b - 1], b' ' | b'\t') {
        b -= 1;
    }
    let mut e = c.end;
    while e < raw.len() && matches!(raw[e], b' ' | b'\t') {
        e += 1;
    }
    let mut corrector = crate::corrector::Corrector::new(raw.len());
    let _ = corrector.remove(b, e);
    if keyword != "end" {
        let start = crate::cops::util::line_start_of(src, c.begin);
        let end = crate::cops::util::line_end_of(raw, start);
        let _ = corrector.insert_before(start, end, format!("{text}\n").into_bytes());
    }
    Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message: format!("Do not place comments on the same line as the `{keyword}` keyword."),
        begin: c.begin,
        end: c.end,
        correctable: true,
        corrector: Some(corrector),
        ..Default::default()
    }
}
