//! `Layout/EmptyLineAfterMagicComment`: too few empty lines after the last
//! magic comment before the first line of code.
//!
//! A port of upstream's cop (rubocop 1.92.3), quirks included:
//!
//! * The candidates are the comments that start on a line before the AST's
//!   first line (all of them when there is no AST), shebang and
//!   `=begin`/`=end` blocks included. The last one `MagicComment.parse(text)
//!   .any?` accepts is the magic comment; [`magic_comment`] ports that check
//!   (Emacs, Vim and simple styles, every key `any?` reads) with upstream's
//!   regexps on Onigmo semantics. A `=begin` block counts when an
//!   unanchored Emacs (`-*- coding: x -*-`) or Vim (`# vim: a=b,
//!   fileencoding=x`) pattern matches one of its lines.
//! * Empty lines are counted from the magic comment's *first* line (a
//!   `=begin` block is not skipped), with `line.strip.empty?` on
//!   `processed_source.lines`, which ends at an `__END__` line after the
//!   last token's line. No offense when the count runs off those lines
//!   (trailing empty lines).
//! * The offense is `source_range(buffer, line + 1, 0)`, one character at
//!   the start of the line after the magic comment (a CRLF when that line
//!   is empty), and the correction inserts `"\n"` times the missing count
//!   before it.

use crate::config::Value;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use std::borrow::Cow;
use std::sync::OnceLock;

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLineAfterMagicComment),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (19,288), 5 repos x {src, default}, NumberOfEmptyLines 2 and TargetRubyVersion 2.7 on rails/discourse, 102 edge files (BOM, CRLF, `\\r\\r\\n`, shebang, encodings, `=begin`, `__END__`) at Ruby 2.7/3.4 x N 1-3; -a/-A 0 diffs (rails, mastodon, discourse, spec, edge files). A `NumberOfEmptyLines` that is not a positive integer runs in the bridge, which raises upstream's `ValidationError`.",
};

pub const COP_NAME: &str = "Layout/EmptyLineAfterMagicComment";

pub struct EmptyLineAfterMagicComment;

struct Cfg {
    /// `NumberOfEmptyLines`.
    number: usize,
}

impl super::NativeCop for EmptyLineAfterMagicComment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `validate_config`: a positive Integer, or upstream raises.
        let number = match cop_config.get("NumberOfEmptyLines") {
            None => 1,
            Some(Value::Int(n)) if *n > 0 => usize::try_from(*n).map_err(|e| e.to_string())?,
            Some(v) => return Err(format!("NumberOfEmptyLines {}", v.inspect())),
        };
        Ok(Box::new(Cfg { number }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file, self.number).into_iter().collect()
    }
}

fn check(file: &super::FileContext<'_>, number: usize) -> Option<Offense> {
    let src = file.source;
    let idx = src.line_index();
    let ast_line0 = ast_first_line0(file);
    let comments = crate::directives::comments(file.parse);
    // `comments_before_code(source).reverse.find { ... }`
    let before_code = comments
        .iter()
        .position(|c| ast_line0.is_some_and(|l| idx.line_of(c.begin) >= l))
        .unwrap_or(comments.len());
    let magic = comments[..before_code]
        .iter()
        .rev()
        .find(|c| magic_comment(&comment_text(src, c.begin, c.end)))?;

    // `last_magic_comment.loc.line`, 1-based: the 0-based index of the
    // line after it.
    let first = idx.line_of(magic.begin) + 1;
    let lines = Lines { file };
    let mut actual = 0;
    let stop = loop {
        match lines.get(first + actual) {
            Some(line) if blank(&line) => actual += 1,
            other => break other,
        }
    };
    // Trailing empty lines are `Layout/TrailingEmptyLines`' responsibility.
    stop?;
    if actual >= number {
        return None;
    }

    let begin = idx.line_start(first);
    let end = first_char_end(src, first, begin);
    let mut corrector = crate::corrector::Corrector::new(src.raw.len());
    corrector
        .insert_before(begin, end, vec![b'\n'; number - actual])
        .ok()?;
    Some(Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message: format!(
            "Expected at least {number} empty {} after magic comments; found {actual}.",
            if number == 1 { "line" } else { "lines" }
        ),
        begin,
        end,
        correctable: true,
        corrector: Some(corrector),
        ..Default::default()
    })
}

/// The 0-based line of `source.ast.loc.line`, or `None` without an AST.
fn ast_first_line0(file: &super::FileContext<'_>) -> Option<usize> {
    let root = file.parse.node();
    let program = root.as_program_node()?;
    let first = program.statements().body().iter().next()?;
    Some(
        file.source
            .line_index()
            .line_of(first.location().start() as usize),
    )
}

/// `Comment#text`: the comment's source as Parser's buffer holds it (UTF-8,
/// CRLF as LF). A binary file's non-ASCII bytes are single characters that
/// no `[[:alnum:]]` or `\s` matches; U+FFFD stands for each.
fn comment_text(src: &SourceFile, begin: usize, end: usize) -> Cow<'_, str> {
    if !src.encoding().is_binary() {
        return src.text(begin, end);
    }
    let bytes = &src.raw[begin..end];
    let mut out = String::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
            // CRLF is LF in the buffer.
        } else if b.is_ascii() {
            out.push(b as char);
        } else {
            out.push('\u{FFFD}');
        }
        i += 1;
    }
    Cow::Owned(out)
}

/// `line.strip.empty?`: only ASCII whitespace and NUL.
fn blank(line: &[u8]) -> bool {
    line.iter()
        .all(|b| matches!(b, b'\0' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' '))
}

/// The byte end of `source_range(buffer, line, 0)` (one buffer character)
/// on the 0-based line `line0`, which starts at `begin`.
fn first_char_end(src: &SourceFile, line0: usize, begin: usize) -> usize {
    let raw = &src.raw;
    match raw.get(begin) {
        Some(b'\r') if raw.get(begin + 1) == Some(&b'\n') => begin + 2,
        Some(b'\n') => begin + 1,
        Some(_) => src.byte_at(line0, 1),
        None => begin,
    }
}

/// `processed_source[ix]`: `Buffer#source_lines`, cut at the first
/// `__END__` line after the last token's line.
struct Lines<'a, 'f> {
    file: &'a super::FileContext<'f>,
}

impl Lines<'_, '_> {
    fn get(&self, ix: usize) -> Option<Cow<'_, [u8]>> {
        let src = self.file.source;
        if ix >= src.line_count() {
            return None;
        }
        let line = src.line_bytes(ix);
        // Counting stops at the first line that is not blank, so only an
        // `__END__` line where it stops can be the cut.
        if line.as_ref() == b"__END__" {
            let tokens = self.file.tokens();
            if let Some(last) = tokens.as_slice().last()
                && ix >= tokens.line(last)
            {
                return None;
            }
        }
        Some(line)
    }
}

// ---------------------------------------------------------------------------
// `MagicComment.parse(text).any?`

/// `TOKEN`.
const TOKEN: &str = r"[[:alnum:]\-_]+";

fn regex(cell: &'static OnceLock<onig::Regex>, source: &str, options: i64) -> &'static onig::Regex {
    cell.get_or_init(|| crate::config::regex::compile(source, options).expect("built-in regexp"))
}

/// `EmacsComment::REGEXP`, with the token as group 1.
fn emacs_regexp() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    regex(&C, r"-\*-(.+)-\*-", 0)
}

/// `VimComment::REGEXP`, with the token as group 1.
fn vim_regexp() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    regex(&C, r"#\s*vim:\s*(.+)", 0)
}

/// `EditorComment#match` for the keywords an Emacs comment's `any?` reads
/// (`frozen_string_literal`, `encoding`, `warn_indent`,
/// `shareable_constant_value`; Emacs comments have no `rbs_inline` or
/// `typed`).
fn emacs_token() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    regex(
        &C,
        &format!(
            r"\A(?:frozen[_-]string[_-]literal|(?:en)?coding|warn[_-]indent|shareable[_-]constant[_-]value)\s*:\s*{TOKEN}\z"
        ),
        0,
    )
}

/// `EditorComment#match` for `VimComment::KEYWORDS[:encoding]`, the only
/// key a Vim comment's `any?` reads.
fn vim_token() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    regex(&C, &format!(r"\Afileencoding\s*=\s*{TOKEN}\z"), 0)
}

/// `SimpleComment`'s `frozen_string_literal`, `warn_indent`,
/// `shareable_constant_value` and `typed` extractions.
fn simple_keys() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    regex(
        &C,
        &format!(
            r"\A\s*#\s*(?:frozen[_-]string[_-]literal|warn[_-]indent|shareable[_-]constant[_-]value|typed):\s*{TOKEN}\s*\z"
        ),
        1,
    )
}

/// `SimpleComment#encoding`.
fn simple_encoding() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    regex(
        &C,
        &format!(
            r"\A\s*\#\s*(?:frozen_string_literal:\s*(?:true|false))?\s*(?:en)?coding: {TOKEN}"
        ),
        1,
    )
}

/// `SimpleComment#extract_rbs_inline_value`, the value as group 1.
fn simple_rbs_inline() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    regex(&C, &format!(r"\A\s*#\s*rbs_inline:\s*({TOKEN})\s*\z"), 1)
}

/// `MagicComment.parse(text).any?`.
pub(crate) fn magic_comment(text: &str) -> bool {
    if let Some(caps) = emacs_regexp().captures(text) {
        let token = caps.at(1).unwrap_or("");
        return ruby_split(token, ";")
            .iter()
            .any(|t| emacs_token().is_match(ruby_strip(t)));
    }
    if let Some(caps) = vim_regexp().captures(text) {
        let token = caps.at(1).unwrap_or("");
        let tokens = ruby_split(token, ", ");
        // `VimComment#encoding`: only with more than one token.
        return tokens.len() > 1 && tokens.iter().any(|t| vim_token().is_match(ruby_strip(t)));
    }
    simple_keys().is_match(text)
        || simple_encoding().find(text).is_some()
        || simple_rbs_inline()
            .captures(text)
            .and_then(|c| c.at(1))
            .is_some_and(|v| v == "enabled" || v == "disabled")
}

/// `String#split(sep)` with a string separator: trailing empty fields go.
fn ruby_split<'a>(s: &'a str, sep: &str) -> Vec<&'a str> {
    let mut parts: Vec<&str> = s.split(sep).collect();
    while parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    parts
}

/// `String#strip`: ASCII whitespace and NUL on both ends.
fn ruby_strip(s: &str) -> &str {
    s.trim_matches(|c| matches!(c, '\0' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' '))
}

#[cfg(test)]
mod tests;
