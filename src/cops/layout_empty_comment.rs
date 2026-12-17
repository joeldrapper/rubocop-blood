//! `Layout/EmptyComment`: comments with nothing but `#`.
//!
//! A port of upstream's comment-list cop (rubocop 1.92.3), quirks included:
//!
//! * The cop walks `processed_source.comments` (Parser's list, `=begin`
//!   blocks included) and never looks at tokens or nodes. A comment is
//!   empty when its `text.strip` (Ruby's whitespace plus NUL) is `#`, or any
//!   run of `#` under `AllowBorderComment: false`.
//! * Under `AllowMarginComment` (the default), comments are first chunked
//!   (`chunk_while`): each comment starting on the line after the previous
//!   one's *start* line at the same character column joins its chunk, and a
//!   chunk is reported, every comment of it, only when all of its comments
//!   are empty. An `=begin` block right after a `#` at column 0 joins that
//!   `#`'s chunk and keeps it from being reported. Inline comments chunk too
//!   (`a #` above `b #`). A UTF-8 BOM is a column on line 1.
//! * The correction removes the comment and the spaces and tabs before it
//!   when the line's text before the comment is not blank (`strip.empty?`),
//!   and otherwise the whole line with its line break
//!   (`range_by_whole_lines(include_final_newline: true)`, which measures
//!   the line by `Buffer#source_line`, so a CR that `chomp` hides before a
//!   CRLF stays in the file).

use crate::directives::{Comment, comments};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::ParseResult;

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyComment),
    status: super::Status::Verified,
    notes: "0 diffs (offenses, -a, -A): spec corpus, all corpus repos (src, default), rubocop spec suite (--only) and its mini corpus; AllowBorderComment/AllowMarginComment true/false (separately and together) on rails, discourse, mastodon (offenses, TargetRubyVersion 2.7 and 3.4) and on repos + mini corpus under -a/-A; edge files (consecutive/inline chunks, `#` with trailing spaces/tabs/NUL, `=begin`, shebang/magic comments, CRLF, lone CR, BOM, ISO-8859-1/Shift_JIS/binary, heredocs, `__END__`, `&.`, numblock/`it`, directives, no final newline) under all four option sets at 2.7 and 3.4, offenses and corrected bytes",
};

pub const COP_NAME: &str = "Layout/EmptyComment";
const MSG: &str = "Source code comment is empty.";

pub struct EmptyComment;

/// The cop with its configuration read.
#[derive(Debug, Clone, Copy)]
pub struct Settings {
    /// `AllowBorderComment`.
    allow_border: bool,
    /// `AllowMarginComment`.
    allow_margin: bool,
}

impl super::NativeCop for EmptyComment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let flag = |key| cop_config.get(key).is_some_and(|v| v.truthy());
        Ok(Box::new(Settings {
            allow_border: flag("AllowBorderComment"),
            allow_margin: flag("AllowMarginComment"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.parse, *self)
    }
}

/// Runs the cop over one file.
pub fn check(src: &SourceFile, parse: &ParseResult<'_>, settings: Settings) -> Vec<Offense> {
    let list = comments(parse);
    let empty: Vec<bool> = list
        .iter()
        .map(|c| empty_comment(c.text(&src.raw), settings.allow_border))
        .collect();
    let mut offenses = vec![];
    if !settings.allow_margin {
        for (c, _) in list.iter().zip(&empty).filter(|(_, e)| **e) {
            offenses.push(offense(src, c));
        }
        return offenses;
    }
    let idx = src.line_index();
    let mut i = 0;
    while i < list.len() {
        // `chunk_while { |i, j| i.loc.line.succ == j.loc.line && i.loc.column == j.loc.column }`
        let mut j = i + 1;
        while j < list.len() {
            let (pl, pc) = idx.line_col(list[j - 1].begin);
            let (l, c) = idx.line_col(list[j].begin);
            if pl + 1 != l || pc != c {
                break;
            }
            j += 1;
        }
        if empty[i..j].iter().all(|&e| e) {
            offenses.extend(list[i..j].iter().map(|c| offense(src, c)));
        }
        i = j;
    }
    offenses
}

/// Ruby's `String#strip` set: whitespace and NUL.
fn strip_char(b: u8) -> bool {
    matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')
}

/// `empty_comment_only?("#{comment.text.strip}\n")` for one comment: its
/// stripped text is `#` (`/\A(#\n)+\z/`), or `#+` without border comments
/// (`/\A(#+\n)+\z/`). An `=begin` block never is. Every byte compared is
/// ASCII, so the raw bytes stand for the decoded text.
fn empty_comment(text: &[u8], allow_border: bool) -> bool {
    let start = text.iter().position(|&b| !strip_char(b));
    let Some(start) = start else {
        return false;
    };
    let end = text.iter().rposition(|&b| !strip_char(b)).unwrap() + 1;
    let core = &text[start..end];
    if allow_border {
        core == b"#"
    } else {
        core.iter().all(|&b| b == b'#')
    }
}

fn offense(src: &SourceFile, c: &Comment) -> Offense {
    Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message: MSG.to_string(),
        begin: c.begin,
        end: c.end,
        correctable: true,
        edits: vec![removal(src, c)],
        ..Default::default()
    }
}

/// `EmptyComment#autocorrect`'s removal range.
fn removal(src: &SourceFile, c: &Comment) -> Edit {
    let raw = &src.raw;
    let idx = src.line_index();
    let line0 = idx.line_of(c.begin);
    let line_start = idx.line_start(line0);
    // `inline_comment?`: `processed_source.lines[line - 1][0...column].strip`
    // is not empty. Non-ASCII characters are never stripped, so the raw
    // bytes decide it.
    let inline = !raw[line_start..c.begin].iter().all(|&b| strip_char(b));
    let (begin, end) = if inline {
        // `range_with_surrounding_space(newlines: false)`: spaces and tabs on
        // both sides (a comment runs to its line's end).
        let mut b = c.begin;
        while b > 0 && matches!(raw[b - 1], b' ' | b'\t') {
            b -= 1;
        }
        let mut e = c.end;
        while e < raw.len() && matches!(raw[e], b' ' | b'\t') {
            e += 1;
        }
        (b, e)
    } else {
        // `range_by_whole_lines(include_final_newline: true)`: from the
        // line's start to one character past the end of
        // `buffer.source_line(last_line)`, within the buffer.
        let last0 = idx.line_of(c.end);
        let chars = (idx.char_offset(chomped_line_end(raw, idx, last0)) + 1)
            .min(idx.char_offset(raw.len()));
        (line_start, super::util::byte_at_char(src, chars))
    };
    Edit {
        begin,
        end,
        replacement: vec![],
        replacement_json: None,
    }
}

/// The end of the 0-based line `line0` as `Buffer#source_lines` has it:
/// before the LF (and the CR of a CRLF), then `chomp!("\n")` drops one more
/// CR, as it does for a last line ending in CR.
fn chomped_line_end(raw: &[u8], idx: &crate::source::LineIndex, line0: usize) -> usize {
    let start = idx.line_start(line0);
    let mut end = if line0 + 1 < idx.line_count() {
        let mut e = idx.line_start(line0 + 1) - 1;
        if e > start && raw[e - 1] == b'\r' {
            e -= 1;
        }
        e
    } else {
        raw.len()
    };
    if end > start && raw[end - 1] == b'\r' {
        end -= 1;
    }
    end
}

#[cfg(test)]
mod tests;
