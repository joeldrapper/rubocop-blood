//! Helpers shared by native cops: positions as upstream's `Util`,
//! `RangeHelp` and `Alignment` see them, upstream's `AlignmentCorrector`,
//! Parser-AST shapes (`shapes`), Parser node equality (`parser_eq`),
//! `RuboCop::MagicComment` (`magic_comment`) and
//! the nil-methods list (`nil_methods`).

pub mod alignment_corrector;
pub mod magic_comment;
mod nil_methods;
mod parser_eq;
pub mod ruby_inspect;
mod shapes;

pub use nil_methods::{nil_methods, operator_method};
pub use parser_eq::*;
pub use shapes::*;

use crate::source::SourceFile;

/// `Unicode::DisplayWidth.of(text)` (unicode-display_width 3.3.0), with
/// emoji sequences folded as `EmojiSupport.recommended` picks for the
/// environment; shared with the formatters.
pub fn display_width(text: &str) -> usize {
    crate::formatter::display_width::of(text)
}

/// `Alignment#display_column`: the display width of the line's text before
/// `byte`.
pub fn display_column(src: &SourceFile, byte: usize) -> usize {
    let idx = src.line_index();
    let start = idx.line_start(idx.line_of(byte));
    display_width(&src.text(start, byte))
}

/// 0-based character column of `byte` (`Range#column`).
pub fn column(src: &SourceFile, byte: usize) -> usize {
    src.line_index().line_col(byte).1
}

/// 0-based line of `byte`.
pub fn line0(src: &SourceFile, byte: usize) -> usize {
    src.line_index().line_of(byte)
}

/// Start of the line holding `byte`.
pub fn line_start_of(src: &SourceFile, byte: usize) -> usize {
    let idx = src.line_index();
    idx.line_start(idx.line_of(byte))
}

/// `Util#begins_its_line?`: only whitespace (`\s`) precedes `byte` on its
/// line.
pub fn begins_its_line(src: &SourceFile, byte: usize) -> bool {
    let start = line_start_of(src, byte);
    src.raw[start..byte].iter().all(|&b| is_space(b))
}

/// `processed_source.lines.size`: all of `Buffer#source_lines` unless one
/// is `__END__` (`trim_lines_after_data_marker`), then up to the first such
/// line at an index at or after the last token's (1-based) line.
///
/// The last token is in Parser's order, where a heredoc's body comes before
/// the rest of its opening line, so a heredoc opened on the last line of
/// code whose body holds a line `__END__` cuts `lines` there (and
/// `Alignment#display_column` raises below it; see
/// [`crate::cops::mixins::alignment::checked_display_column`]).
pub fn processed_lines_len(file: &super::FileContext<'_>) -> usize {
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

/// Ruby's `\s`: space, `\t`, `\n`, `\v`, `\f`, `\r`.
pub fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// End of the line holding `byte`, before its line break (and before the
/// CR of a CRLF), as Parser's `Buffer#line_range` ends it.
pub fn line_end_of(src: &[u8], byte: usize) -> usize {
    let mut e = src[byte.min(src.len())..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(src.len(), |p| byte + p);
    if e > byte && src[e - 1] == b'\r' && e < src.len() {
        e -= 1;
    }
    e
}

/// The byte where the character at offset `chars` begins (the inverse of
/// `LineIndex::char_offset`, including its past-the-end convention). Never
/// a trail byte of a multi-byte character; for a CRLF it is the CR.
pub fn byte_at_char(src: &SourceFile, chars: usize) -> usize {
    let idx = src.line_index();
    let len = src.raw.len();
    let total = idx.char_offset(len);
    if chars >= total {
        return len + (chars - total);
    }
    // Smallest byte whose character offset is `chars`.
    let (mut lo, mut hi) = (0, len);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if idx.char_offset(mid) < chars {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    // A trail byte already counts the character it belongs to, so the
    // smallest byte at `chars` can be the previous character's trail byte:
    // step over trail bytes (but not over the CR of a CRLF, which is the
    // line break's first byte).
    while lo < len && src.raw[lo] != b'\r' && idx.char_offset(lo + 1) == idx.char_offset(lo) {
        lo += 1;
    }
    lo
}

/// `AllowedPattern#allowed_pattern_regexps`: `AllowedPatterns` and
/// `IgnoredPatterns` (strings become `Regexp.new(string)`), plus
/// `IgnoredMethods`/`ExcludedMethods` when any of those is a regexp. `Err`
/// for values upstream would reject or that do not compile.
pub fn allowed_patterns(
    cop_config: &crate::config::CopConfig,
) -> Result<Vec<std::sync::Arc<crate::config::value::Regexp>>, String> {
    use crate::config::Value;
    use crate::config::value::Regexp;
    use std::sync::Arc;
    let values = |key: &str| -> Vec<Value> {
        match cop_config.get(key) {
            None | Some(Value::Nil) => vec![],
            Some(Value::Array(a)) => (**a).clone(),
            Some(v) => vec![v.clone()],
        }
    };
    let mut all = values("AllowedPatterns");
    all.extend(values("IgnoredPatterns"));
    let deprecated: Vec<Value> = values("IgnoredMethods")
        .into_iter()
        .chain(values("ExcludedMethods"))
        .collect();
    if deprecated.iter().any(|v| matches!(v, Value::Regexp(_))) {
        all.extend(deprecated);
    }
    all.into_iter()
        .map(|v| match v {
            Value::Regexp(r) => Ok(r),
            Value::Str(s) => {
                let r = Arc::new(Regexp::new(s.clone(), 0));
                r.compiled()
                    .map(|_| ())
                    .ok_or_else(|| format!("invalid pattern {s:?}"))?;
                Ok(r)
            }
            other => Err(format!("unsupported pattern {}", other.inspect())),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn widths() {
        assert_eq!(display_width("\t  a"), 4);
        assert_eq!(display_width("日本"), 4);
        assert_eq!(display_width("a\u{301}"), 1);
        assert_eq!(display_width("\u{200b}"), 0);
        assert_eq!(display_width("\r"), 0);
    }

    #[test]
    fn byte_at_char_is_a_character_boundary() {
        let src = SourceFile::from_bytes(
            std::path::PathBuf::from("t.rb"),
            "aé日b\r\nc".as_bytes().to_vec(),
        );
        // a=0, é=1..3, 日=3..6, b=6, CR=7, LF=8, c=9
        let bytes: Vec<usize> = (0..8).map(|c| byte_at_char(&src, c)).collect();
        assert_eq!(bytes, vec![0, 1, 3, 6, 7, 9, 10, 11]);
        for c in 0..7 {
            let b = byte_at_char(&src, c);
            assert_eq!(src.line_index().char_offset(b), c);
        }
    }
}
