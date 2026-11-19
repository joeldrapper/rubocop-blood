//! Helpers shared by native cops: positions as upstream's `Util`,
//! `RangeHelp` and `Alignment` see them, and upstream's
//! `AlignmentCorrector`.

pub mod alignment_corrector;
mod display_width_table;

use crate::source::SourceFile;

/// `Unicode::DisplayWidth.of(text)` (unicode-display_width 3.3.0) as the
/// sum of each character's width. The gem also folds emoji sequences
/// (ZWJ sequences, modifiers) into one wide character; those are not
/// modelled.
pub fn display_width(text: &str) -> usize {
    text.chars().map(char_width).sum()
}

fn char_width(c: char) -> usize {
    let cp = c as u32;
    if (0x20..0x7F).contains(&cp) {
        return 1;
    }
    let table = display_width_table::NON_ONE;
    let i = table.partition_point(|&(_, last, _)| last < cp);
    match table.get(i) {
        Some(&(first, _, w)) if first <= cp => w as usize,
        _ => 1,
    }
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

/// The byte offset of the character offset `chars` (the inverse of
/// `LineIndex::char_offset`, including its past-the-end convention).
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
            Some(Value::Array(a)) => a.clone(),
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
}
