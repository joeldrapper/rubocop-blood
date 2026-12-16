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
            // A binary (`/n`) regexp raises on non-ASCII text upstream.
            Value::Regexp(r) if r.compiled().is_none() => {
                Err(format!("pattern {} can't match natively", r.source))
            }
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

/// `Regexp.new(source).fixed_encoding?` for a UTF-8 source (`extended`
/// for the `x` option): whether it holds a non-ASCII character, or, outside
/// comments (`(?#...)`, and `#` to the end of the line in extended mode), a
/// `\u` or `\x` escape of a non-ASCII character or a `\p{...}` property.
pub fn fixed_utf8(source: &str, extended: bool) -> bool {
    if !source.is_ascii() {
        return true;
    }
    let b = source.as_bytes();
    let hex =
        |s: &[u8]| -> Option<u32> { u32::from_str_radix(std::str::from_utf8(s).ok()?, 16).ok() };
    // The extended flag of each open group, innermost last.
    let mut groups = vec![extended];
    let mut class_depth = 0usize;
    let mut i = 0;
    while i < b.len() {
        let x = *groups.last().expect("outermost group");
        match b[i] {
            b'\\' => {
                match b.get(i + 1) {
                    Some(b'p' | b'P') if b.get(i + 2) == Some(&b'{') => return true,
                    Some(b'u') if b.get(i + 2) == Some(&b'{') => {
                        let end = b[i..]
                            .iter()
                            .position(|&c| c == b'}')
                            .map_or(b.len(), |e| i + e);
                        let body = std::str::from_utf8(&b[i + 3..end]).unwrap_or("");
                        if body
                            .split_ascii_whitespace()
                            .any(|h| hex(h.as_bytes()).is_some_and(|v| v >= 0x80))
                        {
                            return true;
                        }
                    }
                    Some(b'u') => {
                        if b.get(i + 2..i + 6).and_then(hex).is_some_and(|v| v >= 0x80) {
                            return true;
                        }
                    }
                    Some(b'x') => {
                        let n = b[i + 2..]
                            .iter()
                            .take(2)
                            .take_while(|c| c.is_ascii_hexdigit())
                            .count();
                        if n > 0 && hex(&b[i + 2..i + 2 + n]).is_some_and(|v| v >= 0x80) {
                            return true;
                        }
                    }
                    _ => {}
                }
                i += 2;
            }
            b'[' => {
                class_depth += 1;
                i += 1;
            }
            b']' if class_depth > 0 => {
                class_depth -= 1;
                i += 1;
            }
            _ if class_depth > 0 => i += 1,
            b'(' if b[i..].starts_with(b"(?#") => {
                // A comment, to the first unescaped `)`.
                i += 3;
                while i < b.len() && b[i] != b')' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
                i += 1;
            }
            b'(' => {
                // `(?imx-imx)` sets the flags for the rest of the group,
                // `(?imx-imx:...)` for a new group; any other group inherits.
                // Ruby's scan also steps over the `a`, `d` and `u` options
                // (`(?ux)` turns `x` on), as Onigmo accepts them there.
                let mut new_x = x;
                let mut j = i + 1;
                if b.get(j) == Some(&b'?') {
                    j += 1;
                    let mut on = true;
                    while let Some(&c) = b.get(j) {
                        match c {
                            b'-' => on = false,
                            b'x' => new_x = on,
                            b'i' | b'm' | b'a' | b'd' | b'u' => {}
                            _ => break,
                        }
                        j += 1;
                    }
                    if j > i + 2 && b.get(j) == Some(&b')') {
                        *groups.last_mut().expect("outermost group") = new_x;
                        i = j + 1;
                        continue;
                    }
                    if b.get(j) != Some(&b':') {
                        new_x = x;
                    }
                }
                groups.push(new_x);
                i += 1;
            }
            b')' => {
                if groups.len() > 1 {
                    groups.pop();
                }
                i += 1;
            }
            b'#' if x => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            _ => i += 1,
        }
    }
    false
}

/// A binary source's bytes as text to measure and match: one character
/// per byte. A non-ASCII byte becomes U+0378, an unassigned code point: like
/// a high byte in Ruby's binary matching it is in no character class
/// (`[[:cntrl:]]`, `[[:print:]]`, `\w`, `\s`, ...), but matches `.`, negated
/// classes and `\W`/`\S`. (U+0080 would be a control character.)
pub fn bytes_as_chars(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|&b| if b < 0x80 { b as char } else { '\u{378}' })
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

    #[test]
    fn fixed_encoding_patterns() {
        // As Ruby 3.3.6's `Regexp.new(s, x ? Regexp::EXTENDED : 0).fixed_encoding?`.
        let cases: &[(&str, bool, bool)] = &[
            ("\u{e9}", false, true),
            ("\\p{L}", false, true),
            ("\\P{L}", false, true),
            ("\\u00e9", false, true),
            ("\\u{e9}", false, true),
            ("\\xC3\\xA9", false, true),
            ("[\\p{L}]", false, true),
            ("x # \\p{L}", false, true),
            ("(?#[)\\p{L}", false, true),
            ("(?x)[#]\\p{L}", false, true),
            ("(?x)x \\# \\p{L}", false, true),
            ("(?x)x(?-x) # \\p{L}\n", false, true),
            ("(?x)(?#a)\\p{L}", false, true),
            ("(?x) x # c\n \\p{L}", false, true),
            ("(?x)[a # \\p{L}]", false, true),
            ("(?-x)x # \\p{L}\n", true, true),
            ("(?#\u{e9})x", false, true),
            ("a", false, false),
            ("\\u0041", false, false),
            ("\\u{41}", false, false),
            ("\\x41", false, false),
            ("\\\\p{L}", false, false),
            ("[[:alpha:]]", false, false),
            ("\\h", false, false),
            ("(?#\\p{L})x", false, false),
            ("(?#\\)\\p{L})x", false, false),
            ("x # \\p{L}\n", true, false),
            ("x # \\xC3\\xA9\n", true, false),
            ("(?x)x # \\p{L}\n", false, false),
            ("(?x:x # \\p{L}\n)", false, false),
            ("(?x)x # \\u00e9", false, false),
            ("(?ix)x # \\p{L}\n", false, false),
            ("(?x-i)x # \\p{L}\n", false, false),
            // The `a`, `d` and `u` options don't stop the flag scan.
            ("(?ux)caf # \\p{L}", false, false),
            ("(?xu)caf # \\p{L}", false, false),
            ("(?ax)caf # \\p{L}", false, false),
            ("(?dx)caf # \\p{L}", false, false),
            ("(?imxadu)caf # \\p{L}", false, false),
            ("(?ux:caf # \\p{L}\n)", false, false),
            ("(?ax:x # \\p{L}\n)", true, false),
            ("(?a:x # \\p{L}\n)", true, false),
            ("(?a:x # \\p{L}\n)", false, true),
            ("(?u-x)caf # \\p{L}", true, true),
            ("(?u-ix)caf # \\p{L}", true, true),
            ("(?x)(?u-x)a # \\p{L}", false, true),
            ("(?x)(?u)caf # \\p{L}", false, false),
            ("(?u)(?x)caf # \\p{L}", false, false),
            ("(?x)caf # \u{e9}", false, true),
            ("(?a)\\p{L}", false, true),
            ("(?u)caf", false, false),
            ("(?#\\p{L})caf", false, false),
        ];
        for &(s, x, fixed) in cases {
            assert_eq!(fixed_utf8(s, x), fixed, "{s:?} x={x}");
        }
    }

    #[test]
    fn binary_high_bytes_match_no_class() {
        let t = bytes_as_chars(b"\xe9\xff");
        for re in [
            "[[:cntrl:]]",
            "[[:print:]]",
            "[[:graph:]]",
            "[[:alpha:]]",
            "(?u)\\w",
            "\\s",
        ] {
            let re = crate::config::regex::compile(re, 0).unwrap();
            assert!(re.find(&t).is_none(), "{re:?}");
        }
        for re in [
            "^..$",
            "^\\W\\W$",
            "^\\S\\S$",
            "^[^a]{2}$",
            "^[[:^cntrl:]]{2}$",
        ] {
            let re = crate::config::regex::compile(re, 0).unwrap();
            assert!(re.find(&t).is_some(), "{re:?}");
        }
    }
}
