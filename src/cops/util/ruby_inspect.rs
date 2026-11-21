//! Ruby's `String#inspect` and `Symbol#inspect`, for corrections that write
//! a literal's value back as code (`value.inspect`). Results depend on
//! `Encoding.default_external` ([`utf8_external`]): with a non-UTF-8 one
//! every non-ASCII character is escaped.
//!
//! The same functions live privately in `lint_literal_in_interpolation.rs`
//! (and `String#inspect` in `style_string_literals.rs`); new code should use
//! these.

use crate::cops::style_string_literals::ValueEncoding;

/// Whether `Encoding.default_external` is UTF-8.
pub fn utf8_external() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("external"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

/// `value.inspect` for a `str` value: [`binary_inspect`] in a binary
/// source, [`utf8_inspect`] otherwise.
pub fn str_inspect(value: &[u8], enc: ValueEncoding<'_>) -> Vec<u8> {
    match enc {
        ValueEncoding::Binary => binary_inspect(value).into_bytes(),
        _ => utf8_inspect(value, utf8_external()).into_bytes(),
    }
}

/// `value.inspect` for a `sym` value (`:name` or `:"..."`).
pub fn sym_inspect(name: &[u8], enc: ValueEncoding<'_>) -> Vec<u8> {
    let mut s = vec![b':'];
    if symname(name, enc) {
        s.extend_from_slice(name);
    } else {
        s.extend(str_inspect(name, enc));
    }
    s
}

/// Whether `String#inspect` prints the character as is: `[[:print:]]`,
/// and only ASCII when the external encoding is not UTF-8.
fn printable(c: char, utf8_external: bool) -> bool {
    (utf8_external || c.is_ascii()) && crate::unicode::is_print(c)
}

/// Ruby's `String#inspect` for a UTF-8 string, invalid bytes as `\xNN`.
pub fn utf8_inspect(s: &[u8], utf8_external: bool) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for chunk in s.utf8_chunks() {
        let valid = chunk.valid();
        let mut chars = valid.chars().peekable();
        while let Some(c) = chars.next() {
            match c {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
                '\n' => out.push_str("\\n"),
                '\t' => out.push_str("\\t"),
                '\r' => out.push_str("\\r"),
                '\x0c' => out.push_str("\\f"),
                '\x0b' => out.push_str("\\v"),
                '\x08' => out.push_str("\\b"),
                '\x07' => out.push_str("\\a"),
                '\x1b' => out.push_str("\\e"),
                c if printable(c, utf8_external) => out.push(c),
                c if (c as u32) > 0xffff => out.push_str(&format!("\\u{{{:X}}}", c as u32)),
                c => out.push_str(&format!("\\u{:04X}", c as u32)),
            }
        }
        for b in chunk.invalid() {
            out.push_str(&format!("\\x{b:02X}"));
        }
    }
    out.push('"');
    out
}

/// Ruby's `String#inspect` for an ASCII-8BIT string.
pub fn binary_inspect(s: &[u8]) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for (i, &b) in s.iter().enumerate() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'#' if matches!(s.get(i + 1), Some(b'{' | b'$' | b'@')) => out.push_str("\\#"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            b'\r' => out.push_str("\\r"),
            0x0c => out.push_str("\\f"),
            0x0b => out.push_str("\\v"),
            0x08 => out.push_str("\\b"),
            0x07 => out.push_str("\\a"),
            0x1b => out.push_str("\\e"),
            0x20..=0x7e => out.push(b as char),
            _ => out.push_str(&format!("\\x{b:02X}")),
        }
    }
    out.push('"');
    out
}

/// `rb_str_symname_p`: whether `Symbol#inspect` prints the name bare.
pub fn symname(name: &[u8], enc: ValueEncoding<'_>) -> bool {
    let utf8 = utf8_external();
    if name.contains(&0) {
        return false;
    }
    match enc {
        ValueEncoding::Binary => {
            if !name.iter().all(|&b| (0x20..=0x7e).contains(&b)) {
                return false;
            }
        }
        _ => {
            let Ok(s) = std::str::from_utf8(name) else {
                return false;
            };
            if !s.chars().all(|c| printable(c, utf8)) {
                return false;
            }
        }
    }
    symname_type(name)
}

/// `rb_enc_symname_type(..., IDSET_ATTRSET_FOR_SYNTAX) != -1`.
fn symname_type(name: &[u8]) -> bool {
    #[derive(PartialEq)]
    enum Id {
        Local,
        Global,
        Instance,
        Class,
    }
    let Some(&first) = name.first() else {
        return false;
    };
    let at = |i: usize| name.get(i).copied();
    let (ty, start) = match first {
        b'$' => {
            if special_global_name(&name[1..]) {
                return true;
            }
            (Id::Global, 1)
        }
        b'@' => {
            if at(1) == Some(b'@') {
                (Id::Class, 2)
            } else {
                (Id::Instance, 1)
            }
        }
        b'<' => {
            let m = match (at(1), at(2)) {
                (Some(b'<'), _) => 2,
                (Some(b'='), Some(b'>')) => 3,
                (Some(b'='), _) => 2,
                _ => 1,
            };
            return m == name.len();
        }
        b'>' => {
            let m = if matches!(at(1), Some(b'>' | b'=')) {
                2
            } else {
                1
            };
            return m == name.len();
        }
        b'=' => {
            let m = match (at(1), at(2)) {
                (Some(b'~'), _) => 2,
                (Some(b'='), Some(b'=')) => 3,
                (Some(b'='), _) => 2,
                _ => return false,
            };
            return m == name.len();
        }
        b'*' => {
            let m = if at(1) == Some(b'*') { 2 } else { 1 };
            return m == name.len();
        }
        b'+' | b'-' => {
            let m = if at(1) == Some(b'@') { 2 } else { 1 };
            return m == name.len();
        }
        b'|' | b'^' | b'&' | b'/' | b'%' | b'~' | b'`' => return name.len() == 1,
        b'[' if at(1) == Some(b']') => {
            let m = if at(2) == Some(b'=') { 3 } else { 2 };
            return m == name.len();
        }
        b'!' => {
            if name.len() == 1 {
                return true;
            }
            return matches!(at(1), Some(b'=' | b'~')) && name.len() == 2;
        }
        _ => (Id::Local, 0),
    };
    let ident = |b: u8| b == b'_' || b.is_ascii_alphanumeric() || !b.is_ascii();
    let mut m = start;
    match at(m) {
        Some(b) if b == b'_' || b.is_ascii_alphabetic() || !b.is_ascii() => {}
        _ => return false,
    }
    while m < name.len() && ident(name[m]) {
        m += 1;
    }
    if m == name.len() {
        return true;
    }
    match name[m] {
        b'?' | b'!' => ty == Id::Local && m + 1 == name.len(),
        b'=' => ty == Id::Local && m + 1 == name.len(),
        _ => false,
    }
}

/// `is_special_global_name` on the name after `$`.
fn special_global_name(rest: &[u8]) -> bool {
    let Some(&first) = rest.first() else {
        return false;
    };
    if b"~*$?!@/\\;,.=:<>\"&`'+0".contains(&first) {
        return rest.len() == 1;
    }
    if first == b'-' {
        let Some(&next) = rest.get(1) else {
            return false;
        };
        if next == b'_' || next.is_ascii_alphanumeric() {
            return rest.len() == 2;
        }
        if !next.is_ascii() {
            let len = std::str::from_utf8(&rest[1..])
                .ok()
                .and_then(|s| s.chars().next())
                .map_or(1, char::len_utf8);
            return rest.len() == 1 + len;
        }
        return rest.len() == 1;
    }
    first.is_ascii_digit() && rest.iter().all(u8::is_ascii_digit)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbols_inspect_as_ruby() {
        let bare = [
            "a?", "A=", "@a", "@@a", "$a", "$1", "$-w", "$~", "[]=", "!", "a=", "+@", "<=>", "===",
            "A?", "_", "!=", "!~", "=~", "**", "<<", ">=", "[]", "`", "a_1",
        ];
        for s in bare {
            assert!(symname_type(s.as_bytes()), "{s}");
        }
        let quoted = [
            "a b", "a?=", "@1", "!a", "=", "@a=", "$a=", "9a", "a-b", "&&", "=>", "$-", "$12a",
            "a!=", "[]?", "", "$-ab", "@", "@@", "$", "a\nb", "@a?",
        ];
        for s in quoted {
            assert!(!symname_type(s.as_bytes()), "{s}");
        }
        assert_eq!(sym_inspect(b"a-b", ValueEncoding::Utf8), b":\"a-b\"");
        assert_eq!(sym_inspect(b"a?", ValueEncoding::Utf8), b":a?");
    }

    #[test]
    fn strings_inspect_as_ruby() {
        assert_eq!(utf8_inspect(b"\x7f", false), "\"\\u007F\"");
        assert_eq!(utf8_inspect(b"\xff\xfea", false), "\"\\xFF\\xFEa\"");
        assert_eq!(utf8_inspect(b"\x1b\x00", false), "\"\\e\\u0000\"");
        assert_eq!(
            utf8_inspect("\u{e9}#{".as_bytes(), false),
            "\"\\u00E9\\#{\""
        );
        assert_eq!(binary_inspect(b"\xe9a"), "\"\\xE9a\"");
    }
}
