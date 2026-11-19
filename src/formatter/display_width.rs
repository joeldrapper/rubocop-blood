//! `Unicode::DisplayWidth.of` from unicode-display_width 3.3.0, which the
//! clang-style formatters use to draw the caret line.
//!
//! Default options: ambiguous characters are 1 column wide, no overwrites.
//! The gem's emoji sequence handling depends on the terminal it detects
//! (`EmojiSupport.recommended`: `CI` set, iTerm, Apple Terminal, WezTerm,
//! kitty, foot, contour, Windows Terminal); only its `:none` mode (any other
//! terminal) is modelled, so caret lines under emoji ZWJ, modifier, keycap
//! and VS16 sequences can differ from upstream's in those environments.

#[path = "display_width_table.rs"]
mod table;

/// Width of one code point (control characters can be 0 or -1).
fn codepoint_width(cp: u32) -> i64 {
    // The gem's fast path: everything from 0x10 up to the first ambiguous
    // code point (U+0300) is 1 wide.
    if (0x10..0x300).contains(&cp) {
        return 1;
    }
    match table::WIDTHS.binary_search_by(|&(lo, hi, _)| {
        if hi < cp {
            std::cmp::Ordering::Less
        } else if lo > cp {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    }) {
        Ok(i) => table::WIDTHS[i].2 as i64,
        Err(_) => 1,
    }
}

/// Display width of a UTF-8 string.
pub fn of(s: &str) -> usize {
    let w: i64 = s.chars().map(|c| codepoint_width(c as u32)).sum();
    w.max(0) as usize
}

/// Display width of a binary (ASCII-8BIT) string: the gem reads it as UTF-8
/// when it is valid UTF-8, else converts it with every byte >= 0x80
/// replaced by U+FFFD (width 1).
pub fn of_bytes(b: &[u8]) -> usize {
    if let Ok(s) = std::str::from_utf8(b) {
        return of(s);
    }
    let w: i64 = b
        .iter()
        .map(|&b| {
            if b < 0x80 {
                codepoint_width(b as u32)
            } else {
                1
            }
        })
        .sum();
    w.max(0) as usize
}

#[cfg(test)]
mod tests {
    use super::{of, of_bytes};

    #[test]
    fn widths() {
        assert_eq!(of("abc"), 3);
        assert_eq!(of("\t"), 1);
        assert_eq!(of("a\u{8}"), 0); // backspace is -1
        assert_eq!(of("\u{8}"), 0);
        assert_eq!(of("日本"), 4);
        assert_eq!(of("e\u{301}"), 1);
        assert_eq!(of("\u{FEFF}x"), 1);
        assert_eq!(of("ｱｲ"), 2);
        assert_eq!(of("😀"), 2);
        assert_eq!(of_bytes(b"\xC3\xA9\xFF"), 3);
        assert_eq!(of_bytes("日本".as_bytes()), 4);
    }
}
