//! `Unicode::DisplayWidth.of` from unicode-display_width 3.3.0, which the
//! clang-style formatters use to draw the caret line.
//!
//! Default options: ambiguous characters are 1 column wide, no overwrites,
//! and emoji sequences as `EmojiSupport.recommended` picks for the
//! environment (`CI` set: `:rgi`; iTerm, Apple Terminal, WezTerm, kitty,
//! foot, contour, Windows Terminal: their modes; any other terminal:
//! `:none`). `ruby/gen_emoji_width.rb` generates the emoji tables; `:rgi`
//! is checked against the gem by `rgi_cases_match_the_gem`.

#[path = "display_width_table.rs"]
mod table;

#[path = "emoji_table.rs"]
mod emoji_table;

use std::sync::OnceLock;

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

/// `EmojiSupport.recommended`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EmojiMode {
    None,
    Rgi,
    RgiAt,
    All,
    AllNoVs16,
    Vs16,
}

fn emoji_mode() -> EmojiMode {
    static MODE: OnceLock<EmojiMode> = OnceLock::new();
    *MODE.get_or_init(|| {
        let var = |k: &str| std::env::var_os(k).map(|v| v.to_string_lossy().into_owned());
        if var("CI").is_some() {
            return EmojiMode::Rgi;
        }
        match var("TERM_PROGRAM").as_deref() {
            Some("iTerm.app") => return EmojiMode::All,
            Some("Apple_Terminal") => return EmojiMode::RgiAt,
            Some("WezTerm") => return EmojiMode::AllNoVs16,
            _ => {}
        }
        match var("TERM").as_deref() {
            Some("contour" | "foot") => return EmojiMode::All,
            Some(t) if t.contains("kitty") => return EmojiMode::Vs16,
            _ => {}
        }
        if var("WT_SESSION").is_some() {
            return EmojiMode::Vs16;
        }
        EmojiMode::None
    })
}

/// Display width of a UTF-8 string.
pub fn of(s: &str) -> usize {
    of_mode(s, emoji_mode())
}

fn of_mode(s: &str, mode: EmojiMode) -> usize {
    let cps: Vec<u32> = s.chars().map(|c| c as u32).collect();
    let w: i64 = if mode == EmojiMode::None || !cps.iter().any(|&c| c >= 0x300) {
        cps.iter().map(|&c| codepoint_width(c)).sum()
    } else {
        emoji_width(&cps, mode)
    };
    w.max(0) as usize
}

const ZWJ: u32 = 0x200D;
const VS16: u32 = 0xFE0F;
const KEYCAP: u32 = 0x20E3;

fn in_ranges(t: &[(u32, u32)], cp: u32) -> bool {
    t.binary_search_by(|&(lo, hi)| {
        if hi < cp {
            std::cmp::Ordering::Less
        } else if lo > cp {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    })
    .is_ok()
}

fn is_modifier(cp: u32) -> bool {
    (0x1F3FB..=0x1F3FF).contains(&cp)
}

fn is_keycap_base(cp: u32) -> bool {
    cp == '#' as u32 || cp == '*' as u32 || (0x30..=0x39).contains(&cp)
}

/// Which alternative of the gem's candidate regexes matched.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `.[mod VS16]?(ZWJ .[mod VS16]?)+`
    Zwj,
    /// `.[mod]`
    Modified,
    /// `[#*0-9] VS16 U+20E3`
    Keycap,
    /// text-presentation character (not a keycap base) + VS16
    Vs16,
}

/// The candidate at `i` for `REGEX_EMOJI_ALL_SEQUENCES` (`seqs`) and/or
/// `REGEX_EMOJI_VS16` (`vs16`), alternatives in the gem's order. `.` does
/// not match a newline.
fn candidate(s: &[u32], i: usize, seqs: bool, vs16: bool) -> Option<(usize, Kind)> {
    let dot = |j: usize| j < s.len() && s[j] != '\n' as u32;
    if !dot(i) {
        return None;
    }
    if seqs {
        let mut j = i + 1;
        if j < s.len() && (is_modifier(s[j]) || s[j] == VS16) {
            j += 1;
        }
        let mut groups = 0;
        while j < s.len() && s[j] == ZWJ && dot(j + 1) {
            j += 2;
            if j < s.len() && (is_modifier(s[j]) || s[j] == VS16) {
                j += 1;
            }
            groups += 1;
        }
        if groups > 0 {
            return Some((j, Kind::Zwj));
        }
        if i + 1 < s.len() && is_modifier(s[i + 1]) {
            return Some((i + 2, Kind::Modified));
        }
    }
    if is_keycap_base(s[i]) && s.get(i + 1) == Some(&VS16) && s.get(i + 2) == Some(&KEYCAP) {
        return Some((i + 3, Kind::Keycap));
    }
    if vs16
        && !is_keycap_base(s[i])
        && in_ranges(&emoji_table::TEXT_PRESENTATION, s[i])
        && s.get(i + 1) == Some(&VS16)
    {
        return Some((i + 2, Kind::Vs16));
    }
    None
}

/// `candidate == candidate[Unicode::Emoji::REGEX_INCLUDE_MQE_UQE]`.
fn rgi(c: &[u32], kind: Kind) -> bool {
    match kind {
        Kind::Keycap | Kind::Vs16 => true,
        Kind::Modified => in_ranges(&emoji_table::MODIFIER_BASES, c[0]),
        Kind::Zwj => emoji_table::ZWJ_SEQUENCES
            .binary_search_by(|seq| (*seq).cmp(c))
            .is_ok(),
    }
}

/// `DisplayWidth.emoji_width` plus the per-code-point width of the rest.
fn emoji_width(s: &[u32], mode: EmojiMode) -> i64 {
    let (seqs, vs16) = match mode {
        EmojiMode::AllNoVs16 => (true, false),
        EmojiMode::Vs16 => (false, true),
        _ => (true, true),
    };
    let mut w: i64 = 0;
    let mut i = 0;
    while i < s.len() {
        let Some((end, kind)) = candidate(s, i, seqs, vs16) else {
            w += codepoint_width(s[i]);
            i += 1;
            continue;
        };
        let c = &s[i..end];
        match mode {
            EmojiMode::Rgi | EmojiMode::RgiAt => {
                let strict = mode == EmojiMode::RgiAt;
                if rgi(c, kind) {
                    w += if strict { codepoint_width(c[0]) } else { 2 };
                } else if strict {
                    w += c.iter().map(|&cp| codepoint_width(cp)).sum::<i64>();
                } else {
                    // Every VS16 sequence inside is 2 wide; the rest counts
                    // code point by code point.
                    let mut k = 0;
                    while k < c.len() {
                        match candidate(c, k, false, true) {
                            Some((e, _)) => {
                                w += 2;
                                k = e;
                            }
                            None => {
                                w += codepoint_width(c[k]);
                                k += 1;
                            }
                        }
                    }
                }
            }
            _ => w += 2,
        }
        i = end;
    }
    w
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
    use super::{EmojiMode, of, of_bytes, of_mode};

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

    #[test]
    fn emoji_modes() {
        let heart = "\u{2764}\u{FE0F}";
        assert_eq!(of_mode(heart, EmojiMode::None), 1);
        assert_eq!(of_mode(heart, EmojiMode::Rgi), 2);
        assert_eq!(of_mode(&format!("\"a {heart} b\""), EmojiMode::Rgi), 8);
        // Family (ZWJ sequence), thumbs up with skin tone, keycap.
        let family = "\u{1F468}\u{200D}\u{1F469}\u{200D}\u{1F467}";
        assert_eq!(of_mode(family, EmojiMode::None), 6);
        assert_eq!(of_mode(family, EmojiMode::Rgi), 2);
        assert_eq!(of_mode("\u{1F44D}\u{1F3FD}", EmojiMode::Rgi), 2);
        assert_eq!(of_mode("1\u{FE0F}\u{20E3}", EmojiMode::Rgi), 2);
        // Not RGI: a letter joined to an emoji.
        assert_eq!(of_mode("a\u{200D}\u{1F600}", EmojiMode::Rgi), 3);
        assert_eq!(of_mode("a\u{200D}\u{1F600}", EmojiMode::All), 2);
    }

    /// `DISPLAY_WIDTH_CASES=file`: lines of `hex code points;width` from
    /// `Unicode::DisplayWidth.of` with `CI` set.
    #[test]
    #[ignore]
    fn rgi_cases_match_the_gem() {
        let path = std::env::var("DISPLAY_WIDTH_CASES").expect("DISPLAY_WIDTH_CASES");
        let text = std::fs::read_to_string(path).unwrap();
        let mut bad = 0;
        for line in text.lines() {
            let (cps, w) = line.split_once(';').unwrap();
            let s: String = cps
                .split(' ')
                .map(|h| char::from_u32(u32::from_str_radix(h, 16).unwrap()).unwrap())
                .collect();
            let got = of_mode(&s, EmojiMode::Rgi);
            if got.to_string() != w {
                bad += 1;
                if bad < 20 {
                    eprintln!("{cps}: gem {w}, got {got}");
                }
            }
        }
        assert_eq!(bad, 0);
    }
}
