//! Source encodings, the way Parser's `Source::Buffer` handles them.
//!
//! `Parser::Source::Buffer#source=` looks for a UTF-8 BOM or a magic encoding
//! comment (`recognize_encoding`), re-encodes the file to UTF-8 with Ruby's
//! `String#encode` and rejects it if that fails or the result is not valid.
//! Positions are then character offsets into the UTF-8 text. Without a BOM or
//! magic comment the bytes are taken as UTF-8; `binary` (ASCII-8BIT) keeps the
//! bytes, so positions count bytes.
//!
//! The tables in `encodings_table.rs` and `tables/` are generated from Ruby's
//! own transcoders by `ruby/gen_encoding_tables.rb`.
//!
//! Not modelled (upstream behaviour differs, all very rare in Ruby sources):
//! - UTF8-MAC, CESU-8 and the UTF8 carrier variants are treated as UTF-8
//!   (upstream's `encode` composes UTF8-MAC sequences, changing columns).
//! - Multi-byte encodings other than Shift_JIS, Windows-31J and EUC-JP
//!   (Big5, GBK, GB18030, EUC-KR, CP949, ...) and the ASCII-incompatible
//!   ones (UTF-16/32, ISO-2022-JP, ...) are `Unsupported`: characters are
//!   approximated as one byte below 0x80 and two bytes from 0x80, never an
//!   error, and their lines are shown lossily.

use std::sync::OnceLock;

#[path = "encodings_table.rs"]
mod table;

/// How an encoding is handled.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Utf8,
    /// ASCII-8BIT: positions count bytes, lines are shown as raw bytes.
    Binary,
    /// Index into `table::SINGLE_BYTE`.
    SingleByte(usize),
    /// Index into `table::MULTI_BYTE`.
    MultiByte(usize),
    /// Ruby has no converter to UTF-8: fine while the file is ASCII-only.
    NoConverter,
    Unsupported,
}

/// An encoding Ruby knows, by canonical name (`Encoding#name`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Encoding {
    pub name: &'static str,
    pub(super) kind: Kind,
}

impl Encoding {
    pub const BINARY: Encoding = Encoding {
        name: "ASCII-8BIT",
        kind: Kind::Binary,
    };

    pub const UTF_8: Encoding = Encoding {
        name: "UTF-8",
        kind: Kind::Utf8,
    };

    /// `Encoding.find(name)`. `Err` carries Ruby's ArgumentError message.
    /// `Ok(None)` is `internal`, which Ruby resolves to nil (no default
    /// internal encoding), so Parser behaves as if there were no comment.
    pub fn find(name: &str) -> Result<Option<Encoding>, String> {
        let lower = name.to_ascii_lowercase();
        let canonical = match lower.as_str() {
            "internal" => return Ok(None),
            "external" | "locale" | "filesystem" => locale_charmap(),
            _ => match table::NAMES.binary_search_by(|(alias, _)| (*alias).cmp(lower.as_str())) {
                Ok(i) => table::NAMES[i].1,
                Err(_) => return Err(format!("unknown encoding name - {name}")),
            },
        };
        let (name, kind) = table::ENCODINGS
            .iter()
            .find(|(n, _)| *n == canonical)
            .copied()
            .expect("every alias resolves to a listed encoding");
        Ok(Some(Encoding { name, kind }))
    }

    pub fn is_binary(&self) -> bool {
        self.kind == Kind::Binary
    }

    /// Whether native code transcodes this encoding to UTF-8 the way Ruby
    /// does (a single- or multi-byte table), so `decode_bytes` is exact.
    pub fn transcodes(&self) -> bool {
        matches!(self.kind, Kind::SingleByte(_) | Kind::MultiByte(_))
    }
}

/// Ruby's locale charmap: UTF-8 when the locale says so, else US-ASCII (the
/// C/POSIX locale's ANSI_X3.4-1968).
fn locale_charmap() -> &'static str {
    let locale = ["LC_ALL", "LC_CTYPE", "LANG"]
        .iter()
        .filter_map(|k| std::env::var(k).ok())
        .find(|v| !v.is_empty())
        .unwrap_or_default()
        .to_ascii_lowercase();
    if locale.contains("utf-8") || locale.contains("utf8") {
        "UTF-8"
    } else {
        "US-ASCII"
    }
}

/// `Parser::Source::Buffer.recognize_encoding`: the encoding named by a BOM
/// or a magic comment on the first line (the second after a shebang).
///
/// Upstream quirks reproduced: the comment must start the line with `#`;
/// the second line only counts when it ends with a newline; `ENCODING_RE`
/// needs whitespace or `#` before `coding`, so Vim's `fileencoding=` is
/// not recognised; the match is case-sensitive.
pub fn recognize_encoding(src: &[u8]) -> Result<Option<Encoding>, String> {
    if src.is_empty() {
        return Ok(None);
    }
    let first_end = src.iter().position(|&b| b == b'\n');
    let first_line = &src[..first_end.unwrap_or(src.len())];
    let second_line = first_end.and_then(|e| {
        let rest = &src[e + 1..];
        rest.iter().position(|&b| b == b'\n').map(|n| &rest[..=n])
    });
    if first_line.starts_with(b"\xEF\xBB\xBF") {
        return Ok(Some(Encoding::UTF_8));
    }
    let encoding_line = if first_line.starts_with(b"#!") {
        second_line
    } else {
        Some(first_line)
    };
    let Some(line) = encoding_line else {
        return Ok(None);
    };
    if line.first() != Some(&b'#') {
        return Ok(None);
    }
    match match_encoding_re(line) {
        Some(name) => Encoding::find(std::str::from_utf8(name).expect("ASCII name")),
        None => Ok(None),
    }
}

/// `ENCODING_RE` from Parser::Source::Buffer, returning the name group:
///
/// ```text
/// /[\s#](en)?coding\s*[:=]\s*((utf8-mac)|([A-Za-z0-9_-]+?)(-unix|-dos|-mac)|([A-Za-z0-9_-]+))/
/// ```
fn match_encoding_re(line: &[u8]) -> Option<&[u8]> {
    let is_space = |b: u8| matches!(b, b' ' | b'\t' | b'\n' | b'\x0B' | b'\x0C' | b'\r');
    let is_name = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'-';
    for i in 0..line.len() {
        if !(is_space(line[i]) || line[i] == b'#') {
            continue;
        }
        let rest = &line[i + 1..];
        let rest = if rest.starts_with(b"encoding") {
            &rest[8..]
        } else if rest.starts_with(b"coding") {
            &rest[6..]
        } else {
            continue;
        };
        let mut p = rest.iter().take_while(|&&b| is_space(b)).count();
        if !matches!(rest.get(p), Some(b':' | b'=')) {
            continue;
        }
        p += 1;
        p += rest[p..].iter().take_while(|&&b| is_space(b)).count();
        let name = &rest[p..];
        if name.starts_with(b"utf8-mac") {
            return Some(&name[..8]);
        }
        let mut k = 1;
        while k <= name.len() && is_name(name[k - 1]) {
            let after = &name[k..];
            if after.starts_with(b"-unix")
                || after.starts_with(b"-dos")
                || after.starts_with(b"-mac")
            {
                return Some(&name[..k]);
            }
            k += 1;
        }
        let n = name.iter().take_while(|&&b| is_name(b)).count();
        if n > 0 {
            return Some(&name[..n]);
        }
    }
    None
}

/// One character of the source at a byte position.
pub(super) enum Char {
    /// `len` bytes decoding to `cp` (None: not convertible to UTF-8).
    Ok { len: usize, cp: Option<u32> },
    /// Not a valid character; `prefix` bytes form the longest valid start.
    Invalid { prefix: usize },
    /// The file ends inside a character.
    Incomplete,
}

impl Encoding {
    /// `bytes` in this (single or multi-byte, transcoding) encoding as UTF-8,
    /// as Parser's buffer re-encodes the source; `None` where a byte
    /// sequence is invalid or has no UTF-8 equivalent.
    pub fn to_utf8(&self, bytes: &[u8]) -> Option<Vec<u8>> {
        let mut out = Vec::with_capacity(bytes.len() * 2);
        let mut i = 0;
        while i < bytes.len() {
            match self.char_at(bytes, i) {
                Char::Ok { len, cp: Some(cp) } => {
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(char::from_u32(cp)?.encode_utf8(&mut buf).as_bytes());
                    i += len;
                }
                _ => return None,
            }
        }
        Some(out)
    }

    /// Decodes the character at `src[i]` (a byte >= 0x80 for the single and
    /// multi-byte kinds; ASCII is always itself).
    pub(super) fn char_at(&self, src: &[u8], i: usize) -> Char {
        let b = src[i];
        if b < 0x80 {
            return Char::Ok {
                len: 1,
                cp: Some(b as u32),
            };
        }
        match self.kind {
            Kind::Utf8 => match utf8_len(&src[i..]) {
                Some(len) => {
                    let s = std::str::from_utf8(&src[i..i + len]).expect("checked");
                    Char::Ok {
                        len,
                        cp: s.chars().next().map(|c| c as u32),
                    }
                }
                None => Char::Invalid { prefix: 0 },
            },
            Kind::Binary => Char::Ok { len: 1, cp: None },
            Kind::SingleByte(t) => match table::SINGLE_BYTE[t][(b - 0x80) as usize] {
                u32::MAX => Char::Invalid { prefix: 0 },
                0 => Char::Ok { len: 1, cp: None },
                cp => Char::Ok {
                    len: 1,
                    cp: Some(cp),
                },
            },
            Kind::MultiByte(t) => multi_char_at(t, src, i),
            Kind::NoConverter => Char::Ok { len: 1, cp: None },
            Kind::Unsupported => Char::Ok {
                len: if i + 1 < src.len() { 2 } else { 1 },
                cp: None,
            },
        }
    }

    /// How `String#encode(UTF-8)` fails on this source, if it does: the
    /// message of Ruby's exception. Parser raises it from `Buffer#source=`
    /// and RuboCop reports it as `Lint/Syntax`.
    pub(super) fn conversion_error(&self, src: &[u8]) -> Option<String> {
        match self.kind {
            // UTF-8 to UTF-8 is a no-op; Parser then checks validity.
            Kind::Utf8 => std::str::from_utf8(src)
                .is_err()
                .then(|| "invalid byte sequence in UTF-8".to_string()),
            Kind::Binary | Kind::Unsupported => None,
            // String#encode returns ASCII-only strings as they are.
            _ if src.is_ascii() => None,
            Kind::NoConverter => Some(format!("code converter not found ({} to UTF-8)", self.name)),
            Kind::SingleByte(_) | Kind::MultiByte(_) => {
                let mut i = 0;
                while i < src.len() {
                    match self.char_at(src, i) {
                        Char::Ok { len, cp: Some(_) } => i += len,
                        Char::Ok { len, cp: None } => {
                            let quoted = format!("\"{}\"", hex(&src[i..i + len]));
                            let template = table::UNDEFINED_CONVERSION
                                .iter()
                                .find(|(n, _)| *n == self.name)
                                .map_or("{} from ENC to UTF-8", |(_, t)| t);
                            return Some(template.replace("{}", &quoted));
                        }
                        Char::Invalid { prefix } => {
                            let prefix = prefix.max(1);
                            return Some(match src.get(i + prefix) {
                                Some(&next) if prefix > 1 || self.is_lead(src[i]) => format!(
                                    "\"{}\" followed by \"{}\" on {}",
                                    hex(&src[i..i + prefix]),
                                    inspect_byte(next),
                                    self.name
                                ),
                                _ => format!("\"{}\" on {}", hex(&src[i..i + prefix]), self.name),
                            });
                        }
                        Char::Incomplete => {
                            return Some(format!(
                                "incomplete \"{}\" on {}",
                                hex(&src[i..]),
                                self.name
                            ));
                        }
                    }
                }
                None
            }
        }
    }

    fn is_lead(&self, b: u8) -> bool {
        matches!(self.kind, Kind::MultiByte(t) if lead_lengths(t)[b as usize] > 1)
    }
}

/// Length of the valid UTF-8 character at the start of `s`, if there is one.
fn utf8_len(s: &[u8]) -> Option<usize> {
    let len = match s[0] {
        0x00..=0x7F => 1,
        0xC2..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF4 => 4,
        _ => return None,
    };
    (s.len() >= len && std::str::from_utf8(&s[..len]).is_ok()).then_some(len)
}

/// Record `i` of a multi-byte table: (packed sequence, code point).
fn record(t: &[u8], i: usize) -> (u32, u32) {
    let r = &t[i * 8..i * 8 + 8];
    (
        u32::from_le_bytes([r[0], r[1], r[2], r[3]]),
        u32::from_le_bytes([r[4], r[5], r[6], r[7]]),
    )
}

fn lookup(t: &[u8], seq: u32) -> Option<u32> {
    let (mut lo, mut hi) = (0, t.len() / 8);
    while lo < hi {
        let mid = (lo + hi) / 2;
        let (s, cp) = record(t, mid);
        match s.cmp(&seq) {
            std::cmp::Ordering::Equal => return Some(cp),
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid,
        }
    }
    None
}

/// Whether any sequence in the table lies in `lo..=hi`.
fn any_in(t: &[u8], lo: u32, hi: u32) -> bool {
    let n = t.len() / 8;
    let (mut a, mut b) = (0, n);
    while a < b {
        let mid = (a + b) / 2;
        if record(t, mid).0 < lo {
            a = mid + 1;
        } else {
            b = mid;
        }
    }
    a < n && record(t, a).0 <= hi
}

/// Character length by lead byte (0: not a valid lead) for multi-byte table `t`.
fn lead_lengths(t: usize) -> &'static [u8; 256] {
    static CACHE: [OnceLock<[u8; 256]>; 3] = [OnceLock::new(), OnceLock::new(), OnceLock::new()];
    CACHE[t].get_or_init(|| {
        let tab = table::MULTI_BYTE[t];
        let mut lens = [0u8; 256];
        for (b, len) in lens.iter_mut().enumerate() {
            let b = b as u32;
            *len = if b < 0x80 || lookup(tab, b).is_some() {
                1
            } else if any_in(tab, b << 8, (b << 8) | 0xFF) {
                2
            } else if any_in(tab, b << 16, (b << 16) | 0xFFFF) {
                3
            } else {
                0
            };
        }
        lens
    })
}

fn multi_char_at(t: usize, src: &[u8], i: usize) -> Char {
    let tab = table::MULTI_BYTE[t];
    let len = lead_lengths(t)[src[i] as usize] as usize;
    if len == 0 {
        return Char::Invalid { prefix: 0 };
    }
    if i + len > src.len() {
        return Char::Incomplete;
    }
    let seq = src[i..i + len]
        .iter()
        .fold(0u32, |a, &b| (a << 8) | b as u32);
    match lookup(tab, seq) {
        Some(cp) => Char::Ok {
            len,
            cp: (cp != 0).then_some(cp),
        },
        None => {
            let two = (src[i] as u32) << 8 | src[i + 1] as u32;
            let prefix = if len == 3 && any_in(tab, two << 8, (two << 8) | 0xFF) {
                2
            } else {
                1
            };
            Char::Invalid { prefix }
        }
    }
}

/// Bytes as `String#inspect` shows them in an error message: `\x81\x40`.
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("\\x{b:02X}")).collect()
}

/// One byte as `String#inspect` shows it, without the quotes.
fn inspect_byte(b: u8) -> String {
    match b {
        b'"' => "\\\"".into(),
        b'\\' => "\\\\".into(),
        b'\n' => "\\n".into(),
        b'\t' => "\\t".into(),
        b'\r' => "\\r".into(),
        0x0C => "\\f".into(),
        0x0B => "\\v".into(),
        0x08 => "\\b".into(),
        0x07 => "\\a".into(),
        0x1B => "\\e".into(),
        0x20..=0x7E => (b as char).to_string(),
        _ => format!("\\x{b:02X}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(src: &[u8]) -> Option<&'static str> {
        recognize_encoding(src).unwrap().map(|e| e.name)
    }

    #[test]
    fn magic_comments() {
        assert_eq!(name(b"# encoding: utf-8\n"), Some("UTF-8"));
        assert_eq!(name(b"# -*- coding: Shift_JIS -*-\n"), Some("Shift_JIS"));
        assert_eq!(name(b"#coding=euc-jp\n"), Some("EUC-JP"));
        assert_eq!(name(b"# encoding: utf-8-unix\n"), Some("UTF-8"));
        assert_eq!(name(b"# coding: utf8-mac\n"), Some("UTF8-MAC"));
        assert_eq!(name(b"# encoding: binary\n"), Some("ASCII-8BIT"));
        assert_eq!(name(b"# encoding: sjis\n"), Some("Windows-31J"));
        assert_eq!(
            name(b"#!/usr/bin/ruby\n# encoding: iso-8859-15\nx"),
            Some("ISO-8859-15")
        );
        assert_eq!(
            name(b"\xEF\xBB\xBF# encoding: iso-8859-15\n"),
            Some("UTF-8")
        );
        // The second line needs its newline.
        assert_eq!(name(b"#!/usr/bin/ruby\n# encoding: iso-8859-15"), None);
        // Vim's form has no whitespace before "encoding".
        assert_eq!(name(b"# vim: fileencoding=euc-jp\n"), None);
        assert_eq!(name(b"# vim: set fileencoding=euc-jp :\n"), None);
        assert_eq!(name(b"x = 1 # encoding: euc-jp\n"), None);
        assert_eq!(name(b"# Encoding: euc-jp\n"), None);
        assert_eq!(name(b"\n# encoding: euc-jp\n"), None);
        assert_eq!(
            recognize_encoding(b"# encoding: nope\n").unwrap_err(),
            "unknown encoding name - nope"
        );
        assert_eq!(
            recognize_encoding(b"# encoding: latin1\n").unwrap_err(),
            "unknown encoding name - latin1"
        );
    }

    #[test]
    fn conversion_errors() {
        let err =
            |enc: &str, src: &[u8]| Encoding::find(enc).unwrap().unwrap().conversion_error(src);
        assert_eq!(
            err("shift_jis", b"x = \"\x81\x20\"\n").as_deref(),
            Some("\"\\x81\" followed by \" \" on Shift_JIS")
        );
        assert_eq!(
            err("shift_jis", b"x = 1 \x81").as_deref(),
            Some("incomplete \"\\x81\" on Shift_JIS")
        );
        assert_eq!(
            err("windows-1252", b"x = \"\x81\"\n").as_deref(),
            Some("\"\\x81\" to UTF-8 in conversion from Windows-1252 to UTF-8")
        );
        assert_eq!(
            err("us-ascii", b"x = \"\xC3\xA9\"\n").as_deref(),
            Some("\"\\xC3\" on US-ASCII")
        );
        assert_eq!(
            err("euc-jp", b"x = \"\xA1\"\n").as_deref(),
            Some("\"\\xA1\" followed by \"\\\"\" on EUC-JP")
        );
        assert_eq!(
            err("utf-8", b"\xff").as_deref(),
            Some("invalid byte sequence in UTF-8")
        );
        assert_eq!(
            err("IBM864", b"\xff").as_deref(),
            Some("code converter not found (IBM864 to UTF-8)")
        );
        assert_eq!(err("IBM864", b"x = 1"), None);
        // 日本 in Shift_JIS.
        assert_eq!(err("shift_jis", &[0x93, 0xFA, 0x96, 0x7B]), None);
    }
}
