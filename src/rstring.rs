//! Byte strings in Rust `String`s, and the bits of Ruby's string semantics
//! that decide what upstream prints for them.
//!
//! # Raw bytes as text
//!
//! Some text upstream handles is not valid UTF-8: an argument with invalid
//! bytes, or an offense message that quotes a `# encoding: binary` source.
//! Such text is kept in a `String` by spelling each byte that is not part of
//! valid UTF-8 as the private-use character `RAW_BYTE_BASE + byte`
//! ([`spell`]); [`unspell`] turns it back into the bytes where they are
//! written out.
//!
//! A genuine U+F700..U+F7FF in the input (private-use characters, used
//! by icon fonts, so real sources do contain them) would read back as one
//! byte. [`spell`] therefore spells the three bytes of such a character as
//! raw bytes too, which reads back as the same three bytes. Text that is
//! spelled must come entirely from [`spell`] (and ASCII), and only text
//! known to be spelled is unspelled: an offense message is spelled only
//! when its [`State`] is set (see `Offense::message_state`), so plain
//! messages, which quote sources with whatever characters they hold, are
//! never unspelled.
//!
//! # Ruby string states
//!
//! Whether upstream prints a message or raises depends on the Ruby string's
//! encoding and on its cached coderange, which is not always right: MRI's
//! `format` (and `String#%`) of a binary string with non-ASCII bytes into an
//! ASCII format returns an `ASCII-8BIT` string flagged 7-bit
//! (`ascii_only?` is true). [`RStr`] models the few operations formatters
//! and `MessageAnnotator` apply, with the outcomes measured on Ruby 3.3.6
//! (see the tests).

use std::borrow::Cow;
use std::path::PathBuf;

/// First of the 256 private-use characters that stand for raw bytes.
pub const RAW_BYTE_BASE: u32 = 0xF700;

/// `bytes` as text: valid UTF-8 as is, except that each byte that is not
/// part of valid UTF-8, and each byte of a character in U+F700..U+F7FF, is
/// the character `RAW_BYTE_BASE + byte`. Lossless: [`unspell`] gives the
/// bytes back.
pub fn spell(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len());
    spell_into(&mut out, bytes);
    out
}

/// [`spell`], appending to `out`.
pub fn spell_into(out: &mut String, bytes: &[u8]) {
    for chunk in bytes.utf8_chunks() {
        let valid = chunk.valid();
        let mut start = 0;
        for (i, c) in valid.char_indices() {
            if is_raw(c) {
                out.push_str(&valid[start..i]);
                for &b in c.encode_utf8(&mut [0; 4]).as_bytes() {
                    out.push(raw_char(b));
                }
                start = i + c.len_utf8();
            }
        }
        out.push_str(&valid[start..]);
        for &b in chunk.invalid() {
            out.push(raw_char(b));
        }
    }
}

fn raw_char(b: u8) -> char {
    char::from_u32(RAW_BYTE_BASE + b as u32).unwrap()
}

fn is_raw(c: char) -> bool {
    (RAW_BYTE_BASE..=RAW_BYTE_BASE + 0xFF).contains(&(c as u32))
}

/// The bytes a [`spell`]ed text stands for.
pub fn unspell(s: &str) -> Cow<'_, [u8]> {
    if !s.chars().any(is_raw) {
        return Cow::Borrowed(s.as_bytes());
    }
    let mut bytes = Vec::with_capacity(s.len());
    for c in s.chars() {
        if is_raw(c) {
            bytes.push((c as u32 - RAW_BYTE_BASE) as u8);
        } else {
            bytes.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
        }
    }
    Cow::Owned(bytes)
}

/// A command-line argument or path as text: valid UTF-8 as is, otherwise
/// with each byte that is not part of valid UTF-8 spelled as
/// `RAW_BYTE_BASE + byte` (lossless on Unix, unlike `to_string_lossy`).
///
/// Unlike [`spell`], a valid character in U+F700..U+F7FF stays as it is,
/// so a valid name reads exactly as the UTF-8 string upstream holds and
/// meets configuration strings (`Exclude`, `inherit_from`, ...) as is.
/// Only bytes 0x80..0xFF can be invalid, so a spelling uses U+F780..U+F7FF;
/// [`os_path`] reads those back as bytes, and falls back to the text itself
/// for the rare valid name that holds such a character.
pub fn os_text(a: &std::ffi::OsStr) -> String {
    if let Some(s) = a.to_str() {
        return s.to_owned();
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let mut out = String::with_capacity(a.len());
        for chunk in a.as_bytes().utf8_chunks() {
            out.push_str(chunk.valid());
            for &b in chunk.invalid() {
                out.push(raw_char(b));
            }
        }
        out
    }
    #[cfg(not(unix))]
    {
        a.to_string_lossy().into_owned()
    }
}

/// A character an [`os_text`] spelling may use for a raw byte.
pub fn is_path_raw_char(c: char) -> bool {
    is_path_raw(c)
}

fn is_path_raw(c: char) -> bool {
    (RAW_BYTE_BASE + 0x80..=RAW_BYTE_BASE + 0xFF).contains(&(c as u32))
}

/// The bytes an [`os_text`] spelling (or a substring of one) stands for.
pub fn path_bytes(s: &str) -> Cow<'_, [u8]> {
    if !s.chars().any(is_path_raw) {
        return Cow::Borrowed(s.as_bytes());
    }
    let mut bytes = Vec::with_capacity(s.len());
    for c in s.chars() {
        if is_path_raw(c) {
            bytes.push((c as u32 - RAW_BYTE_BASE) as u8);
        } else {
            bytes.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
        }
    }
    Cow::Owned(bytes)
}

/// Whether the [`os_text`] spelling `s` stands for bytes that are not
/// valid UTF-8: the bytes of the path [`fs_path`] finds, so an existing
/// valid name holding U+F780..U+F7FF is valid.
pub fn path_is_raw(s: &str) -> bool {
    if !s.chars().any(is_path_raw) {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        std::str::from_utf8(fs_path(s).as_os_str().as_bytes()).is_err()
    }
    #[cfg(not(unix))]
    {
        false
    }
}

/// The path an [`os_text`] spelling (or a substring of one) stands for.
pub fn os_path(s: &str) -> PathBuf {
    fs_path(s).into_owned()
}

/// [`os_path`], borrowing when `s` spells no raw bytes (as for every
/// valid UTF-8 path): for handing a spelled path to the filesystem. A
/// valid name may hold a character in U+F780..U+F7FF itself, so each
/// component that holds one is read as the bytes it would stand for when
/// those name something (below the components resolved so far), else as
/// its text when that does, else as the directory entry it spells (a name
/// holding both such a character and a raw byte). (When a directory holds both, say `x\u{F7FF}`
/// and `x\xFF`, the two read as one name and the raw-byte one is the one
/// found: a known limit of keeping valid names as their own text.)
pub fn fs_path(s: &str) -> Cow<'_, std::path::Path> {
    if !s.chars().any(is_path_raw) {
        return Cow::Borrowed(std::path::Path::new(s));
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        Cow::Owned(PathBuf::from(std::ffi::OsString::from_vec(resolve(s).0)))
    }
    #[cfg(not(unix))]
    {
        Cow::Borrowed(std::path::Path::new(s))
    }
}

/// [`fs_path`]'s bytes, and whether a component read as raw bytes names
/// something that exists (so `s` really spells a path that is not valid
/// UTF-8, rather than text that happens to hold U+F780..U+F7FF).
#[cfg(unix)]
fn resolve(s: &str) -> (Vec<u8>, bool) {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    let to_path = |b: Vec<u8>| PathBuf::from(std::ffi::OsString::from_vec(b));
    let mut out: Vec<u8> = Vec::with_capacity(s.len());
    let mut raw_found = false;
    for (i, part) in s.split('/').enumerate() {
        if i > 0 {
            out.push(b'/');
        }
        if !part.chars().any(is_path_raw) {
            out.extend_from_slice(part.as_bytes());
            continue;
        }
        let mut raw = out.clone();
        raw.extend_from_slice(&path_bytes(part));
        if to_path(raw.clone()).symlink_metadata().is_ok() {
            raw_found |= std::str::from_utf8(&path_bytes(part)).is_err();
            out = raw;
            continue;
        }
        let mut text = out.clone();
        text.extend_from_slice(part.as_bytes());
        if to_path(text.clone()).symlink_metadata().is_ok() {
            out = text;
            continue;
        }
        // A name mixing both (`x\u{F7FF}\xFE`): the entry that spells it.
        let dir = if out.is_empty() {
            b".".to_vec()
        } else {
            out.clone()
        };
        let found = std::fs::read_dir(to_path(dir)).ok().and_then(|entries| {
            entries
                .flatten()
                .map(|e| e.file_name())
                .find(|n| os_text(n) == part)
        });
        if let Some(name) = found {
            raw_found |= std::str::from_utf8(name.as_bytes()).is_err();
            out.extend_from_slice(name.as_bytes());
            continue;
        }
        out = raw;
    }
    (out, raw_found)
}

/// The bytes `s` stands for when it spells a path that is not valid UTF-8
/// (a component that exists only as raw bytes; later components, which
/// may not exist, such as a glob, read as [`fs_path`] reads them). `None`
/// for text, including text that holds U+F780..U+F7FF itself.
pub fn raw_path_bytes(s: &str) -> Option<Vec<u8>> {
    if !s.chars().any(is_path_raw) {
        return None;
    }
    #[cfg(unix)]
    {
        let (bytes, raw_found) = resolve(s);
        raw_found.then_some(bytes)
    }
    #[cfg(not(unix))]
    {
        None
    }
}

/// The bytes of the path [`fs_path`] finds for `s`: for printing a path
/// that exists (a valid name holding U+F780..U+F7FF prints as itself).
pub fn fs_bytes(s: &str) -> Vec<u8> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        fs_path(s).as_os_str().as_bytes().to_vec()
    }
    #[cfg(not(unix))]
    {
        s.as_bytes().to_vec()
    }
}

/// Compares two [`os_text`] spellings of paths by the bytes of the files
/// they name ([`fs_bytes`]; Ruby's bytewise `String#<=>`, as `Dir.glob` and
/// `Array#sort` order paths). For bare names in a directory, see
/// [`sorted_names`].
pub fn cmp_unspelled(a: &str, b: &str) -> std::cmp::Ordering {
    if !a.chars().chain(b.chars()).any(is_path_raw) {
        return a.cmp(b);
    }
    fs_bytes(a).cmp(&fs_bytes(b))
}

/// A directory's entry names, sorted bytewise (as `Dir.glob` lists them),
/// as [`os_text`] spellings.
pub fn sorted_names(mut names: Vec<std::ffi::OsString>) -> Vec<String> {
    names.sort();
    names.iter().map(|n| os_text(n)).collect()
}

/// A Ruby string encoding, of the two offense messages come in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Enc {
    Utf8,
    /// `ASCII-8BIT`.
    Binary,
}

impl Enc {
    /// `Encoding#to_s` on Ruby 3.3.
    pub fn name(self) -> &'static str {
        match self {
            Enc::Utf8 => "UTF-8",
            Enc::Binary => "ASCII-8BIT",
        }
    }
}

/// A Ruby coderange.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cr {
    SevenBit,
    Valid,
    Broken,
}

/// The Ruby side of a message that is not plain UTF-8 text: its encoding
/// and the coderange Ruby has cached for it (`None`: not computed yet, so
/// it is the true one).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct State {
    pub enc: Enc,
    pub cr: Option<Cr>,
}

impl State {
    /// A binary string built with `format`/`String#%` from a binary string:
    /// flagged 7-bit whatever its bytes.
    pub const FORMATTED_BINARY: State = State {
        enc: Enc::Binary,
        cr: Some(Cr::SevenBit),
    };
    /// A binary string whose coderange Ruby has right (interpolation,
    /// `+`, a slice of a binary source).
    pub const BINARY: State = State {
        enc: Enc::Binary,
        cr: None,
    };
}

/// An exception upstream raises (class and message), e.g. from a
/// formatter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RubyError {
    pub class: &'static str,
    pub message: String,
}

impl RubyError {
    pub fn invalid_byte_sequence(enc: Enc) -> RubyError {
        RubyError {
            class: "ArgumentError",
            message: format!("invalid byte sequence in {}", enc.name()),
        }
    }

    pub fn incompatible(a: Enc, b: Enc) -> RubyError {
        RubyError {
            class: "Encoding::CompatibilityError",
            message: format!(
                "incompatible character encodings: {} and {}",
                a.name(),
                b.name()
            ),
        }
    }

    /// As an `io::Error`, the way formatters report it (see
    /// [`RubyError::from_io`]).
    pub fn into_io(self) -> std::io::Error {
        std::io::Error::other(self)
    }

    /// The Ruby exception an `io::Error` carries, if it is one.
    pub fn from_io(e: &std::io::Error) -> Option<&RubyError> {
        e.get_ref()
            .and_then(|inner| inner.downcast_ref::<RubyError>())
    }
}

impl std::fmt::Display for RubyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for RubyError {}

/// A Ruby string: bytes, encoding and cached coderange.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RStr {
    pub bytes: Vec<u8>,
    pub enc: Enc,
    /// Ruby's cached coderange; `None` until something computes it, which
    /// then finds the true one.
    pub cached: Option<Cr>,
}

/// The true coderange of `bytes` in `enc`.
pub fn real_cr(bytes: &[u8], enc: Enc) -> Cr {
    if bytes.is_ascii() {
        Cr::SevenBit
    } else if enc == Enc::Binary || std::str::from_utf8(bytes).is_ok() {
        Cr::Valid
    } else {
        Cr::Broken
    }
}

impl RStr {
    /// A UTF-8 string (a literal, a path, a config value).
    pub fn utf8(bytes: impl Into<Vec<u8>>) -> RStr {
        RStr {
            bytes: bytes.into(),
            enc: Enc::Utf8,
            cached: None,
        }
    }

    pub fn new(bytes: impl Into<Vec<u8>>, state: State) -> RStr {
        RStr {
            bytes: bytes.into(),
            enc: state.enc,
            cached: state.cr,
        }
    }

    /// The state to keep with the bytes.
    pub fn state(&self) -> State {
        State {
            enc: self.enc,
            cr: self.cached,
        }
    }

    /// Whether this is plain UTF-8 text: valid, tagged UTF-8 (or ASCII
    /// only), with nothing cached that is wrong.
    pub fn is_plain(&self) -> bool {
        let real = real_cr(&self.bytes, self.enc);
        match self.enc {
            Enc::Utf8 => real != Cr::Broken && self.cached.is_none_or(|c| c == real),
            Enc::Binary => real == Cr::SevenBit,
        }
    }

    /// `rb_enc_str_coderange`: the cached coderange, or the true one.
    pub fn cr(&self) -> Cr {
        self.cached
            .unwrap_or_else(|| real_cr(&self.bytes, self.enc))
    }

    /// What a regexp match, `gsub` or `tr` checks first
    /// (`rb_reg_prepare_enc`, `tr_trans`): a UTF-8 string whose coderange
    /// is broken raises `ArgumentError`.
    pub fn check_regexp(&self) -> Result<(), RubyError> {
        if self.enc == Enc::Utf8 && self.cr() == Cr::Broken {
            return Err(RubyError::invalid_byte_sequence(self.enc));
        }
        Ok(())
    }

    /// `enc_compatible_latter(self, other)` (the encoding `self + other`
    /// gets, `None` when Ruby raises), for non-empty strings.
    pub fn compatible(&self, other: &RStr) -> Option<Enc> {
        compatible((self.enc, self.cr()), other)
    }

    /// `"#{a}#{b}..."` (`rb_str_concat_literals`, appending each part with
    /// `rb_str_buf_append`).
    pub fn interp(parts: &[&RStr]) -> Result<RStr, RubyError> {
        let Some(first) = parts.first() else {
            return Ok(RStr::utf8(Vec::new()));
        };
        // A new buffer with the first part's encoding and no coderange.
        let mut out = RStr {
            bytes: Vec::new(),
            enc: first.enc,
            cached: None,
        };
        for p in parts {
            out.buf_append(p)?;
        }
        Ok(out)
    }

    /// `rb_str_buf_append(self, other)`.
    fn buf_append(&mut self, other: &RStr) -> Result<(), RubyError> {
        let other_cr = other.cr();
        // Fast paths: a 7-bit string, or a valid one of the same encoding,
        // is appended as bytes, the coderange kept (or combined).
        if other_cr == Cr::SevenBit {
            self.bytes.extend_from_slice(&other.bytes);
            return Ok(());
        }
        if other_cr == Cr::Valid && self.enc == other.enc {
            self.bytes.extend_from_slice(&other.bytes);
            if let Some(c) = self.cached
                && c != Cr::Valid
            {
                self.cached = cr_and(Some(c), Some(other_cr));
            }
            return Ok(());
        }
        // `rb_enc_cr_str_buf_cat`.
        let mut str_cr = self.cached;
        if self.enc != other.enc && str_cr.is_none() {
            // The receiver's coderange is computed when either is not 7-bit.
            str_cr = Some(real_cr(&self.bytes, self.enc));
        }
        if self.enc != other.enc
            && str_cr != Some(Cr::SevenBit)
            && other_cr != Cr::SevenBit
            && !self.bytes.is_empty()
        {
            return Err(RubyError::incompatible(self.enc, other.enc));
        }
        let (enc, cr) = match str_cr {
            None => (self.enc, None),
            Some(Cr::SevenBit) => (other.enc, Some(other_cr)),
            Some(Cr::Valid) => (
                self.enc,
                Some(if other_cr == Cr::Broken {
                    Cr::Broken
                } else {
                    Cr::Valid
                }),
            ),
            Some(Cr::Broken) => (self.enc, None),
        };
        self.bytes.extend_from_slice(&other.bytes);
        self.enc = enc;
        self.cached = cr;
        Ok(())
    }

    /// `self + other` (`rb_str_plus`).
    pub fn plus(&self, other: &RStr) -> Result<RStr, RubyError> {
        let enc = if other.bytes.is_empty() {
            self.enc
        } else if self.bytes.is_empty() {
            if other.cr() == Cr::SevenBit {
                self.enc
            } else {
                other.enc
            }
        } else {
            self.compatible(other)
                .ok_or_else(|| RubyError::incompatible(self.enc, other.enc))?
        };
        let mut bytes = self.bytes.clone();
        bytes.extend_from_slice(&other.bytes);
        Ok(RStr {
            bytes,
            enc,
            cached: cr_and(Some(self.cr()), Some(other.cr())),
        })
    }

    /// A copy of the string with `f` applied to its bytes, as a `gsub` or
    /// `tr` that replaced something returns it: the same encoding, its
    /// coderange computed afresh. When nothing was replaced the copy keeps
    /// the cached coderange (`rb_str_dup`).
    pub fn rewritten(&self, bytes: Vec<u8>) -> RStr {
        if bytes == self.bytes {
            return self.clone();
        }
        RStr {
            bytes,
            enc: self.enc,
            cached: None,
        }
    }

    /// Checks `format`/`printf` arguments (`%s` each, in order) the way
    /// `rb_str_format` checks them against the result so far. The format
    /// string is ASCII-only UTF-8.
    pub fn check_printf(args: &[&RStr]) -> Result<(), RubyError> {
        let mut enc = Enc::Utf8;
        let mut cr = Cr::SevenBit;
        let mut empty = true;
        for a in args {
            if a.bytes.is_empty() {
                continue;
            }
            let a_cr = a.cr();
            let new_enc = if empty {
                if a_cr == Cr::SevenBit { enc } else { a.enc }
            } else {
                compatible((enc, cr), a).ok_or_else(|| RubyError::incompatible(enc, a.enc))?
            };
            if new_enc == a.enc && enc == a.enc {
                cr = match (cr, a_cr) {
                    (Cr::Broken, _) | (_, Cr::Broken) => Cr::Broken,
                    (Cr::SevenBit, c) => c,
                    (Cr::Valid, _) => Cr::Valid,
                };
            }
            // A switch of encoding keeps the 7-bit flag of the result so
            // far (measured: `format('%s %s', bin, 'é')` does not raise).
            enc = new_enc;
            empty = false;
        }
        Ok(())
    }
}

/// `ENC_CODERANGE_AND`.
fn cr_and(a: Option<Cr>, b: Option<Cr>) -> Option<Cr> {
    match a {
        Some(Cr::SevenBit) => b,
        Some(Cr::Valid) => match b {
            Some(Cr::SevenBit) => Some(Cr::Valid),
            other => other,
        },
        _ => None,
    }
}

/// `enc_compatible_latter` for a non-empty receiver with encoding `enc1`
/// and coderange `cr1`.
fn compatible((enc1, cr1): (Enc, Cr), other: &RStr) -> Option<Enc> {
    if other.bytes.is_empty() || enc1 == other.enc {
        return Some(enc1);
    }
    let cr2 = other.cr();
    if cr1 != cr2 {
        if cr1 == Cr::SevenBit {
            return Some(other.enc);
        }
        if cr2 == Cr::SevenBit {
            return Some(enc1);
        }
    }
    if cr2 == Cr::SevenBit {
        return Some(enc1);
    }
    if cr1 == Cr::SevenBit {
        return Some(other.enc);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spelling_round_trips() {
        for bytes in [
            &b"plain"[..],
            b"a\xE9b",
            b"\xff\xfe",
            "icon \u{F729} here".as_bytes(),
            b"\xEF\x9C\xA9\xE9",
            "caf\u{e9}".as_bytes(),
        ] {
            assert_eq!(unspell(&spell(bytes)), bytes);
        }
        assert_eq!(spell(b"plain"), "plain");
        assert_eq!(spell("caf\u{e9}".as_bytes()), "caf\u{e9}");
        // A genuine U+F729 and the raw byte 0x29 spell differently.
        assert_ne!(spell("\u{F729}".as_bytes()), spell(b"\x29"));
        assert_ne!(spell("\u{F729}".as_bytes()), "\u{F729}");
    }

    #[cfg(unix)]
    #[test]
    fn os_paths_round_trip() {
        use std::ffi::OsString;
        use std::os::unix::ffi::{OsStrExt, OsStringExt};
        for bytes in [
            &b"/a/plain.rb"[..],
            b"/a/bad\xff.rb",
            "/a/icon\u{F729}.rb".as_bytes(),
            "/a/caf\u{e9}.rb".as_bytes(),
        ] {
            let os = OsString::from_vec(bytes.to_vec());
            let text = os_text(&os);
            assert_eq!(os_path(&text).as_os_str().as_bytes(), bytes);
            assert_eq!(fs_path(&text).as_os_str().as_bytes(), bytes);
        }
        assert_eq!(os_text(std::ffi::OsStr::new("/a/b.rb")), "/a/b.rb");
        assert!(matches!(fs_path("/a/b.rb"), Cow::Borrowed(_)));
        // Valid private-use names are their own text, as configs spell them.
        assert_eq!(
            os_text(std::ffi::OsStr::new("/a/icon\u{F729}\u{F7FF}.rb")),
            "/a/icon\u{F729}\u{F7FF}.rb"
        );
        assert!(!path_is_raw("/a/icon\u{F729}.rb"));
        assert!(path_is_raw(&os_text(&OsString::from_vec(
            b"/a/\xff".to_vec()
        ))));
        assert!(!path_is_raw("/a/\u{F7EF}\u{F79F}\u{F7BF}"));
        // Bytewise, as Ruby sorts: 0xFF after any UTF-8 lead byte.
        let ff = os_text(&OsString::from_vec(b"a\xff".to_vec()));
        let emoji = "a\u{1F600}";
        assert!(ff.as_str() < emoji);
        assert_eq!(cmp_unspelled(&ff, emoji), std::cmp::Ordering::Greater);
    }

    #[cfg(unix)]
    #[test]
    fn a_valid_name_with_a_raw_byte_character_is_found() {
        let dir = std::env::temp_dir().join(format!("rstring-f7ff-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let name = dir.join("x\u{F7FF}.rb");
        std::fs::write(&name, "").unwrap();
        let text = os_text(name.as_os_str());
        assert_eq!(fs_path(&text), name.as_path());
        assert_eq!(os_path(&text), name);
        assert!(!path_is_raw(&text));
        assert_eq!(raw_path_bytes(&text), None);
        assert_eq!(raw_path_bytes("not \u{F7FF} a path"), None);
        // A raw-byte name inside a valid private-use directory.
        let sub = dir.join("w\u{F7FF}");
        std::fs::create_dir(&sub).unwrap();
        let bad = {
            use std::os::unix::ffi::OsStrExt;
            sub.join(std::ffi::OsStr::from_bytes(b"bad\xfe.rb"))
        };
        std::fs::write(&bad, "").unwrap();
        assert_eq!(fs_path(&os_text(bad.as_os_str())), bad.as_path());
        {
            use std::os::unix::ffi::OsStrExt;
            let glob = format!(
                "{}/**/*.rb",
                os_text(dir.join(std::ffi::OsStr::from_bytes(b"r\xfe")).as_os_str())
            );
            std::fs::create_dir(dir.join(std::ffi::OsStr::from_bytes(b"r\xfe"))).unwrap();
            let want = [dir.as_os_str().as_bytes(), b"/r\xfe/**/*.rb"].concat();
            assert_eq!(raw_path_bytes(&glob), Some(want));
        }
        // Both in one name.
        let mixed = {
            use std::os::unix::ffi::OsStrExt;
            sub.join(std::ffi::OsStr::from_bytes(b"icon\xef\x9f\xbf\xfe.rb"))
        };
        std::fs::write(&mixed, "").unwrap();
        assert_eq!(fs_path(&os_text(mixed.as_os_str())), mixed.as_path());
        // Valid U+F780 (EF 9E 80) sorts after `é` (C3 A9), as its bytes do.
        let names = sorted_names(vec!["a\u{F780}.yml".into(), "a\u{e9}.yml".into()]);
        assert_eq!(names, ["a\u{e9}.yml", "a\u{F780}.yml"]);
        let f780 = sub.join("a\u{F780}.yml");
        let e9 = sub.join("a\u{e9}.yml");
        std::fs::write(&f780, "").unwrap();
        std::fs::write(&e9, "").unwrap();
        let (f780, e9) = (os_text(f780.as_os_str()), os_text(e9.as_os_str()));
        assert_eq!(cmp_unspelled(&e9, &f780), std::cmp::Ordering::Less);
        let _ = std::fs::remove_dir_all(&dir);
    }

    fn bin(b: &[u8]) -> RStr {
        RStr::new(b.to_vec(), State::BINARY)
    }

    fn flagged(b: &[u8]) -> RStr {
        RStr::new(b.to_vec(), State::FORMATTED_BINARY)
    }

    // The outcomes below were measured on Ruby 3.3.6.

    #[test]
    fn interpolating_a_formatted_binary_string_gives_broken_utf8() {
        // MessageAnnotator: "#{cop_name}: #{message}".
        let m = flagged(b"Redundant escape of \xE9.");
        let r = RStr::interp(&[&RStr::utf8("Style/X"), &RStr::utf8(": "), &m]).unwrap();
        assert_eq!(r.enc, Enc::Utf8);
        assert!(r.check_regexp().is_err());
    }

    #[test]
    fn interpolating_an_honest_binary_string_gives_binary() {
        let m = bin(b"Redundant \xE9");
        let r = RStr::interp(&[&RStr::utf8("Style/X"), &RStr::utf8(": "), &m]).unwrap();
        assert_eq!(r.enc, Enc::Binary);
        assert!(r.check_regexp().is_ok());
        // `"#{message} (#{links})"` with a flagged message is honest binary.
        let r = RStr::interp(&[&flagged(b"x \xE9"), &RStr::utf8(" (http://a)")]).unwrap();
        assert_eq!((r.enc, r.cr()), (Enc::Binary, Cr::Valid));
    }

    #[test]
    fn printf_checks() {
        let ascii = RStr::utf8("a.rb");
        let accented = RStr::utf8("d\u{e9}/a.rb");
        assert!(RStr::check_printf(&[&ascii, &bin(b"\xE9")]).is_ok());
        assert_eq!(
            RStr::check_printf(&[&accented, &bin(b"\xE9")]),
            Err(RubyError::incompatible(Enc::Utf8, Enc::Binary))
        );
        assert!(RStr::check_printf(&[&accented, &flagged(b"\xE9")]).is_ok());
        assert!(RStr::check_printf(&[&bin(b"\xE9"), &accented]).is_ok());
    }

    #[test]
    fn plus_keeps_the_flag() {
        let r = flagged(b"\xE9").plus(&RStr::utf8(" details")).unwrap();
        assert_eq!((r.enc, r.cr()), (Enc::Binary, Cr::SevenBit));
        assert!(bin(b"\xE9").plus(&RStr::utf8("d\u{e9}tails")).is_err());
    }
}
