//! Source files and positions.
//!
//! Everything inside the engine works in byte offsets into the file's raw
//! bytes. RuboCop reports positions the way Parser's `Source::Buffer` sees
//! the file: re-encoded to UTF-8 (see [`encodings`]), with every CRLF
//! replaced by LF, 1-based lines and 0-based *character* columns. Conversion
//! happens only at the reporting boundary, here.
//!
//! How upstream reads a file (`ProcessedSource.from_file`): `File.read(path,
//! mode: 'rb')`, forced to UTF-8, then `Buffer#source=`. When that raises
//! (an invalid byte sequence, an unknown encoding name in the magic comment,
//! an unconvertible character) the file has no buffer and RuboCop reports
//! only the error, as `Lint/Syntax` at 1:1 with no source line;
//! [`SourceFile::encoding_error`] gives Ruby's message for it.
//!
//! Upstream quirks reproduced: a UTF-8 BOM is a character (columns on line
//! 1 are one higher than the BOM-less file's); a CR not followed by LF is a
//! character and does not end a line.

// Parts of the API are for modules integrated later (runner, directives).
#![allow(dead_code)]

pub mod encodings;

use encodings::{Char, Encoding, Kind};
use std::borrow::Cow;
use std::io;
use std::path::{Path, PathBuf};

/// One file to inspect: its raw bytes and how upstream positions them.
#[derive(PartialEq, Eq)]
pub struct SourceFile {
    pub path: PathBuf,
    pub raw: Vec<u8>,
    /// The encoding Parser decoded the file with (UTF-8 when there is no BOM
    /// or magic comment).
    encoding: Encoding,
    /// Why Parser rejected the file, as Ruby's exception message.
    encoding_error: Option<String>,
    index: LineIndex,
}

impl std::fmt::Debug for SourceFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SourceFile")
            .field("path", &self.path)
            .field("bytes", &self.raw.len())
            .field("encoding", &self.encoding.name)
            .finish()
    }
}

impl SourceFile {
    pub fn read(path: &Path) -> io::Result<SourceFile> {
        Ok(SourceFile::from_bytes(
            path.to_path_buf(),
            std::fs::read(path)?,
        ))
    }

    pub fn from_bytes(path: PathBuf, raw: Vec<u8>) -> SourceFile {
        let (encoding, encoding_error) = match encodings::recognize_encoding(&raw) {
            Ok(Some(enc)) => (enc, enc.conversion_error(&raw)),
            Ok(None) => (Encoding::UTF_8, Encoding::UTF_8.conversion_error(&raw)),
            Err(unknown) => (Encoding::UTF_8, Some(unknown)),
        };
        let index = LineIndex::with_encoding(&raw, encoding);
        SourceFile {
            path,
            raw,
            encoding,
            encoding_error,
            index,
        }
    }

    /// A source as Parser's buffer already holds it (`Buffer#source`):
    /// UTF-8 text, or raw bytes when `binary`, with LF line endings, taken
    /// as is (no BOM or magic comment detection, no encoding error).
    pub fn from_decoded(path: PathBuf, text: Vec<u8>, binary: bool) -> SourceFile {
        let encoding = if binary {
            Encoding::BINARY
        } else {
            Encoding::UTF_8
        };
        let index = LineIndex::with_encoding(&text, encoding);
        SourceFile {
            path,
            raw: text,
            encoding,
            encoding_error: None,
            index,
        }
    }

    pub fn line_index(&self) -> &LineIndex {
        &self.index
    }

    /// The encoding Parser decodes the file with (`Encoding#name`).
    pub fn encoding(&self) -> Encoding {
        self.encoding
    }

    /// The message of the exception Parser's `Buffer#source=` raises for
    /// this file, if any, e.g. `invalid byte sequence in UTF-8` or
    /// `unknown encoding name - foo`. Upstream reports it (capitalised, with
    /// a period) as the file's only offense, `Lint/Syntax`.
    pub fn encoding_error(&self) -> Option<&str> {
        self.encoding_error.as_deref()
    }

    /// Byte range of the 0-based line `line0` as `Buffer#source_lines` has
    /// it: Parser turns CRLF into LF, splits after each LF, then
    /// `chomp!("\n")`s each line, which also removes one CR before the LF
    /// (upstream quirk: "a\r\r\n" shows as "a") or ending the last line.
    fn line_range(&self, line0: usize) -> Option<(usize, usize)> {
        let start = *self.index.line_starts.get(line0)?;
        let mut end = match self.index.line_starts.get(line0 + 1) {
            Some(&next) => {
                let mut e = next - 1;
                if e > start && self.raw[e - 1] == b'\r' {
                    e -= 1;
                }
                e
            }
            None => self.raw.len(),
        };
        if end > start && self.raw[end - 1] == b'\r' {
            end -= 1;
        }
        Some((start, end))
    }

    /// The source as Parser's buffer holds it (`Buffer#source`), when that
    /// differs from `raw`: transcoded to UTF-8 (unless binary or already
    /// UTF-8) and with CRLF turned into LF. Comes with the raw byte offset of
    /// every byte of the result, plus one for its end, so offsets into it map
    /// back to `raw`. `None` when `raw` is already the buffer's source.
    pub fn buffer_source(&self) -> Option<(Vec<u8>, Vec<u32>)> {
        let transcode = matches!(self.encoding.kind, Kind::SingleByte(_) | Kind::MultiByte(_))
            && !self.raw.is_ascii();
        let crlf = self.raw.windows(2).any(|w| w == b"\r\n");
        if !transcode && !crlf {
            return None;
        }
        let raw = &self.raw;
        let mut out = Vec::with_capacity(raw.len() + raw.len() / 4);
        let mut map = Vec::with_capacity(raw.len() + raw.len() / 4 + 1);
        let mut i = 0;
        while i < raw.len() {
            let b = raw[i];
            if b == b'\r' && raw.get(i + 1) == Some(&b'\n') {
                // The LF stands for the whole CRLF: a range ending before it
                // ends before the CR.
                out.push(b'\n');
                map.push(i as u32);
                i += 2;
                continue;
            }
            if b < 0x80 || !transcode {
                out.push(b);
                map.push(i as u32);
                i += 1;
                continue;
            }
            let (c, len) = match self.encoding.char_at(raw, i) {
                Char::Ok { len, cp } => (cp.and_then(char::from_u32).unwrap_or('\u{FFFD}'), len),
                Char::Invalid { .. } | Char::Incomplete => ('\u{FFFD}', 1),
            };
            let mut buf = [0u8; 4];
            for &u in c.encode_utf8(&mut buf).as_bytes() {
                out.push(u);
                map.push(i as u32);
            }
            i += len;
        }
        map.push(raw.len() as u32);
        Some((out, map))
    }

    /// The 0-based line `line0` as UTF-8 text, as upstream's
    /// `Buffer#source_line` gives it: re-encoded, without the line break.
    /// Empty when the line does not exist or the file has an encoding error
    /// (upstream has no buffer then). Lines of binary files, which upstream
    /// prints as raw bytes, come out lossily here; see [`Self::line_bytes`].
    pub fn line_text(&self, line0: usize) -> Cow<'_, str> {
        if self.encoding_error.is_some() {
            return Cow::Borrowed("");
        }
        match self.line_range(line0) {
            Some((b, e)) => self.decode(b, e),
            None => Cow::Borrowed(""),
        }
    }

    /// The bytes upstream writes when it prints line `line0`: the UTF-8
    /// text of [`Self::line_text`], or the raw bytes for a binary file.
    pub fn line_bytes(&self, line0: usize) -> Cow<'_, [u8]> {
        if self.encoding.is_binary()
            && self.encoding_error.is_none()
            && let Some((b, e)) = self.line_range(line0)
        {
            return Cow::Borrowed(&self.raw[b..e]);
        }
        match self.line_text(line0) {
            Cow::Borrowed(s) => Cow::Borrowed(s.as_bytes()),
            Cow::Owned(s) => Cow::Owned(s.into_bytes()),
        }
    }

    /// Number of lines as `Buffer#source_lines` counts them (a trailing
    /// newline starts one more, empty, line).
    pub fn line_count(&self) -> usize {
        if self.raw.is_empty() {
            return 0;
        }
        self.index.line_count()
    }

    /// The source of the byte range `begin..end` as upstream's
    /// `Range#source` gives it: re-encoded to UTF-8, CRLF as LF.
    pub fn text(&self, begin: usize, end: usize) -> Cow<'_, str> {
        let decoded = self.decode(begin, end);
        if !decoded.contains("\r\n") {
            return decoded;
        }
        Cow::Owned(decoded.replace("\r\n", "\n"))
    }

    /// The source of `begin..end` for a message that quotes it, as the
    /// Ruby string upstream's cop gets from `Range#source`: see
    /// [`Quote`]. Unlike [`Self::text`], it keeps the bytes of a
    /// `# encoding: binary` source.
    pub fn quote(&self, begin: usize, end: usize) -> Quote {
        self.quote_bytes(&self.raw[begin..end])
    }

    /// [`Self::text`], but a binary source's bytes spelled
    /// ([`crate::rstring::spell`]) rather than lossy: for a cop that builds
    /// both its message and its correction from source text. Turn such
    /// text back into bytes with [`Self::text_bytes`], and give a message
    /// made by `format` from it [`Self::formatted_state`].
    pub fn exact_text(&self, begin: usize, end: usize) -> String {
        self.quote(begin, end).text
    }

    /// The bytes of text built from [`Self::exact_text`].
    pub fn text_bytes(&self, text: &str) -> Vec<u8> {
        if self.encoding.is_binary() {
            crate::rstring::unspell(text).into_owned()
        } else {
            text.as_bytes().to_vec()
        }
    }

    /// The state of a message that `format` built from an ASCII template
    /// and [`Self::exact_text`]s: not plain when it quotes non-ASCII bytes
    /// of a binary source.
    pub fn formatted_state(&self, message: &str) -> Option<crate::rstring::State> {
        (self.encoding.is_binary() && !message.is_ascii())
            .then_some(crate::rstring::State::FORMATTED_BINARY)
    }

    /// [`Self::quote`] of bytes taken from this source (a slice of `raw`,
    /// or bytes a cop derived from one).
    pub fn quote_bytes(&self, bytes: &[u8]) -> Quote {
        if self.encoding.is_binary() && !bytes.is_ascii() {
            let mut lf = Vec::with_capacity(bytes.len());
            let mut i = 0;
            while i < bytes.len() {
                if bytes[i] == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
                    i += 1;
                    continue;
                }
                lf.push(bytes[i]);
                i += 1;
            }
            return Quote {
                text: crate::rstring::spell(&lf),
                binary: true,
            };
        }
        let text = self.decode_bytes(bytes);
        let text = if text.contains("\r\n") {
            text.replace("\r\n", "\n")
        } else {
            text.into_owned()
        };
        Quote {
            text,
            binary: false,
        }
    }

    /// Byte offset of the 0-based character column `col` on line `line0`,
    /// the inverse of [`LineIndex::line_col`]; clamped to the line's end.
    pub fn byte_at(&self, line0: usize, col: usize) -> usize {
        let Some(&start) = self.index.line_starts.get(line0) else {
            return self.raw.len();
        };
        let end = self
            .index
            .line_starts
            .get(line0 + 1)
            .map_or(self.raw.len(), |&next| next - 1);
        let mut i = start;
        for _ in 0..col {
            if i >= end {
                break;
            }
            i += match self.encoding.kind {
                Kind::Binary | Kind::SingleByte(_) | Kind::NoConverter => 1,
                Kind::Utf8 => {
                    1 + self.raw[i + 1..end]
                        .iter()
                        .take_while(|&&b| (b & 0xC0) == 0x80)
                        .count()
                }
                Kind::MultiByte(_) | Kind::Unsupported => match self.encoding.char_at(&self.raw, i)
                {
                    Char::Ok { len, .. } => len,
                    _ => 1,
                },
            };
        }
        i.min(end)
    }

    /// `raw[begin..end]` as Parser's buffer holds it (`Buffer#source`):
    /// re-encoded to UTF-8 from the magic comment's encoding (bytes as they
    /// are for UTF-8 and binary sources), with every CRLF turned into LF.
    /// Autocorrection writes the unchanged parts of a file this way, as
    /// upstream rewrites the buffer's source.
    pub fn buffer_bytes(&self, begin: usize, end: usize, out: &mut Vec<u8>) {
        let bytes = &self.raw[begin..end];
        let text: Cow<'_, [u8]> = match self.encoding.kind {
            Kind::SingleByte(_) | Kind::MultiByte(_) if !bytes.is_ascii() => {
                Cow::Owned(self.decode(begin, end).into_owned().into_bytes())
            }
            _ => Cow::Borrowed(bytes),
        };
        let mut i = 0;
        while let Some(j) = text[i..].windows(2).position(|w| w == b"\r\n") {
            out.extend_from_slice(&text[i..i + j]);
            out.push(b'\n');
            i += j + 2;
        }
        out.extend_from_slice(&text[i..]);
    }

    /// `raw[begin..end]` as UTF-8 (lossy where Ruby could not convert).
    fn decode(&self, begin: usize, end: usize) -> Cow<'_, str> {
        self.decode_bytes(&self.raw[begin..end])
    }

    /// Byte length of the source-encoding character starting at `bytes[i]`
    /// (1 for an ASCII byte or an invalid/incomplete sequence), so scans
    /// for ASCII delimiters can skip multibyte trail bytes such as
    /// Shift_JIS `0x5C`.
    pub fn char_len_at(&self, bytes: &[u8], i: usize) -> usize {
        if bytes[i] < 0x80 {
            return 1;
        }
        match self.encoding.kind {
            Kind::SingleByte(_) | Kind::MultiByte(_) => match self.encoding.char_at(bytes, i) {
                Char::Ok { len, .. } => len.max(1),
                Char::Invalid { .. } | Char::Incomplete => 1,
            },
            _ => 1,
        }
    }

    /// Bytes in the file's source encoding (a string literal's value, say)
    /// as UTF-8, as Parser's buffer re-encodes them: lossy where Ruby could
    /// not convert, and as they are (lossily) for UTF-8 and binary sources.
    pub fn decode_bytes<'b>(&self, bytes: &'b [u8]) -> Cow<'b, str> {
        match self.encoding.kind {
            Kind::Utf8 | Kind::Binary | Kind::NoConverter | Kind::Unsupported => {
                String::from_utf8_lossy(bytes)
            }
            Kind::SingleByte(_) | Kind::MultiByte(_) => {
                if bytes.is_ascii() {
                    return Cow::Borrowed(std::str::from_utf8(bytes).expect("ASCII"));
                }
                let mut out = String::with_capacity(bytes.len() * 2);
                let mut i = 0;
                while i < bytes.len() {
                    match self.encoding.char_at(bytes, i) {
                        Char::Ok { len, cp } => {
                            out.push(cp.and_then(char::from_u32).unwrap_or('\u{FFFD}'));
                            i += len;
                        }
                        Char::Invalid { .. } | Char::Incomplete => {
                            out.push('\u{FFFD}');
                            i += 1;
                        }
                    }
                }
                Cow::Owned(out)
            }
        }
    }
}

/// Source text a cop quotes in a message (see [`SourceFile::quote`]).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Quote {
    /// The text: plain UTF-8, or, when `binary`, the bytes
    /// [`crate::rstring::spell`]ed.
    pub text: String,
    /// The quote is a binary string with non-ASCII bytes (a
    /// `# encoding: binary` source): a message that contains it is not
    /// plain text. Its [`crate::rstring::State`] depends on how upstream's
    /// cop builds the message: [`crate::rstring::State::FORMATTED_BINARY`]
    /// for `format`/`String#%`, [`crate::rstring::State::BINARY`] for
    /// interpolation or `+`.
    pub binary: bool,
}

impl Quote {
    /// The message state for a message built from this quote the way
    /// `state` says, or `None` when the message is plain text.
    pub fn state(&self, state: crate::rstring::State) -> Option<crate::rstring::State> {
        self.binary.then_some(state)
    }

    /// The quote of UTF-8 `bytes` (lossily), or of a binary source's
    /// bytes when `binary`, for a cop that reads the buffer itself.
    pub fn of_bytes(bytes: &[u8], binary: bool) -> Quote {
        if binary && !bytes.is_ascii() {
            return Quote {
                text: crate::rstring::spell(bytes),
                binary: true,
            };
        }
        Quote {
            text: String::from_utf8_lossy(bytes).into_owned(),
            binary: false,
        }
    }

    /// The quote of `text`, a part of this quote's text (a binary string
    /// stays binary, but only one with non-ASCII bytes is not plain).
    pub fn part(&self, text: &str) -> Quote {
        Quote {
            text: text.to_string(),
            binary: self.binary && !text.is_ascii(),
        }
    }

    /// [`Self::state`] of a message that quotes all of `quotes`: `state`
    /// when any of them is binary.
    pub fn state_of<'q>(
        quotes: impl IntoIterator<Item = &'q Quote>,
        state: crate::rstring::State,
    ) -> Option<crate::rstring::State> {
        quotes.into_iter().any(|q| q.binary).then_some(state)
    }
}

/// Maps byte offsets to RuboCop's line / character-column convention.
///
/// Built once per file; keeps the offset of every line start and of every
/// byte that does not begin a character as upstream counts characters
/// (continuation bytes of multi-byte characters, and the CR of each CRLF),
/// so ASCII files with LF line endings cost one `Vec` of line starts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LineIndex {
    /// Byte offset at which each line starts. `line_starts[0] == 0`.
    line_starts: Vec<usize>,
    /// Sorted byte offsets that are not characters of their own.
    skips: Vec<u32>,
    len: usize,
}

impl LineIndex {
    /// A line index for UTF-8 (or unknown) bytes, counting characters as
    /// UTF-8 lead bytes. [`SourceFile`] builds one for the file's encoding.
    pub fn new(src: &[u8]) -> Self {
        LineIndex::with_encoding(src, Encoding::UTF_8)
    }

    fn with_encoding(src: &[u8], encoding: Encoding) -> Self {
        let mut line_starts = vec![0];
        let mut skips = Vec::new();
        let n = src.len();
        let mut i = 0;
        while i < n {
            let b = src[i];
            if b < 0x80 {
                if b == b'\n' {
                    line_starts.push(i + 1);
                } else if b == b'\r' && src.get(i + 1) == Some(&b'\n') {
                    skips.push(i as u32);
                }
                i += 1;
                continue;
            }
            let len = match encoding.kind {
                Kind::Binary | Kind::SingleByte(_) | Kind::NoConverter => 1,
                // Count lead bytes, valid or not (an invalid file has no
                // positions upstream except 1:1).
                Kind::Utf8 => {
                    if (b & 0xC0) == 0x80 {
                        skips.push(i as u32);
                    }
                    1
                }
                Kind::MultiByte(_) | Kind::Unsupported => match encoding.char_at(src, i) {
                    Char::Ok { len, .. } => len,
                    Char::Invalid { .. } | Char::Incomplete => 1,
                },
            };
            for k in 1..len {
                // Line breaks are never trail bytes in the supported
                // encodings, but stay safe for the heuristic ones.
                if src[i + k] == b'\n' {
                    break;
                }
                skips.push((i + k) as u32);
            }
            i += len;
        }
        LineIndex {
            line_starts,
            skips,
            len: n,
        }
    }

    /// 0-based line index containing `byte`.
    pub fn line_of(&self, byte: usize) -> usize {
        match self.line_starts.binary_search(&byte) {
            Ok(i) => i,
            Err(i) => i - 1,
        }
    }

    /// Byte offset where the 0-based line `line0` starts.
    pub fn line_start(&self, line0: usize) -> usize {
        self.line_starts[line0]
    }

    /// Character offset of `byte` from the start of the file, as Parser's
    /// `begin_pos` / `end_pos` (used for JSON `correction` edits).
    ///
    /// An offset past the end of the file stands for that many characters
    /// past the end of the buffer: upstream ranges can end there (a range
    /// built from a raw line's length over the CRLF-normalised buffer, or
    /// from tab-expanded widths), and `Range#length`, `last_line` and
    /// `last_column` count the overflow.
    pub fn char_offset(&self, byte: usize) -> usize {
        let over = byte.saturating_sub(self.len);
        let byte = byte.min(self.len);
        byte - self.skips.partition_point(|&s| (s as usize) < byte) + over
    }

    /// (1-based line, 0-based character column) of a byte offset.
    pub fn line_col(&self, byte: usize) -> (usize, usize) {
        let line = self.line_of(byte);
        let col = self.char_offset(byte) - self.char_offset(self.line_starts[line]);
        (line + 1, col)
    }

    /// Number of characters in the byte range `begin..end`, as RuboCop
    /// counts them (a CR directly followed by LF is not a character).
    pub fn char_len(&self, begin: usize, end: usize) -> usize {
        self.char_offset(end) - self.char_offset(begin)
    }

    /// Number of lines, as `Buffer#source_lines` counts them.
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }
}

#[cfg(test)]
mod tests {
    use super::{LineIndex, SourceFile};
    use std::path::PathBuf;

    fn file(raw: &[u8]) -> SourceFile {
        SourceFile::from_bytes(PathBuf::from("t.rb"), raw.to_vec())
    }

    #[test]
    fn columns_are_characters() {
        let src = "x = 'é'\ny".as_bytes();
        let idx = LineIndex::new(src);
        assert_eq!(idx.line_col(src.len() - 1), (2, 0));
        assert_eq!(idx.char_len(4, 8), 3); // 'é' is 4 bytes, 3 chars
    }

    #[test]
    fn crlf_counts_as_one_character() {
        let src = b"a = 1\r\nb";
        let idx = LineIndex::new(src);
        // Range over "1\r\n": Parser sees "1\n".
        assert_eq!(idx.char_len(4, 7), 2);
        // Column of the position just before LF is the line length.
        assert_eq!(idx.line_col(6), (1, 5));
        assert_eq!(idx.line_col(7), (2, 0));
        let f = file(src);
        assert_eq!(f.line_text(0), "a = 1");
        assert_eq!(f.text(0, 8), "a = 1\nb");
    }

    #[test]
    fn offsets_past_the_end_count_the_overflow() {
        // Parser sees "a\nb\n" (4 characters); a range from "b" to 2 past
        // the end of the raw bytes is 4 characters long.
        let idx = LineIndex::new(b"a\r\nb\r\n");
        assert_eq!(idx.char_offset(6), 4);
        assert_eq!(idx.char_offset(8), 6);
        assert_eq!(idx.char_len(3, 8), 4);
    }

    #[test]
    fn lone_cr_is_a_character() {
        let f = file(b"x = \"a\"\ry\n");
        assert_eq!(f.line_index().line_col(8), (1, 8));
        assert_eq!(f.line_text(0), "x = \"a\"\ry");
        assert_eq!(f.line_count(), 2);
        assert_eq!(f.line_text(1), "");
    }

    #[test]
    fn bom_is_a_character() {
        let f = file(b"\xEF\xBB\xBFx = 1\n");
        assert_eq!(f.line_index().line_col(3), (1, 1));
        assert_eq!(f.line_text(0), "\u{FEFF}x = 1");
        assert_eq!(f.encoding_error(), None);
    }

    #[test]
    fn latin1() {
        let f = file(b"# encoding: iso-8859-1\nx = '\xE9'\n");
        assert_eq!(f.encoding().name, "ISO-8859-1");
        assert_eq!(f.line_text(1), "x = 'é'");
        assert_eq!(f.line_index().line_col(f.raw.len() - 1), (2, 7));
    }

    #[test]
    fn shift_jis() {
        // 日本 is 93 FA 96 7B; 0x7B is '{' as a single byte.
        let f = file(b"# encoding: shift_jis\nx = '\x93\xFA\x96\x7B'\n");
        assert_eq!(f.encoding_error(), None);
        assert_eq!(f.line_text(1), "x = '日本'");
        let quote = f.raw.len() - 2;
        assert_eq!(f.line_index().line_col(quote), (2, 7));
        assert_eq!(f.byte_at(1, 7), quote);
    }

    #[test]
    fn binary_counts_bytes() {
        let f = file("# encoding: binary\nx = 'é'\n".as_bytes());
        assert_eq!(f.line_index().line_col(f.raw.len() - 2), (2, 7));
        assert_eq!(&*f.line_bytes(1), "x = 'é'".as_bytes());
    }

    #[test]
    fn invalid_utf8() {
        let f = file(b"x = \"\xff\"\n");
        assert_eq!(f.encoding_error(), Some("invalid byte sequence in UTF-8"));
        assert_eq!(f.line_text(0), "");
        let f = file(b"# encoding: nope\nx = 1\n");
        assert_eq!(f.encoding_error(), Some("unknown encoding name - nope"));
    }

    /// Differential check against upstream's ProcessedSource on the files
    /// ruby/test_source_positions.rb writes. Needs Ruby with RuboCop:
    /// `cargo test -- --ignored upstream_positions`.
    #[test]
    #[ignore]
    fn upstream_positions() {
        let dir = std::env::temp_dir().join(format!("rubocop-native-pos-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/ruby/test_source_positions.rb");
        let out = std::process::Command::new("ruby")
            .arg(script)
            .arg(&dir)
            .output()
            .expect("run ruby");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let cases: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let mut failures = Vec::new();
        for case in cases.as_array().unwrap() {
            let name = case["name"].as_str().unwrap();
            let f = SourceFile::read(&dir.join(name)).unwrap();
            if let Some(want) = case["error"].as_str() {
                if f.encoding_error() != Some(want) {
                    failures.push(format!(
                        "{name}: error {:?}, want {want:?}",
                        f.encoding_error()
                    ));
                }
                continue;
            }
            if let Some(err) = f.encoding_error() {
                failures.push(format!("{name}: unexpected error {err:?}"));
                continue;
            }
            let lines = case["lines"].as_array().unwrap();
            if lines.len() != f.line_count() {
                failures.push(format!(
                    "{name}: {} lines, want {}",
                    f.line_count(),
                    lines.len()
                ));
            }
            for (i, want) in lines.iter().enumerate() {
                let want: Vec<u8> = want
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|b| b.as_u64().unwrap() as u8)
                    .collect();
                let got = f.line_bytes(i);
                if *got != *want {
                    failures.push(format!(
                        "{name}: line {i}: {:?}, want {:?}",
                        String::from_utf8_lossy(&got),
                        String::from_utf8_lossy(&want)
                    ));
                }
            }
            let idx = f.line_index();
            let mut prev = 0;
            for p in case["positions"].as_array().unwrap() {
                let p: Vec<usize> = p
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|v| v.as_u64().unwrap() as usize)
                    .collect();
                let (byte, line, col) = (p[0], p[1], p[2]);
                if idx.line_col(byte) != (line, col) {
                    failures.push(format!(
                        "{name}: byte {byte}: {:?}, want {:?}",
                        idx.line_col(byte),
                        (line, col)
                    ));
                }
                if f.byte_at(line - 1, col) != byte && !f.raw[prev..byte].ends_with(b"\r\n") {
                    failures.push(format!("{name}: byte_at({line}, {col}) != {byte}"));
                }
                prev = byte;
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }

    #[test]
    fn byte_at_inverts_line_col() {
        let src = "aé\r\n日本x\n".as_bytes();
        let f = file(src);
        let idx = f.line_index();
        for b in [0, 1, 3, 5, 8, 11, 12] {
            let (l, c) = idx.line_col(b);
            assert_eq!(f.byte_at(l - 1, c), b, "byte {b}");
        }
    }
}
