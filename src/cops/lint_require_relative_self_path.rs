//! `Lint/RequireRelativeSelfPath`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_send` (no `on_csend`): a `require_relative`
//! send, with any receiver, whose Parser `first_argument` responds to
//! `value` and whose value equals the file's basename without `.rb`, or
//! with it, provided `File.extname(file_path) == '.rb'`. The offense is the
//! Parser `send` (`util::send_range`: no literal block); the correction
//! removes `range_by_whole_lines(node, include_final_newline: true)`.
//!
//! Only string values can equal the basename:
//!
//! * a Prism `StringNode` is a Parser `str` (or a `dstr` of one `str` per
//!   line / line continuation, whose joined value is the same): its
//!   unescaped bytes;
//! * an `InterpolatedStringNode` is a `dstr`, whose `DstrNode#value` joins
//!   each child's `value` when it has one (`str`, nested `dstr`) and its
//!   `source` otherwise (`#{...}` is a `begin`; `#@x` an `ivar` whose source
//!   lacks the `#`);
//! * in a file whose magic comment names another encoding, Parser's
//!   buffer is UTF-8, so a value's literal characters are re-encoded (its
//!   escapes are not): a non-ASCII literal with a backslash in its source
//!   is decoded (CRLF as LF) and then unescaped as Parser does, by
//!   single-quote rules for `'...'`/`%q`, none for `<<'X'`, and
//!   double-quote rules otherwise
//!   (a backslash before a character, multi-byte ones included, gives that
//!   character; a Shift_JIS trail byte `0x5C` is no backslash once decoded);
//! * `String#==` of a non-ASCII value is false unless the path has the
//!   value's encoding: UTF-8 under a UTF-8 locale, else ASCII-8BIT (a
//!   target found from the working directory or named as a file; a
//!   directory argument gives UTF-8 there, which is not modelled), and the
//!   value is ASCII-8BIT in a binary source, UTF-8 otherwise (and under
//!   parser_whitequark also a binary source's `str` that a non-ASCII `\u`
//!   escape forces to UTF-8; Prism's translation keeps it ASCII-8BIT);
//! * symbols, numbers and `xstr` (whose value is a node) never match, nor
//!   does `__FILE__` (a `str` of the absolute path, which has a `/`);
//! * a `<<~` heredoc is the one literal not re-unescaped in that case (its
//!   dedent is not modelled): its value ends with a line break, so it only
//!   could match a basename whose stem ends with one.

use super::util::{offense, send_range, whole_lines_removal};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};
use std::os::unix::ffi::OsStrExt;

pub const COP_NAME: &str = "Lint/RequireRelativeSelfPath";
const MSG: &str = "Remove the `require_relative` that requires itself.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RequireRelativeSelfPath),
    notes: "0 diffs: spec corpus, corpus (default config, AutoCorrect/Severity overrides), edge cases (incl. re-encoded sources mixing non-ASCII characters and escapes, under UTF-8 and C locales); native autocorrect (difftest -a/-A 0 diffs)",
};

pub struct RequireRelativeSelfPath;

struct Cfg;

impl super::NativeCop for RequireRelativeSelfPath {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let name = file
            .path
            .file_name()
            .map(|n| n.as_bytes())
            .unwrap_or_default();
        // `File.extname(file_path) == '.rb'`: leading dots of the basename
        // never start an extension (`.rb` has none).
        let Some(stem) = name.strip_suffix(b".rb") else {
            return vec![];
        };
        if stem.iter().all(|&b| b == b'.') {
            return vec![];
        }
        let enc = file.source.encoding();
        let mut v = Visitor {
            source: file.source,
            binary: enc.is_binary(),
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            whitequark: file.config.parser_engine() == "parser_whitequark",
            stem,
            name,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// Whether the file path upstream compares with is UTF-8 (a UTF-8 locale)
/// rather than ASCII-8BIT (what `Dir.glob` and `File.expand_path` give a
/// target found from the working directory or named on the command line
/// under any other locale).
fn utf8_path() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("filesystem"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

struct Visitor<'a> {
    source: &'a SourceFile,
    /// The source is ASCII-8BIT, and so are its string values.
    binary: bool,
    /// Parser's buffer re-encodes the source to UTF-8 from its magic
    /// comment's encoding, so literal characters (not escapes) of a value
    /// are re-encoded too.
    transcoded: bool,
    /// Parser (not Prism's translation) keeps the UTF-8 encoding a `\u`
    /// escape forces on a binary source's string value.
    whitequark: bool,
    /// `File.basename(file_path, '.rb')`.
    stem: &'a [u8],
    /// The basename with `.rb`.
    name: &'a [u8],
    offenses: Vec<Offense>,
}

impl Visitor<'_> {
    /// Appends Parser's `value` of a string node (`StrNode`/`DstrNode`) to
    /// `out`; false for a node whose value is not a string. `quote` is the
    /// enclosing literal's kind, for a `str` part without its own opening.
    fn str_value(&self, node: &Node<'_>, quote: Quote, out: &mut Vec<u8>) -> bool {
        if let Some(s) = node.as_string_node() {
            let quote = s.opening_loc().map_or(quote, |o| Quote::of(o.as_slice()));
            let value = s.unescaped();
            if !self.transcoded || value.is_ascii() {
                out.extend_from_slice(value);
                return true;
            }
            let content = s.content_loc();
            let raw = &self.source.raw[content.start() as usize..content.end() as usize];
            if !raw.contains(&b'\\') {
                out.extend_from_slice(self.source.decode_bytes(value).as_bytes());
            } else if raw.is_ascii() {
                out.extend_from_slice(value);
            } else {
                // Parser unescapes the buffer's UTF-8 text: literal
                // characters arrive re-encoded, escapes give raw bytes.
                let mut text = Vec::with_capacity(raw.len() * 2);
                self.source.buffer_bytes(
                    content.start() as usize,
                    content.end() as usize,
                    &mut text,
                );
                match quote {
                    Quote::Raw => out.extend_from_slice(&text),
                    Quote::Single(open, close) => unescape_single(&text, open, close, out),
                    Quote::Double => unescape_double(&text, out),
                    Quote::Squiggly => return false,
                }
            }
            return true;
        }
        let Some(d) = node.as_interpolated_string_node() else {
            return false;
        };
        let quote = d.opening_loc().map_or(quote, |o| Quote::of(o.as_slice()));
        for part in d.parts().iter() {
            if part.as_string_node().is_some() || part.as_interpolated_string_node().is_some() {
                if !self.str_value(&part, quote, out) {
                    return false;
                }
            } else {
                // `child.source`: `#{...}` for a `begin`, the variable alone
                // for `#@x`/`#$x`/`#@@x`.
                let loc = match part.as_embedded_variable_node() {
                    Some(e) => e.variable().location(),
                    None => part.location(),
                };
                self.source
                    .buffer_bytes(loc.start() as usize, loc.end() as usize, out);
            }
        }
        true
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"require_relative" || call.is_safe_navigation() {
            return;
        }
        let Some(first) = call.arguments().and_then(|a| a.arguments().iter().next()) else {
            return;
        };
        let mut value = Vec::new();
        if !self.str_value(&first, Quote::Double, &mut value) {
            return;
        }
        if value != self.stem && value != self.name {
            return;
        }
        // `String#==` with a non-ASCII value: false unless the path and the
        // value have the same encoding.
        let binary_value = self.binary
            && !(self.whitequark
                && first
                    .as_string_node()
                    .is_some_and(|s| s.is_forced_utf8_encoding()));
        if !value.is_ascii() && utf8_path() == binary_value {
            return;
        }
        let src = &self.source.raw;
        let (begin, end) = send_range(call);
        let edit = whole_lines_removal(src, begin, end);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }
}

/// How Parser unescapes a string literal's source.
#[derive(Clone, Copy)]
enum Quote {
    /// `<<'X'`: no escapes.
    Raw,
    /// `'...'` and `%q`: only a backslash before a backslash or one of the
    /// delimiters (opening, closing) escapes it.
    Single(u8, u8),
    /// `"..."`, `%Q`, `%()`, `?x` and other heredocs.
    Double,
    /// `<<~X`, whose dedent is not modelled.
    Squiggly,
}

impl Quote {
    fn of(opening: &[u8]) -> Quote {
        if let Some(h) = opening.strip_prefix(b"<<") {
            let h = h.strip_prefix(b"-").unwrap_or(h);
            return if h.starts_with(b"\'") || h.starts_with(b"~\'") {
                Quote::Raw
            } else if h.starts_with(b"~") {
                Quote::Squiggly
            } else {
                Quote::Double
            };
        }
        if opening == b"\'" {
            return Quote::Single(b'\'', b'\'');
        }
        if let Some(&open) = opening.strip_prefix(b"%q").and_then(|d| d.first()) {
            let close = match open {
                b'(' => b')',
                b'[' => b']',
                b'{' => b'}',
                b'<' => b'>',
                _ => open,
            };
            return Quote::Single(open, close);
        }
        Quote::Double
    }
}

/// Parser's single-quoted value of `text`.
fn unescape_single(text: &[u8], open: u8, close: u8, out: &mut Vec<u8>) {
    let mut i = 0;
    while i < text.len() {
        let b = text[i];
        if b == b'\\'
            && text
                .get(i + 1)
                .is_some_and(|&n| n == b'\\' || n == open || n == close)
        {
            out.push(text[i + 1]);
            i += 2;
        } else {
            out.push(b);
            i += 1;
        }
    }
}

/// Parser's double-quoted value of `text` (UTF-8): escapes give their
/// bytes, `\u` its UTF-8 characters, a backslash before a line break
/// nothing and before any other character that character.
fn unescape_double(text: &[u8], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < text.len() {
        if text[i] == b'\\' {
            i = escape(text, i + 1, false, false, out);
        } else {
            out.push(text[i]);
            i += 1;
        }
    }
}

/// Reads the escape after a backslash at `text[i - 1]` into `out`;
/// returns the index past it. `control`/`meta` apply `\C-`/`\M-`.
fn escape(text: &[u8], i: usize, control: bool, meta: bool, out: &mut Vec<u8>) -> usize {
    let build = |v: u32| escape_byte(v, control, meta);
    let r = &text[i..];
    let Some(&c) = r.first() else {
        out.push(b'\\');
        return i;
    };
    let simple = match c {
        b'a' => Some(0x07),
        b'b' => Some(0x08),
        b'e' => Some(0x1b),
        b'f' => Some(0x0c),
        b'n' => Some(b'\n'),
        b'r' => Some(b'\r'),
        b's' => Some(b' '),
        b't' => Some(b'\t'),
        b'v' => Some(0x0b),
        _ => None,
    };
    if let Some(v) = simple {
        out.push(build(u32::from(v)));
        return i + 1;
    }
    if c == b'\n' && !control && !meta {
        return i + 1;
    }
    if (b'0'..=b'7').contains(&c) {
        let n = r
            .iter()
            .take(3)
            .take_while(|b| (b'0'..=b'7').contains(b))
            .count();
        let v = r[..n]
            .iter()
            .fold(0u32, |a, &d| a * 8 + u32::from(d - b'0'));
        out.push(build(v));
        return i + n;
    }
    if c == b'x' {
        let n = r[1..]
            .iter()
            .take(2)
            .take_while(|b| b.is_ascii_hexdigit())
            .count();
        if n > 0 {
            out.push(build(hex(&r[1..1 + n])));
            return i + 1 + n;
        }
    }
    if c == b'u' && !control && !meta {
        if r.len() >= 5 && r[1..5].iter().all(u8::is_ascii_hexdigit) {
            push_char(out, hex(&r[1..5]));
            return i + 5;
        }
        if r.get(1) == Some(&b'{')
            && let Some(close) = r.iter().position(|&b| b == b'}')
        {
            let body = &r[2..close];
            if body
                .iter()
                .all(|&b| b.is_ascii_hexdigit() || b == b' ' || b == b'\t')
            {
                for cp in body
                    .split(|&b| b == b' ' || b == b'\t')
                    .filter(|w| !w.is_empty())
                {
                    push_char(out, hex(cp));
                }
                return i + close + 1;
            }
        }
    }
    let after_prefix = |n: usize| match r.get(n) {
        Some(b'\\') => Some((n + 1, true)),
        Some(_) => Some((n, false)),
        None => None,
    };
    let prefix = match c {
        b'c' if !control => after_prefix(1).map(|p| (p, true)),
        b'C' if !control && r.get(1) == Some(&b'-') => after_prefix(2).map(|p| (p, true)),
        b'M' if !meta && r.get(1) == Some(&b'-') => after_prefix(2).map(|p| (p, false)),
        _ => None,
    };
    if let Some(((n, nested), is_control)) = prefix {
        let (control, meta) = if is_control {
            (true, meta)
        } else {
            (control, true)
        };
        let j = i + n;
        if nested {
            return escape(text, j, control, meta, out);
        }
        let Some(&ch) = text.get(j) else {
            return j;
        };
        if control && ch == b'?' {
            out.push(if meta { 0xff } else { 0x7f });
        } else {
            out.push(escape_byte(u32::from(ch), control, meta));
        }
        return j + 1;
    }
    if control || meta {
        out.push(build(u32::from(c)));
        return i + 1;
    }
    // Any other character (the text is UTF-8) stands for itself.
    let len = match c {
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf7 => 4,
        _ => 1,
    };
    let len = len.min(r.len());
    out.extend_from_slice(&r[..len]);
    i + len
}

/// The byte of an escape's value `v` under `\C-` (`control`) and `\M-`
/// (`meta`).
fn escape_byte(v: u32, control: bool, meta: bool) -> u8 {
    let v = if control { v & 0x9f } else { v };
    let v = if meta { v | 0x80 } else { v };
    (v & 0xff) as u8
}

fn hex(digits: &[u8]) -> u32 {
    digits.iter().fold(0u32, |a, &d| {
        a.saturating_mul(16)
            .saturating_add((d as char).to_digit(16).unwrap_or(0))
    })
}

fn push_char(out: &mut Vec<u8>, cp: u32) {
    if let Some(c) = char::from_u32(cp) {
        let mut buf = [0u8; 4];
        out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
    }
}

impl<'pr> Visit<'pr> for Visitor<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::{unescape_double, unescape_single};

    fn double(s: &str) -> Vec<u8> {
        let mut out = vec![];
        unescape_double(s.as_bytes(), &mut out);
        out
    }

    #[test]
    fn double_quoted_escapes() {
        assert_eq!(double(r"café\x2erb"), "café.rb".as_bytes());
        assert_eq!(double(r"é\056\u{72 62}!"), "é.rb!".as_bytes());
        assert_eq!(
            double(
                r"caf\é\
x"
            ),
            "caféx".as_bytes()
        );
        assert_eq!(
            double(r"é\M-\C-a\c\M-a\M-\c?\c?\C-i"),
            b"\xc3\xa9\x81\x81\xff\x7f\t"
        );
        assert_eq!(
            double(r"\M-C\M-)\xf\7g\a\e\s\v"),
            b"\xc3\xa9\x0f\x07g\x07\x1b \x0b"
        );
    }

    #[test]
    fn single_quoted_escapes() {
        let mut out = vec![];
        unescape_single(r"it\'s \\ caf\é\x2e\(".as_bytes(), b'\'', b'\'', &mut out);
        assert_eq!(out, r"it's \ caf\é\x2e\(".as_bytes());
        out.clear();
        unescape_single(r"caf\(é\)\'".as_bytes(), b'(', b')', &mut out);
        assert_eq!(out, r"caf(é)\'".as_bytes());
    }
}
