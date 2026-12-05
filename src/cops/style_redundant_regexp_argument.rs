//! `Style/RedundantRegexpArgument`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports a regexp literal that is the first
//! argument of `byteindex`, `byterindex`, `gsub`, `gsub!`, `partition`,
//! `rpartition`, `scan`, `split`, `start_with?`, `sub` or `sub!` (any
//! receiver, `.` or `&.`), has no options, whose `content` is not `' '`, and
//! whose *source* (delimiters included) matches `DETERMINISTIC_REGEX`. The
//! correction replaces the regexp with a string literal built from its
//! `content`.
//!
//! Parser-vs-Prism mapping:
//!
//! * The `regexp` node is a `RegularExpressionNode` (an interpolated regexp
//!   never matches `DETERMINISTIC_REGEX`: `#{`, `#@` and `#$` need `{`, `@`
//!   or `$`, which it rejects). Its `regopt` is what follows the closing
//!   delimiter.
//! * Parser's `content` (the `str` children joined) depends on the target
//!   Ruby's lexer ([`Lexer`]). For 3.3+ it is Prism's `unescaped` decoded to
//!   UTF-8: both unescape an escaped terminator that is not a regexp
//!   metacharacter (`\/`, `%r!\!!`, not `%r|\||` or `%r{\}}`), `\cX`/`\C-X`
//!   (to `\xNN` text), a backslash before a multi-byte character and line
//!   continuations, and keep every other escape (`\u3000` included). Older
//!   lexers are emulated from the source ([`old_lexer_content`]). Parser
//!   reads the buffer with CRLF as LF, so a literal CRLF is LF here too.
//! * `source` is the range's text as the buffer has it (UTF-8, LF).
//! * In a `# encoding: binary` source every string involved is binary and
//!   its characters are bytes (Latin-1 `char`s here). A message with
//!   non-ASCII bytes is upstream's `format` of binary strings: the exact
//!   bytes, spelled, with `State::FORMATTED_BINARY` (upstream's formatters
//!   then raise as modelled in `src/rstring.rs`); the correction writes the
//!   bytes back.
//!
//! Upstream quirks kept on purpose:
//!
//! * `preferred_argument` escapes single quotes after `\"` has become
//!   `"`, so content holding both `"` and `\'` (`/"\'/`) is corrected to
//!   `'"\\''`, which is not valid Ruby.
//! * A regexp spanning lines becomes a single-quoted string with the
//!   newline in it, and a line continuation inside it is dropped.
//! * `DETERMINISTIC_REGEX` is checked against the source, so an escaped
//!   non-ASCII character (`/\é/`) qualifies while a bare one does not.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Visit};

pub const COP_NAME: &str = "Style/RedundantRegexpArgument";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantRegexpArgument),
    status: super::Status::Verified,
    notes: "Verified 2026-12-05: 0 diffs (offenses, -a, -A) on spec corpus, repos (own \
            and default config), Style/StringLiterals double_quotes (enabled and disabled), \
            TargetRubyVersion 2.7-3.4 (regexp content per Parser lexer: control escapes raw \
            <=3.0, control/meta escapes emulated 3.1/3.2 incl. `\\M-\\xHH` masking quirk, \
            Prism unescaped 3.3+, reparsed with LF when the literal has CRLF); binary, \
            ISO-8859-1, Shift_JIS and UTF-8 edge files, LF and CRLF, binary messages \
            byte-exact (default, JSON and parallel formatters crash as upstream); native \
            autocorrect. Binary files Prism rejects but Parser accepts (`/\\M-\\M-a/` at \
            3.1/3.2) run in the bridge.",
};

pub struct RedundantRegexpArgument;

const METHODS: &[&[u8]] = &[
    b"byteindex",
    b"byterindex",
    b"gsub",
    b"gsub!",
    b"partition",
    b"rpartition",
    b"scan",
    b"split",
    b"start_with?",
    b"sub",
    b"sub!",
];

struct Configured {
    /// `enforce_double_quotes?`: an enabled `Style/StringLiterals` with
    /// `EnforcedStyle: double_quotes`.
    double_quotes: bool,
    lexer: Lexer,
}

/// How the Parser gem's lexer for the target Ruby builds a regexp's `str`
/// children (Ruby 3.4+ goes through Prism's translation, which agrees with
/// the 3.3 lexer here).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lexer {
    /// Ruby <= 3.0: control escapes (`\cA`, `\C-a`) and a backslash before
    /// a multi-byte character are kept as written.
    Raw,
    /// Ruby 3.1 and 3.2: control and meta escapes become the character
    /// itself ([`meta_ctrl_escape`]); a backslash before a multi-byte
    /// character is kept.
    Control,
    /// Ruby 3.3+: Prism's `unescaped` (control escapes as `\xNN` text,
    /// the backslash before a multi-byte character dropped).
    Prism,
}

impl super::NativeCop for RedundantRegexpArgument {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `config.for_enabled_cop('Style/StringLiterals')['EnforcedStyle']`.
        let sl = config.for_cop_owned("Style/StringLiterals");
        let double_quotes = sl.enabled().truthy()
            && sl.get("EnforcedStyle").and_then(|v| v.as_str()) == Some("double_quotes");
        let v = config.target_ruby_version();
        let lexer = if v < 3.1 {
            Lexer::Raw
        } else if v < 3.3 {
            Lexer::Control
        } else {
            Lexer::Prism
        };
        Ok(Box::new(Configured {
            double_quotes,
            lexer,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Finder {
            file,
            double_quotes: self.double_quotes,
            lexer: self.lexer,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Finder<'a, 'f> {
    file: &'a super::FileContext<'f>,
    double_quotes: bool,
    lexer: Lexer,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Finder<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}

impl Finder<'_, '_> {
    fn check(&mut self, node: &CallNode<'_>) {
        if !METHODS.contains(&node.name().as_slice()) {
            return;
        }
        let Some(args) = node.arguments() else {
            return;
        };
        let Some(first) = args.arguments().iter().next() else {
            return;
        };
        let Some(re) = first.as_regular_expression_node() else {
            return;
        };
        // `regopt.children.empty?`: nothing after the closing delimiter.
        if re.closing_loc().as_slice().len() > 1 {
            return;
        }
        let source = self.file.source;
        // A binary source's characters are its bytes (as Latin-1 here, and
        // back to bytes in the correction).
        let binary = source.encoding().is_binary();
        let decode = |bytes: &[u8]| -> String {
            if binary {
                bytes.iter().map(|&b| b as char).collect()
            } else {
                source.decode_bytes(bytes).into_owned()
            }
        };
        let content = match self.lexer {
            Lexer::Prism => {
                let loc = re.location();
                let raw = &source.raw[loc.start() as usize..loc.end() as usize];
                match lf_unescaped(raw, source.encoding().name) {
                    Some(bytes) => decode(&bytes),
                    None => decode(re.unescaped()).replace("\r\n", "\n"),
                }
            }
            lexer => {
                let open = re.opening_loc();
                let (cb, ce) = (open.end() as usize, re.closing_loc().start() as usize);
                let raw = decode(&source.raw[cb..ce]);
                let term = re.closing_loc().as_slice().first().copied().unwrap_or(b'/');
                old_lexer_content(&raw, term as char, lexer, binary)
            }
        };
        if content == " " {
            return;
        }
        let loc = re.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let src = if binary {
            decode(&source.raw[begin..end]).replace("\r\n", "\n")
        } else {
            source.text(begin, end).into_owned()
        };
        if !deterministic(&src) {
            return;
        }
        let prefer = preferred_argument(&content, self.double_quotes);
        let message = format!("Use string `{prefer}` as argument instead of regexp `{src}`.");
        // `format(MSG, prefer:, current: regexp_node.source)`: in a binary
        // source both are binary strings, and `format` of one with
        // non-ASCII bytes returns a binary string flagged 7-bit.
        let (message, message_state) = if binary && !message.is_ascii() {
            let bytes: Vec<u8> = message.chars().map(|c| c as u32 as u8).collect();
            (
                crate::rstring::spell(&bytes),
                Some(crate::rstring::State::FORMATTED_BINARY),
            )
        } else {
            (message, None)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: if binary {
                    prefer.chars().map(|c| c as u32 as u8).collect()
                } else {
                    prefer.into_bytes()
                },
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// Prism's `unescaped` for a regexp literal whose source holds a CRLF, as
/// Parser sees it: its buffer turns CRLF into LF before lexing, which
/// changes escapes such as `\C-\<CRLF>` (a control LF, not CR). `None`
/// when there is no CRLF (the node's own `unescaped` is right then) or the
/// LF source does not reparse as one regexp.
fn lf_unescaped(raw: &[u8], encoding: &str) -> Option<Vec<u8>> {
    if !raw.windows(2).any(|w| w == b"\r\n") {
        return None;
    }
    let mut lf = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n') {
            i += 1;
            continue;
        }
        lf.push(raw[i]);
        i += 1;
    }
    let opts = ruby_prism::Options::default()
        .encoding(encoding)
        .encoding_locked(true)
        .partial_script(true)
        .build();
    let result = ruby_prism::parse_with_options(&lf, &opts);
    if result.errors().next().is_some() {
        return None;
    }
    let program = result.node();
    let program = program.as_program_node()?;
    let body = program.statements().body();
    let mut it = body.iter();
    let node = it.next()?;
    if it.next().is_some() {
        return None;
    }
    let re = node.as_regular_expression_node()?;
    Some(re.unescaped().to_vec())
}

/// `DETERMINISTIC_REGEX.match?(source)`:
/// `\A(?:[\w\s\-,"'!#%&<>=;:`~/]|\\[^AbBdDgGhHkpPRwWXsSzZ0-9])+\Z`, where
/// `\w` and `\s` are ASCII (`[a-zA-Z0-9_]`, `[ \t\n\v\f\r]`).
pub fn deterministic(source: &str) -> bool {
    // `\Z` also matches before a final newline.
    let s = source.strip_suffix('\n').unwrap_or(source);
    let mut chars = s.chars();
    let mut any = false;
    while let Some(c) = chars.next() {
        any = true;
        let plain = c.is_ascii_alphanumeric()
            || matches!(
                c,
                '_' | ' '
                    | '\t'
                    | '\n'
                    | '\x0b'
                    | '\x0c'
                    | '\r'
                    | '-'
                    | ','
                    | '"'
                    | '\''
                    | '!'
                    | '#'
                    | '%'
                    | '&'
                    | '<'
                    | '>'
                    | '='
                    | ';'
                    | ':'
                    | '`'
                    | '~'
                    | '/'
            );
        if plain {
            continue;
        }
        if c != '\\' {
            return false;
        }
        // The backslash alternative (`\\` itself is not in the class, so a
        // backslash always starts an escape).
        match chars.next() {
            Some(e) if !(e.is_ascii_digit() || "AbBdDgGhHkpPRwWXsSzZ".contains(e)) => {}
            _ => return false,
        }
    }
    any
}

/// A regexp's `content` as the Parser gem's lexer for Ruby < 3.3 builds it
/// from the source between the delimiters (`term` is the closing one):
/// line continuations dropped, an escaped terminator unescaped unless it is
/// one of `$()*+.<>?[\]^{|}`, control and meta escapes per `lexer` (their
/// whole token, which may hold an escaped terminator, kept as written less
/// escaped newlines up to 3.0), every other escape kept. A `binary`
/// source's characters are its bytes.
pub fn old_lexer_content(raw: &str, term: char, lexer: Lexer, binary: bool) -> String {
    let raw = raw.replace("\r\n", "\n");
    let chars: Vec<char> = raw.chars().collect();
    let mut out = String::with_capacity(raw.len());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c != '\\' || i + 1 >= chars.len() {
            out.push(c);
            i += 1;
            continue;
        }
        let e = chars[i + 1];
        if e == '\n' {
            i += 2;
            continue;
        }
        if e == term && !"$()*+.<>?[\\]^{|}".contains(e) {
            out.push(e);
            i += 2;
            continue;
        }
        if lexer == Lexer::Control {
            if let Some((cp, next)) = meta_ctrl_escape(&chars, i + 1, binary) {
                out.push(char::from_u32(cp).expect("a byte"));
                i = next;
                continue;
            }
        } else if let Some((_, next)) = meta_ctrl_escape(&chars, i + 1, true) {
            // The escape's token as written, less escaped newlines (it may
            // hold an escaped terminator, which stays escaped).
            let tok: String = chars[i..next].iter().collect();
            out.push_str(&tok.replace("\\\n", ""));
            i = next;
            continue;
        }
        out.push(c);
        out.push(e);
        i += 2;
    }
    out
}

/// The Ruby 3.1/3.2 lexer's value for a control or meta escape whose
/// letter (`c`, `C`, `M` or `m` after the backslash) is at `at`, and the
/// index after it. The Parser gem's grammar:
///
/// * `( 'C-' | 'c' ) escaped_nl? maybe_escaped_ctrl_char`;
/// * `'M-' escaped_nl? maybe_escaped_char`, then `| 0x80`;
/// * `( ( 'C-' | 'c' ) escaped_nl? '\M-' | 'M-\' escaped_nl? ( 'C-' | 'c' ) )
///   escaped_nl? maybe_escaped_ctrl_char`, then `| 0x80`;
/// * `\m` is a plain `m`.
///
/// `maybe_escaped_ctrl_char` is `?` (0x7f) or a [`maybe_escaped_char`]
/// masked with 0x9f. `None` for what Parser rejects (`\C` or `\M` without
/// `-`, `\M-\C` or `\C-\M` without `-`, `\u`, a raw control character, the
/// end of the literal) and, unless the source is `binary` (characters are
/// bytes then), for a non-ASCII character or result, which Parser rejects
/// too (an invalid multibyte character in the regexp); the runner reports
/// those as `Lint/Syntax`.
pub fn meta_ctrl_escape(chars: &[char], at: usize, binary: bool) -> Option<(u32, usize)> {
    let at_str = |j: usize, s: &str| {
        s.chars()
            .enumerate()
            .all(|(k, c)| chars.get(j + k) == Some(&c))
    };
    // `escaped_nl?`
    let nl = |j: usize| if at_str(j, "\\\n") { j + 2 } else { j };
    // `( 'C-' | 'c' )` at `j`: the index after it.
    let ctrl_prefix = |j: usize| match chars.get(j) {
        Some('c') => Some(j + 1),
        Some('C') if chars.get(j + 1) == Some(&'-') => Some(j + 2),
        _ => None,
    };
    let (value, next) = match chars.get(at)? {
        'm' => return Some(('m' as u32, at + 1)),
        'c' | 'C' => {
            let j = nl(ctrl_prefix(at)?);
            if at_str(j, "\\M-") {
                let (v, next) = ctrl_char(chars, nl(j + 3), binary)?;
                (v | 0x80, next)
            } else if chars[at] == 'C' && at_str(j, "\\M") {
                return None;
            } else {
                ctrl_char(chars, j, binary)?
            }
        }
        'M' if chars.get(at + 1) == Some(&'-') => {
            let j = at + 2;
            let compound = if chars.get(j) == Some(&'\\') {
                ctrl_prefix(nl(j + 1))
            } else {
                None
            };
            if let Some(k) = compound {
                let (v, next) = ctrl_char(chars, nl(k), binary)?;
                (v | 0x80, next)
            } else if at_str(j, "\\C") {
                return None;
            } else {
                let (v, hex, next) = maybe_escaped_char(chars, nl(j), binary)?;
                // Upstream quirk: the hex form is also masked as a control
                // character (`\M-\x41` is "\x81").
                let v = if hex { v & 0x9f } else { v };
                (v | 0x80, next)
            }
        }
        _ => return None,
    };
    if !binary && value >= 0x80 {
        return None;
    }
    Some((value, next))
}

/// `maybe_escaped_ctrl_char` at `j`: `?` is 0x7f, anything else a
/// [`maybe_escaped_char`] masked with 0x9f.
fn ctrl_char(chars: &[char], j: usize, binary: bool) -> Option<(u32, usize)> {
    if chars.get(j) == Some(&'?') {
        return Some((0x7f, j + 1));
    }
    let (v, _, next) = maybe_escaped_char(chars, j, binary)?;
    Some((v & 0x9f, next))
}

/// `maybe_escaped_char` at `j`: `\x` with one or two hex digits
/// (`encode_escaped_char` reads the token's last two characters, so a
/// single digit gives `"x4".to_i(16)`, 0), `\` and any character (through
/// `ESCAPES`; `\u` is an error), or any other character (a control
/// character other than tab, LF, VT, FF and CR is an error). The value,
/// whether it was the hex form, and the index after it.
fn maybe_escaped_char(chars: &[char], j: usize, binary: bool) -> Option<(u32, bool, usize)> {
    let byte = |c: char| -> Option<u32> {
        let c = c as u32;
        (c < 0x80 || (binary && c <= 0xff)).then_some(c)
    };
    let x = *chars.get(j)?;
    if x != '\\' {
        let v = byte(x)?;
        if matches!(v, 0..=8 | 14..=31) {
            return None;
        }
        return Some((v, false, j + 1));
    }
    let y = *chars.get(j + 1)?;
    let hex = |k: usize| chars.get(k).is_some_and(|c| c.is_ascii_hexdigit());
    if y == 'x' && hex(j + 2) {
        return Some(if hex(j + 3) {
            let digits: String = chars[j + 2..j + 4].iter().collect();
            (u32::from_str_radix(&digits, 16).ok()?, true, j + 4)
        } else {
            (0, true, j + 3)
        });
    }
    let v = match y {
        'u' | 'U' => return None,
        'a' => 0x07,
        'b' => 0x08,
        'e' => 0x1b,
        'f' => 0x0c,
        'n' => 0x0a,
        'r' => 0x0d,
        's' => 0x20,
        't' => 0x09,
        'v' => 0x0b,
        y => byte(y)?,
    };
    Some((v, false, j + 2))
}

/// `STR_SPECIAL_CHARS`: the escapes `replacement` keeps.
fn special_escape(c: char) -> bool {
    matches!(
        c,
        'a' | 'c'
            | 'C'
            | 'e'
            | 'f'
            | 'M'
            | 'n'
            | '"'
            | '\''
            | '\\'
            | 't'
            | 'b'
            | 'r'
            | 'u'
            | 'v'
            | 'x'
            | '0'..='7'
    )
}

/// `replacement(regexp_node)`: pairs each backslash with the next
/// character and drops the backslash unless the pair is a string escape;
/// a trailing lone backslash is lost.
fn replacement(content: &str) -> String {
    let mut out = String::with_capacity(content.len());
    let mut pending = false;
    for c in content.chars() {
        if !pending && c == '\\' {
            pending = true;
        } else if pending {
            pending = false;
            if special_escape(c) {
                out.push('\\');
            }
            out.push(c);
        } else {
            out.push(c);
        }
    }
    out
}

/// `preferred_argument(regexp_node)`: the string literal, quotes included.
pub fn preferred_argument(content: &str, enforce_double_quotes: bool) -> String {
    let mut arg = replacement(content);
    let quote;
    if arg.contains('"') {
        arg = arg.replace('\'', "\\'").replace("\\\"", "\"");
        quote = '\'';
    } else if arg.contains("\\'") {
        arg = escape_unescaped_single_quotes(&arg);
        quote = '\'';
    } else if arg.contains('\'') {
        arg = arg.replace('\'', "\\'");
        quote = '\'';
    } else if arg.contains('\\') {
        quote = '"';
    } else {
        quote = if enforce_double_quotes { '"' } else { '\'' };
    }
    if quote == '"' {
        // `escape_interpolation_like_text`: `#(?=[{$@])` becomes `\#`.
        let mut escaped = String::with_capacity(arg.len());
        let mut it = arg.chars().peekable();
        while let Some(c) = it.next() {
            if c == '#' && matches!(it.peek(), Some('{' | '$' | '@')) {
                escaped.push('\\');
            }
            escaped.push(c);
        }
        arg = escaped;
    }
    format!("{quote}{arg}{quote}")
}

/// `gsub(/(?<!\\)((?:\\\\)*)'/) { "#{$1}\\'" }`: a quote preceded by an
/// even number of backslashes (itself not preceded by one) gets one more.
fn escape_unescaped_single_quotes(s: &str) -> String {
    static RE: std::sync::OnceLock<onig::Regex> = std::sync::OnceLock::new();
    let re = RE.get_or_init(|| onig::Regex::new(r"(?<!\\)((?:\\\\)*)'").expect("valid regex"));
    re.replace_all(s, |caps: &onig::Captures<'_>| {
        format!("{}\\'", caps.at(1).unwrap_or(""))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn style_redundant_regexp_argument_preferred() {
        assert_eq!(preferred_argument("f", false), "'f'");
        assert_eq!(preferred_argument("f", true), "\"f\"");
        assert_eq!(preferred_argument("\"''", false), r#"'"\'\''"#);
        assert_eq!(preferred_argument("'", false), r"'\''");
        assert_eq!(preferred_argument(r"\'", false), r"'\''");
        assert_eq!(preferred_argument(r"\\'", false), r"'\\\''");
        assert_eq!(preferred_argument(r"\n#{", false), r#""\n\#{""#);
        assert_eq!(preferred_argument(r"a\-b", false), "'a-b'");
        assert!(deterministic("/f/"));
        assert!(deterministic("%r!f!"));
        assert!(!deterministic("%r{f}"));
        assert!(!deterministic(r"/\d/"));
        assert!(!deterministic("/é/"));
        assert!(deterministic(r"/\é/"));
    }

    #[test]
    fn style_redundant_regexp_argument_meta_ctrl() {
        let c = |s: &str, bin: bool| old_lexer_content(s, '/', Lexer::Control, bin);
        assert_eq!(c(r"\C-\cA", false), "\x03A");
        assert_eq!(c(r"\c\M", false), "\r");
        assert_eq!(c(r"\m", false), "m");
        assert_eq!(c(r"\M-a", false), r"\M-a");
        assert_eq!(c(r"\M-a", true), "\u{e1}");
        assert_eq!(c(r"\M-\x41", true), "\u{81}");
        assert_eq!(c(r"\M-\\", true), "\u{dc}");
        assert_eq!(c(r"\c\M-?", true), "\u{ff}");
        assert_eq!(c(r"\M-\c\M-a", true), "\u{8d}-a");
        assert_eq!(c("\\M-\\\n\\ca", true), "\u{e3}a");
        assert_eq!(old_lexer_content(r"\c\/", '/', Lexer::Raw, false), r"\c\/");
    }
}
