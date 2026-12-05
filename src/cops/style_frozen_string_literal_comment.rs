//! `Style/FrozenStringLiteralComment`, on `processed_source.tokens` and
//! `processed_source.lines` (no AST).
//!
//! Upstream (rubocop 1.92.3) reads the file's leading comment lines (the
//! lines before the first non-comment token, `FrozenStringLiteral#
//! leading_comment_lines`) through `RuboCop::MagicComment`, ported privately
//! in [`magic_comment`] with upstream's regexps on Oniguruma
//! ([`crate::config::regex`]). Quirks reproduced:
//!
//! * The offense for `never` and for a disabled comment (`always_true`) is
//!   on the first *token* whose text is a frozen string literal magic
//!   comment, found over every token (strings included). When the leading
//!   lines specify it but no token does (the comment sits inside an
//!   `=begin`/`=end` block), upstream raises `NoMethodError` (`nil.pos`);
//!   a token whose text is not valid UTF-8 (a `"\xff"` literal) met before
//!   a match raises `ArgumentError`. Both are reported as cop errors.
//! * A comment after a UTF-8 BOM is not seen (the BOM is part of line 1).
//! * `processed_source.lines` stops at an `__END__` line after the last
//!   token (only matters for comment-only files).
//! * `range_with_surrounding_space(side: :right)` removes every following
//!   newline, so the blank lines after a removed comment go too.
//! * A missing comment is reported on the file's first character
//!   (`source_range(buffer, 0, 0)` has length 1; a leading CRLF is one).

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::tokens::Token;
use std::borrow::Cow;

pub const COP_NAME: &str = "Style/FrozenStringLiteralComment";

const MSG_MISSING_TRUE: &str = "Missing magic comment `# frozen_string_literal: true`.";
const MSG_MISSING: &str = "Missing frozen string literal comment.";
const MSG_UNNECESSARY: &str = "Unnecessary frozen string literal comment.";
const MSG_DISABLED: &str = "Frozen string literal comment must be set to `true`.";
const FROZEN_STRING_LITERAL_ENABLED: &str = "# frozen_string_literal: true";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FrozenStringLiteralComment),
    notes: "Verified 0 diffs: spec corpus (65), 5 src + 5 default repos with own config (484), EnforcedStyle always/always_true/never x target Ruby 2.7 and 3.4 (Prism) on 5 src repos, 69 adversarial files at 2.7/3.2/3.3/3.4 (CRLF, `\\r\\r\\n`, BOM, =begin at EOF, emacs/vim, shebang, __END__, `# encoding: binary` with non-UTF-8 bytes), cop errors included. -a/-A identical on spec corpus, adversarial files, sinatra and rubocop-rspec under every style. Only an unknown EnforcedStyle goes to the bridge. Reproduces upstream's NoMethodError/ArgumentError when the comment is only inside =begin/=end",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FrozenStringLiteralComment;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Always,
    AlwaysTrue,
    Never,
}

struct Settings {
    style: Style,
}

impl super::NativeCop for FrozenStringLiteralComment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::Always,
            Some(v) => match v.as_str() {
                Some("always") => Style::Always,
                Some("always_true") => Style::AlwaysTrue,
                Some("never") => Style::Never,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        Ok(Box::new(Settings { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// An exception upstream raises in `on_new_investigation`.
enum Raise {
    /// `nil.pos`: no token is a frozen string literal comment.
    NoComment,
    /// A regexp matched against a token text with invalid UTF-8.
    InvalidByteSequence,
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let cx = Cx::new(file);
        if cx.tokens.is_empty() {
            return Vec::new();
        }
        let result = match self.style {
            Style::Never => cx.ensure_no_comment(),
            Style::AlwaysTrue => cx.ensure_enabled_comment(),
            Style::Always => Ok(cx.ensure_comment()),
        };
        match result {
            Ok(offense) => offense.into_iter().collect(),
            Err(raise) => {
                let (class, message) = match raise {
                    Raise::NoComment => ("NoMethodError", "undefined method `pos' for nil"),
                    Raise::InvalidByteSequence => {
                        ("ArgumentError", "invalid byte sequence in UTF-8")
                    }
                };
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: None,
                    column: None,
                    class: class.into(),
                    message: message.into(),
                });
                Vec::new()
            }
        }
    }
}

struct Cx<'f, 'a> {
    file: &'f super::FileContext<'a>,
    tokens: &'f crate::tokens::Tokens<'a>,
    raw: &'f [u8],
    binary: bool,
}

impl<'f, 'a> Cx<'f, 'a> {
    fn new(file: &'f super::FileContext<'a>) -> Self {
        Cx {
            file,
            tokens: file.tokens(),
            raw: &file.source.raw,
            binary: file.source.encoding().is_binary(),
        }
    }

    fn ensure_no_comment(&self) -> Result<Option<Offense>, Raise> {
        if !self.frozen_string_literal_comment_exists() {
            return Ok(None);
        }
        self.unnecessary_comment_offense().map(Some)
    }

    fn ensure_comment(&self) -> Option<Offense> {
        if self.frozen_string_literal_comment_exists() {
            return None;
        }
        Some(self.missing_offense(MSG_MISSING))
    }

    fn ensure_enabled_comment(&self) -> Result<Option<Offense>, Raise> {
        let lines = self.leading_comment_lines();
        let comments: Vec<_> = lines.iter().map(|l| magic_comment::parse(l)).collect();
        // `frozen_string_literal_specified?`, then
        // `frozen_string_literals_enabled?` (the target Ruby version is
        // always known, and the first specifying comment decides).
        match comments
            .iter()
            .find(|c| c.frozen_string_literal_specified())
        {
            Some(c) if c.frozen_string_literal_true() => Ok(None),
            Some(_) => self.disabled_offense().map(Some),
            None => Ok(Some(self.missing_offense(MSG_MISSING_TRUE))),
        }
    }

    /// `FrozenStringLiteral#frozen_string_literal_comment_exists?`.
    fn frozen_string_literal_comment_exists(&self) -> bool {
        self.leading_comment_lines()
            .iter()
            .any(|l| magic_comment::parse(l).valid_literal_value())
    }

    /// `FrozenStringLiteral#leading_comment_lines`.
    fn leading_comment_lines(&self) -> Vec<Cow<'f, str>> {
        let toks = self.tokens.as_slice();
        let count = match toks.iter().find(|t| !t.comment()) {
            Some(t) => self.tokens.line(t) - 1,
            None => self.processed_line_count(),
        };
        (0..count).map(|i| self.line(i)).collect()
    }

    /// `processed_source.lines.size`: `Buffer#source_lines`, cut at an
    /// `__END__` line after the last token's line.
    fn processed_line_count(&self) -> usize {
        let all = self.file.source.line_count();
        let last_token_line = self
            .tokens
            .as_slice()
            .last()
            .map_or(all, |t| self.tokens.line(t));
        (last_token_line..all)
            .find(|&i| self.file.source.line_bytes(i).as_ref() == b"__END__")
            .unwrap_or(all)
    }

    /// Line `line0` of `processed_source.lines`, as text the regexps can
    /// read (see [`Self::as_text`]).
    fn line(&self, line0: usize) -> Cow<'f, str> {
        match self.file.source.line_bytes(line0) {
            Cow::Borrowed(b) => self.as_text(b).unwrap_or(Cow::Borrowed("")),
            Cow::Owned(b) => {
                Cow::Owned(self.as_text(&b).map(|c| c.into_owned()).unwrap_or_default())
            }
        }
    }

    /// Bytes of the buffer as UTF-8 text for upstream's regexps: in a
    /// binary (ASCII-8BIT) source a byte above 0x7F is neither alphanumeric
    /// nor a space, which `\x01` stands for. `None`: invalid UTF-8 (Ruby's
    /// `valid_encoding?` is false, and matching it raises).
    fn as_text<'b>(&self, bytes: &'b [u8]) -> Option<Cow<'b, str>> {
        if self.binary && !bytes.is_ascii() {
            let mapped: String = bytes
                .iter()
                .map(|&b| if b < 0x80 { b as char } else { '\x01' })
                .collect();
            return Some(Cow::Owned(mapped));
        }
        std::str::from_utf8(bytes).ok().map(Cow::Borrowed)
    }

    fn token_text(&self, t: &Token) -> Option<String> {
        self.as_text(&self.tokens.text(t)).map(|c| c.into_owned())
    }

    /// `frozen_string_literal_comment`: the first token (of all of them)
    /// whose text specifies the frozen string literal.
    fn frozen_string_literal_comment(&self) -> Result<(&'f Token, String), Raise> {
        for t in self.tokens.as_slice() {
            let Some(text) = self.token_text(t) else {
                return Err(Raise::InvalidByteSequence);
            };
            if magic_comment::parse(&text).frozen_string_literal_specified() {
                return Ok((t, text));
            }
        }
        Err(Raise::NoComment)
    }

    /// `last_special_comment`: the shebang and/or encoding comment that the
    /// inserted comment goes after.
    fn last_special_comment(&self) -> Option<&'f Token> {
        let toks = self.tokens.as_slice();
        let mut token = None;
        let mut i = 0;
        if self.tokens.text(&toks[0]).starts_with(b"#!") {
            token = Some(&toks[0]);
            i = 1;
        }
        if let Some(next) = toks.get(i)
            && let Some(text) = self.token_text(next)
            && magic_comment::parse(&text).encoding_specified()
        {
            token = Some(next);
        }
        token
    }

    fn offense(&self, begin: usize, end: usize, message: &str, corrector: Corrector) -> Offense {
        Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        }
    }

    /// `missing_offense` / `missing_true_offense`, corrected by
    /// `insert_comment`.
    fn missing_offense(&self, message: &str) -> Offense {
        let mut c = Corrector::new(self.raw.len());
        let _ = match self.last_special_comment() {
            Some(t) => {
                let (b, e) = self.line_range(self.tokens.line(t) - 1);
                c.insert_after(b, e, format!("\n{FROZEN_STRING_LITERAL_ENABLED}"))
            }
            None => c.insert_before(
                0,
                self.raw.len(),
                format!("{FROZEN_STRING_LITERAL_ENABLED}\n"),
            ),
        };
        // `source_range(buffer, 0, 0)`: the first character (length 1).
        let end = super::util::byte_at_char(self.file.source, 1);
        self.offense(0, end, message, c)
    }

    /// `unnecessary_comment_offense`, corrected by `remove_comment`.
    fn unnecessary_comment_offense(&self) -> Result<Offense, Raise> {
        let (t, _) = self.frozen_string_literal_comment()?;
        let mut c = Corrector::new(self.raw.len());
        let _ = c.remove(t.begin, self.surrounding_space_right(t.end));
        Ok(self.offense(t.begin, t.end, MSG_UNNECESSARY, c))
    }

    /// `disabled_offense`, corrected by `enable_comment`.
    fn disabled_offense(&self) -> Result<Offense, Raise> {
        let (t, text) = self.frozen_string_literal_comment()?;
        let mut c = Corrector::new(self.raw.len());
        let (b, e) = self.line_range(self.tokens.line(t) - 1);
        let _ = c.replace(
            b,
            e,
            magic_comment::parse(&text).new_frozen_string_literal_true(),
        );
        Ok(self.offense(t.begin, t.end, MSG_DISABLED, c))
    }

    /// `range_with_surrounding_space(range, side: :right)`'s end: spaces
    /// and tabs, then every newline (a CRLF is one newline in the buffer).
    fn surrounding_space_right(&self, mut pos: usize) -> usize {
        let raw = self.raw;
        while matches!(raw.get(pos), Some(b' ' | b'\t')) {
            pos += 1;
        }
        loop {
            if raw.get(pos) == Some(&b'\n') {
                pos += 1;
            } else if raw.get(pos) == Some(&b'\r') && raw.get(pos + 1) == Some(&b'\n') {
                pos += 2;
            } else {
                return pos;
            }
        }
    }

    /// `buffer.line_range(line)` for the 0-based `line0`, in raw bytes: up
    /// to the line's LF (before the CR of a CRLF), or the end of the file.
    fn line_range(&self, line0: usize) -> (usize, usize) {
        let index = self.file.source.line_index();
        let start = index.line_start(line0);
        let end = match self.raw[start..].iter().position(|&b| b == b'\n') {
            Some(i) => {
                let lf = start + i;
                if lf > start && self.raw[lf - 1] == b'\r' {
                    lf - 1
                } else {
                    lf
                }
            }
            None => self.raw.len(),
        };
        (start, end)
    }
}

/// The parts of `RuboCop::MagicComment` (lib/rubocop/magic_comment.rb) this
/// cop uses, on upstream's regexps.
mod magic_comment {
    use std::sync::OnceLock;

    const TOKEN: &str = r"(?<token>[[:alnum:]\-_]+)";
    const FROZEN_STRING_LITERAL: &str = "frozen[_-]string[_-]literal";
    const ENCODING: &str = "(?:en)?coding";

    fn lazy(
        cell: &'static OnceLock<onig::Regex>,
        source: impl FnOnce() -> String,
        options: i64,
    ) -> &'static onig::Regex {
        cell.get_or_init(|| {
            crate::config::regex::compile(&source(), options).expect("built-in regexp")
        })
    }

    /// `EmacsComment::REGEXP`.
    fn emacs_regexp() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        lazy(&C, || r"-\*-(?<token>.+)-\*-".into(), 0)
    }

    /// `VimComment::REGEXP`.
    fn vim_regexp() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        lazy(&C, || r"#\s*vim:\s*(?<token>.+)".into(), 0)
    }

    /// `SimpleComment#extract_frozen_string_literal`'s regexp.
    fn simple_frozen() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        lazy(
            &C,
            || format!(r"\A\s*#\s*{FROZEN_STRING_LITERAL}:\s*{TOKEN}\s*\z"),
            1,
        )
    }

    /// `SimpleComment#encoding`'s regexp.
    fn simple_encoding() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        lazy(
            &C,
            || {
                format!(
                    r"\A\s*\#\s*(frozen_string_literal:\s*(true|false))?\s*{ENCODING}: ({TOKEN})"
                )
            },
            1,
        )
    }

    /// `EditorComment#match`'s pattern for Emacs `frozen_string_literal`.
    fn emacs_frozen() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        lazy(
            &C,
            || format!(r"\A{FROZEN_STRING_LITERAL}\s*:\s*{TOKEN}\z"),
            0,
        )
    }

    /// `EditorComment#match`'s pattern for Emacs `encoding`.
    fn emacs_encoding() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        lazy(&C, || format!(r"\A{ENCODING}\s*:\s*{TOKEN}\z"), 0)
    }

    /// `EditorComment#match`'s pattern for Vim `encoding`.
    fn vim_encoding() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        lazy(&C, || format!(r"\Afileencoding\s*=\s*{TOKEN}\z"), 0)
    }

    /// `comment[pattern, :token]` (the only capture of each pattern above,
    /// unnamed groups not capturing next to a named one).
    fn extract<'s>(re: &onig::Regex, s: &'s str) -> Option<&'s str> {
        re.captures(s).and_then(|c| c.at(1))
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Kind {
        Emacs,
        Vim,
        Simple,
    }

    /// The `frozen_string_literal` value: `true`/`false` in any case, or
    /// the string as written.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum Value {
        True,
        False,
        Other,
    }

    pub struct MagicComment<'s> {
        comment: &'s str,
        kind: Kind,
    }

    /// `MagicComment.parse`.
    pub fn parse(comment: &str) -> MagicComment<'_> {
        let kind = if emacs_regexp().find(comment).is_some() {
            Kind::Emacs
        } else if vim_regexp().find(comment).is_some() {
            Kind::Vim
        } else {
            Kind::Simple
        };
        MagicComment { comment, kind }
    }

    /// Ruby's `String#strip` (whitespace and NUL).
    fn strip(s: &str) -> &str {
        s.trim_matches(|c| matches!(c, '\0' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' '))
    }

    /// Ruby's `String#split(sep)`: trailing empty fields are dropped.
    fn split<'s>(s: &'s str, sep: &str) -> Vec<&'s str> {
        let mut v: Vec<&str> = s.split(sep).collect();
        while v.last().is_some_and(|f| f.is_empty()) {
            v.pop();
        }
        v
    }

    impl<'s> MagicComment<'s> {
        /// `EditorComment#tokens`.
        fn tokens(&self) -> Vec<&'s str> {
            let (re, sep) = match self.kind {
                Kind::Emacs => (emacs_regexp(), ";"),
                _ => (vim_regexp(), ", "),
            };
            let body = extract(re, self.comment).unwrap_or("");
            split(body, sep).into_iter().map(strip).collect()
        }

        /// `EditorComment#match` (the value, not yet downcased).
        fn editor_match(&self, re: &onig::Regex) -> Option<&'s str> {
            self.tokens().into_iter().find_map(|t| extract(re, t))
        }

        /// `#frozen_string_literal`.
        pub fn frozen_string_literal(&self) -> Option<Value> {
            let setting = match self.kind {
                Kind::Vim => return None,
                Kind::Emacs => self.editor_match(emacs_frozen())?,
                Kind::Simple => extract(simple_frozen(), self.comment)?,
            };
            // `setting.downcase`: no non-ASCII letter downcases into
            // `true`/`false`.
            Some(if setting.eq_ignore_ascii_case("true") {
                Value::True
            } else if setting.eq_ignore_ascii_case("false") {
                Value::False
            } else {
                Value::Other
            })
        }

        /// `#frozen_string_literal_specified?`.
        pub fn frozen_string_literal_specified(&self) -> bool {
            self.frozen_string_literal().is_some()
        }

        /// `#frozen_string_literal?`.
        pub fn frozen_string_literal_true(&self) -> bool {
            self.frozen_string_literal() == Some(Value::True)
        }

        /// `#valid_literal_value?`.
        pub fn valid_literal_value(&self) -> bool {
            matches!(
                self.frozen_string_literal(),
                Some(Value::True | Value::False)
            )
        }

        /// `#encoding_specified?`.
        pub fn encoding_specified(&self) -> bool {
            match self.kind {
                Kind::Emacs => self.editor_match(emacs_encoding()).is_some(),
                Kind::Vim => self.tokens().len() > 1 && self.editor_match(vim_encoding()).is_some(),
                Kind::Simple => simple_encoding().find(self.comment).is_some(),
            }
        }

        /// `#new_frozen_string_literal(true)` (only reached for a comment
        /// that specifies the frozen string literal, so never a Vim one).
        pub fn new_frozen_string_literal_true(&self) -> &'static str {
            match self.kind {
                Kind::Emacs => "# -*- frozen_string_literal: true -*-",
                _ => "# frozen_string_literal: true",
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn simple() {
            assert!(parse("# frozen_string_literal: true").frozen_string_literal_true());
            assert!(parse("  #Frozen-String_literal:   FALSE  ").valid_literal_value());
            assert!(!parse("# frozen_string_literal: yes").valid_literal_value());
            assert!(parse("# frozen_string_literal: yes").frozen_string_literal_specified());
            assert!(!parse("# frozen_string_literal: true foo").frozen_string_literal_specified());
            assert!(
                !parse("# frozen_string_literal:\u{3000}true").frozen_string_literal_specified()
            );
            assert!(parse("# encoding: utf-8").encoding_specified());
            assert!(parse("# frozen_string_literal: true coding: utf-8").encoding_specified());
            assert!(!parse("# encoding:utf-8").encoding_specified());
        }

        #[test]
        fn editors() {
            let e = parse("# -*- coding: utf-8; frozen_string_literal: true -*-");
            assert!(e.encoding_specified() && e.frozen_string_literal_true());
            assert!(
                !parse("# -*- Frozen_string_literal: true -*-").frozen_string_literal_specified()
            );
            assert!(
                !parse("# frozen_string_literal: true # vim: x").frozen_string_literal_specified()
            );
            assert!(!parse("# vim: fileencoding=utf-8").encoding_specified());
            assert!(parse("# vim: ft=ruby, fileencoding=utf-8").encoding_specified());
        }
    }
}
