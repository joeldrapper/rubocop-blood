//! `RuboCop::MagicComment` (lib/rubocop/magic_comment.rb): parses one
//! comment's text as an Emacs (`-*- ... -*-`), Vim (`# vim: ...`) or simple
//! (`# key: value`) magic comment, with upstream's regexps run on Onigmo
//! semantics (`[[:alnum:]]` is Unicode, `/i` folds as Onigmo folds).
//!
//! The text is the comment's source (`comment.text`) as a Ruby string in
//! the buffer's encoding; callers with a binary (ASCII-8BIT) source map each
//! non-ASCII byte to a character no regexp here matches as alphanumeric or
//! space (see [`binary_text`]).

use crate::config::regex::compile;
use onig::Regex;
use std::sync::OnceLock;

/// `MagicComment::KEYWORDS` (regexp sources).
pub const ENCODING: &str = "(?:en)?coding";
pub const FROZEN_STRING_LITERAL: &str = "frozen[_-]string[_-]literal";
pub const RBS_INLINE: &str = "rbs_inline";
pub const WARN_INDENT: &str = "warn[_-]indent";
pub const SHAREABLE_CONSTANT_VALUE: &str = "shareable[_-]constant[_-]value";
pub const TYPED: &str = "typed";
/// The keywords in `KEYWORDS` order.
pub const KEYWORDS: [&str; 6] = [
    ENCODING,
    FROZEN_STRING_LITERAL,
    RBS_INLINE,
    WARN_INDENT,
    SHAREABLE_CONSTANT_VALUE,
    TYPED,
];
/// `MagicComment::TOKEN`: the only capturing group of every pattern here.
const TOKEN: &str = r"(?<token>[[:alnum:]\-_]+)";

/// Which wrapper `MagicComment.parse` picks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Style {
    Emacs,
    Vim,
    Simple,
}

/// A regexp built from upstream's source once, with `Regexp#options` bits.
struct Re {
    cell: OnceLock<Regex>,
}

impl Re {
    const fn new() -> Re {
        Re {
            cell: OnceLock::new(),
        }
    }

    fn get(&self, source: impl FnOnce() -> String, options: i64) -> &Regex {
        self.cell
            .get_or_init(|| compile(&source(), options).expect("built-in regexp compiles"))
    }
}

/// `str[re, :token]`: the `token` capture (group 1) of the first match.
fn token<'t>(re: &Regex, text: &'t str) -> Option<&'t str> {
    re.captures(text).and_then(|c| c.at(1))
}

fn emacs_regexp() -> &'static Regex {
    static R: Re = Re::new();
    R.get(|| r"-\*-(?<token>.+)-\*-".to_string(), 0)
}

fn vim_regexp() -> &'static Regex {
    static R: Re = Re::new();
    R.get(|| r"#\s*vim:\s*(?<token>.+)".to_string(), 0)
}

/// `/\A\s*#\s*#{keyword}:\s*#{TOKEN}\s*\z/io`, SimpleComment's extractors.
fn simple_regexp(keyword: &str) -> &'static Regex {
    static R: [Re; 6] = [
        Re::new(),
        Re::new(),
        Re::new(),
        Re::new(),
        Re::new(),
        Re::new(),
    ];
    let i = KEYWORDS
        .iter()
        .position(|k| *k == keyword)
        .expect("keyword");
    R[i].get(|| format!(r"\A\s*#\s*{keyword}:\s*{TOKEN}\s*\z"), 1)
}

/// SimpleComment#encoding's regexp.
fn simple_encoding_regexp() -> &'static Regex {
    static R: Re = Re::new();
    R.get(
        || {
            format!(
                r"\A\s*\#\s*(?:frozen_string_literal:\s*(?:true|false))?\s*{ENCODING}: (?:{TOKEN})"
            )
        },
        1,
    )
}

/// EditorComment#match's `/\A#{keyword}\s*#{OPERATOR}\s*#{TOKEN}\z/`.
fn editor_regexp(keyword: &str, operator: char) -> &'static Regex {
    static EMACS: [Re; 6] = [
        Re::new(),
        Re::new(),
        Re::new(),
        Re::new(),
        Re::new(),
        Re::new(),
    ];
    static VIM_ENCODING: Re = Re::new();
    let build = || format!(r"\A{keyword}\s*{operator}\s*{TOKEN}\z");
    if operator == '=' {
        return VIM_ENCODING.get(build, 0);
    }
    let i = KEYWORDS
        .iter()
        .position(|k| *k == keyword)
        .expect("keyword");
    EMACS[i].get(build, 0)
}

/// Ruby's `String#strip` (whitespace and NUL at both ends).
fn strip(s: &str) -> &str {
    s.trim_matches(|c| matches!(c, '\0' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' '))
}

/// Ruby's `String#split(sep)` with a string separator: trailing empty
/// fields are dropped.
fn split<'t>(s: &'t str, sep: &str) -> Vec<&'t str> {
    let mut v: Vec<&str> = s.split(sep).collect();
    while v.last().is_some_and(|f| f.is_empty()) {
        v.pop();
    }
    v
}

/// Ruby's `String#downcase` on a UTF-8 string (full case mapping, no
/// context-sensitive final sigma, unlike `str::to_lowercase`).
pub fn downcase(s: &str) -> String {
    s.chars().flat_map(char::to_lowercase).collect()
}

/// Ruby's `String#upcase` on a UTF-8 string.
pub fn upcase(s: &str) -> String {
    s.chars().flat_map(char::to_uppercase).collect()
}

/// A binary (ASCII-8BIT) comment as a string the regexps here see as Ruby
/// sees the bytes: ASCII as is, every other byte one private-use character
/// (not alphanumeric, not space, no case), so character offsets are byte
/// offsets. [`binary_bytes`] maps it back.
pub fn binary_text(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|&b| {
            if b < 0x80 {
                b as char
            } else {
                char::from_u32(0xF0000 + b as u32).expect("private use")
            }
        })
        .collect()
}

/// The bytes of a [`binary_text`] string.
pub fn binary_bytes(s: &str) -> Vec<u8> {
    s.chars()
        .map(|c| {
            let u = c as u32;
            if u >= 0xF0000 {
                (u - 0xF0000) as u8
            } else {
                u as u8
            }
        })
        .collect()
}

/// `frozen_string_literal`'s value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrozenStringLiteral {
    True,
    False,
    /// Specified, but neither `true` nor `false` in any case.
    Other(String),
}

/// One parsed comment (`MagicComment.parse(text)`).
#[allow(dead_code)] // the whole API, for the magic comment cops as they are ported
pub struct MagicComment<'a> {
    comment: &'a str,
    style: Style,
}

#[allow(dead_code)]
impl<'a> MagicComment<'a> {
    /// `MagicComment.parse`.
    pub fn parse(comment: &'a str) -> MagicComment<'a> {
        let style = if emacs_regexp().find(comment).is_some() {
            Style::Emacs
        } else if vim_regexp().find(comment).is_some() {
            Style::Vim
        } else {
            Style::Simple
        };
        MagicComment { comment, style }
    }

    pub fn style(&self) -> Style {
        self.style
    }

    /// `valid?`: the text starts with `#` and specifies something.
    pub fn valid(&self) -> bool {
        self.comment.starts_with('#') && self.any()
    }

    /// `any?`.
    pub fn any(&self) -> bool {
        self.frozen_string_literal_specified()
            || self.encoding_specified()
            || self.rbs_inline_specified()
            || self.warn_indent_specified()
            || self.shareable_constant_value_specified()
            || self.typed_specified()
    }

    /// EditorComment#tokens.
    fn tokens(&self) -> Vec<&'a str> {
        let (re, sep) = match self.style {
            Style::Emacs => (emacs_regexp(), ";"),
            _ => (vim_regexp(), ", "),
        };
        token(re, self.comment)
            .map(|t| split(t, sep).into_iter().map(strip).collect())
            .unwrap_or_default()
    }

    /// EditorComment#match: the downcased value of the first token that
    /// sets `keyword`.
    fn editor_match(&self, keyword: &str) -> Option<String> {
        let op = if self.style == Style::Vim { '=' } else { ':' };
        let re = editor_regexp(keyword, op);
        self.tokens()
            .into_iter()
            .find_map(|t| token(re, t))
            .map(downcase)
    }

    /// `encoding` (downcased for editor comments, as written for simple
    /// ones).
    pub fn encoding(&self) -> Option<String> {
        match self.style {
            Style::Emacs => self.editor_match(ENCODING),
            Style::Vim => {
                if self.tokens().len() > 1 {
                    self.editor_match("fileencoding")
                } else {
                    None
                }
            }
            Style::Simple => token(simple_encoding_regexp(), self.comment).map(str::to_string),
        }
    }

    pub fn encoding_specified(&self) -> bool {
        self.encoding().is_some()
    }

    /// The extractor shared by `frozen_string_literal`, `warn_indent` and
    /// `shareable_constant_value` (none of which Vim comments have).
    fn extract(&self, keyword: &str) -> Option<String> {
        match self.style {
            Style::Emacs => self.editor_match(keyword),
            Style::Vim => None,
            Style::Simple => token(simple_regexp(keyword), self.comment).map(str::to_string),
        }
    }

    /// `frozen_string_literal`.
    pub fn frozen_string_literal(&self) -> Option<FrozenStringLiteral> {
        let setting = self.extract(FROZEN_STRING_LITERAL)?;
        Some(match downcase(&setting).as_str() {
            "true" => FrozenStringLiteral::True,
            "false" => FrozenStringLiteral::False,
            _ => FrozenStringLiteral::Other(setting),
        })
    }

    pub fn frozen_string_literal_specified(&self) -> bool {
        self.frozen_string_literal().is_some()
    }

    /// `frozen_string_literal?`.
    pub fn frozen_string_literal_enabled(&self) -> bool {
        self.frozen_string_literal() == Some(FrozenStringLiteral::True)
    }

    /// `valid_literal_value?`.
    pub fn valid_literal_value(&self) -> bool {
        matches!(
            self.frozen_string_literal(),
            Some(FrozenStringLiteral::True | FrozenStringLiteral::False)
        )
    }

    pub fn warn_indent(&self) -> Option<String> {
        self.extract(WARN_INDENT)
    }

    pub fn warn_indent_specified(&self) -> bool {
        self.warn_indent().is_some()
    }

    pub fn shareable_constant_value(&self) -> Option<String> {
        self.extract(SHAREABLE_CONSTANT_VALUE)
    }

    pub fn shareable_constant_value_specified(&self) -> bool {
        self.shareable_constant_value().is_some()
    }

    /// `valid_shareable_constant_value?`.
    pub fn valid_shareable_constant_value(&self) -> bool {
        matches!(
            self.shareable_constant_value().as_deref(),
            Some("none" | "literal" | "experimental_everything" | "experimental_copy")
        )
    }

    /// `extract_rbs_inline_value` (simple comments only).
    fn rbs_inline_value(&self) -> Option<&'a str> {
        match self.style {
            Style::Simple => token(simple_regexp(RBS_INLINE), self.comment),
            _ => None,
        }
    }

    /// `rbs_inline_specified?` (`valid_rbs_inline_value?`).
    pub fn rbs_inline_specified(&self) -> bool {
        matches!(self.rbs_inline_value(), Some("enabled" | "disabled"))
    }

    /// `typed` (simple comments only).
    pub fn typed(&self) -> Option<&'a str> {
        match self.style {
            Style::Simple => token(simple_regexp(TYPED), self.comment),
            _ => None,
        }
    }

    pub fn typed_specified(&self) -> bool {
        self.typed().is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn styles_and_values() {
        let c = MagicComment::parse("# -*- encoding: ASCII-8BIT; frozen-string-literal: TRUE -*-");
        assert_eq!(c.style(), Style::Emacs);
        assert_eq!(c.encoding().as_deref(), Some("ascii-8bit"));
        assert!(c.frozen_string_literal_enabled());
        assert!(c.valid());

        let c = MagicComment::parse("# vim: filetype=ruby, fileencoding=UTF-8");
        assert_eq!(c.style(), Style::Vim);
        assert_eq!(c.encoding().as_deref(), Some("utf-8"));
        assert!(!MagicComment::parse("# vim: fileencoding=utf-8").valid());

        let c = MagicComment::parse("# Frozen_String-Literal: yes  ");
        assert_eq!(
            c.frozen_string_literal(),
            Some(FrozenStringLiteral::Other("yes".into()))
        );
        assert!(MagicComment::parse("# frozen_string_literal: true # encoding: utf-8").valid());
        assert!(MagicComment::parse("# ENCODING: utf-8 and more").valid());
        assert!(!MagicComment::parse("# encoding:utf-8").valid());
        assert!(MagicComment::parse("# typed: strict").valid());
        assert!(MagicComment::parse("# rbs_inline: enabled").valid());
        assert!(!MagicComment::parse("# rbs_inline: Enabled").valid());
        assert!(!MagicComment::parse("#!/usr/bin/env ruby").valid());
        assert!(!MagicComment::parse(" # typed: true").valid());
        // Onigmo folds U+017F LATIN SMALL LETTER LONG S to `s` under /i.
        assert!(MagicComment::parse("# \u{17f}hareable_constant_value: none").valid());
        // `[[:alnum:]]` is Unicode.
        assert_eq!(
            MagicComment::parse("# typed: \u{e9}t\u{e9}").typed(),
            Some("\u{e9}t\u{e9}")
        );
    }

    #[test]
    fn ruby_case_mapping() {
        assert_eq!(downcase("\u{3a3}\u{391}\u{3a3}"), "\u{3c3}\u{3b1}\u{3c3}");
        assert_eq!(upcase("\u{df}"), "SS");
    }

    #[test]
    fn binary_round_trip() {
        let b = b"# typed: \xff\xe9a";
        let t = binary_text(b);
        assert_eq!(t.chars().count(), b.len());
        assert_eq!(binary_bytes(&t), b);
        assert_eq!(MagicComment::parse(&t).typed(), None);
    }
}
