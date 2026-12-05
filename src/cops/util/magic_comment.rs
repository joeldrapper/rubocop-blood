//! `RuboCop::MagicComment` (rubocop 1.92.3, `lib/rubocop/magic_comment.rb`):
//! parses one comment line as an Emacs (`# -*- k: v; ... -*-`), Vim
//! (`# vim: k=v, ...`) or simple (`# k: v`) magic comment, with upstream's
//! own regexps run on Onigmo (`crate::config::regex`), so `\s`, `[[:alnum:]]`
//! and `/i` case folding behave as in Ruby.
//!
//! `parse` takes the line as `processed_source.lines` has it (UTF-8, no line
//! break). Values are what upstream's readers return: editor-comment values
//! are downcased (`String#downcase`, approximated by `str::to_lowercase`),
//! simple-comment values are as written.

use crate::config::regex::compile;
use onig::Regex;
use std::sync::OnceLock;

/// `MagicComment::KEYWORDS` (regexp sources), in upstream's order.
pub const KEYWORDS: [&str; 6] = [
    "(?:en)?coding",
    "frozen[_-]string[_-]literal",
    "rbs_inline",
    "warn[_-]indent",
    "shareable[_-]constant[_-]value",
    "typed",
];

/// `MagicComment::TOKEN`.
const TOKEN: &str = r"(?<token>[[:alnum:]\-_]+)";

/// Which of upstream's `MagicComment` subclasses `parse` picked.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Format {
    Emacs,
    Vim,
    Simple,
}

/// `MagicComment#frozen_string_literal`: `true`/`false` in any case, or the
/// value as written otherwise.
#[allow(dead_code)] // for the other magic-comment cops
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrozenStringLiteral {
    Bool(bool),
    Other(String),
}

/// One parsed comment (`RuboCop::MagicComment.parse(comment)`).
pub struct MagicComment<'a> {
    comment: &'a str,
    format: Format,
    /// `EditorComment#tokens` (empty for a simple comment).
    tokens: Vec<&'a str>,
}

struct Lazy {
    source: fn() -> String,
    options: i64,
    cell: OnceLock<Regex>,
}

impl Lazy {
    const fn new(source: fn() -> String, options: i64) -> Lazy {
        Lazy {
            source,
            options,
            cell: OnceLock::new(),
        }
    }

    fn get(&self) -> &Regex {
        self.cell.get_or_init(|| {
            compile(&(self.source)(), self.options).expect("built-in regexp compiles")
        })
    }

    /// `text[re, :token]`: every pattern here has `token` as its only
    /// capture group (upstream's unnamed groups do not capture next to a
    /// named one, so they are written `(?:...)`).
    fn token<'t>(&self, text: &'t str) -> Option<&'t str> {
        self.get().captures(text).and_then(|c| c.at(1))
    }
}

const I: i64 = 1;

static EMACS_REGEXP: Lazy = Lazy::new(|| r"-\*-(?<token>.+)-\*-".into(), 0);
static VIM_REGEXP: Lazy = Lazy::new(|| r"#\s*vim:\s*(?<token>.+)".into(), 0);

/// `/\A#{keyword}\s*#{OPERATOR}\s*#{TOKEN}\z/` (`EditorComment#match`).
fn editor(keyword: &str, operator: &str) -> String {
    format!(r"\A{keyword}\s*{operator}\s*{TOKEN}\z")
}

static EMACS_ENCODING: Lazy = Lazy::new(|| editor("(?:en)?coding", ":"), 0);
static EMACS_FROZEN: Lazy = Lazy::new(|| editor("frozen[_-]string[_-]literal", ":"), 0);
static EMACS_WARN_INDENT: Lazy = Lazy::new(|| editor("warn[_-]indent", ":"), 0);
static EMACS_SHAREABLE: Lazy = Lazy::new(|| editor("shareable[_-]constant[_-]value", ":"), 0);
static VIM_ENCODING: Lazy = Lazy::new(|| editor("fileencoding", "="), 0);

/// `/\A\s*#\s*#{keyword}:\s*#{TOKEN}\s*\z/io` (`SimpleComment#extract_*`).
fn simple(keyword: &str) -> String {
    format!(r"\A\s*#\s*{keyword}:\s*{TOKEN}\s*\z")
}

static SIMPLE_ENCODING: Lazy = Lazy::new(
    || {
        format!(
            r"\A\s*\#\s*(?:frozen_string_literal:\s*(?:true|false))?\s*(?:en)?coding: (?:{TOKEN})"
        )
    },
    I,
);
static SIMPLE_FROZEN: Lazy = Lazy::new(|| simple("frozen[_-]string[_-]literal"), I);
static SIMPLE_RBS_INLINE: Lazy = Lazy::new(|| simple("rbs_inline"), I);
static SIMPLE_WARN_INDENT: Lazy = Lazy::new(|| simple("warn[_-]indent"), I);
static SIMPLE_SHAREABLE: Lazy = Lazy::new(|| simple("shareable[_-]constant[_-]value"), I);
static SIMPLE_TYPED: Lazy = Lazy::new(|| simple("typed"), I);

/// Ruby's `String#strip` (ASCII whitespace and NUL).
fn strip(s: &str) -> &str {
    s.trim_matches(|c| matches!(c, '\0' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' '))
}

/// Ruby's `String#split(sep)` with a non-space string separator: trailing
/// empty fields dropped.
fn split<'a>(s: &'a str, sep: &str) -> Vec<&'a str> {
    let mut parts: Vec<&str> = s.split(sep).collect();
    while parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    parts
}

/// Ruby's `String#downcase` on a UTF-8 string: full case mapping per
/// character, without `str::to_lowercase`'s final-sigma rule.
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

impl<'a> MagicComment<'a> {
    /// `MagicComment.parse(comment)`.
    pub fn parse(comment: &'a str) -> MagicComment<'a> {
        // The regexps need a literal `-*-` and `vim:`; checking first skips
        // Onigmo for the ordinary comments every file has.
        let (format, tokens) = if let Some(t) = comment
            .contains("-*-")
            .then(|| EMACS_REGEXP.token(comment))
            .flatten()
        {
            (Format::Emacs, split(t, ";"))
        } else if let Some(t) = comment
            .contains("vim:")
            .then(|| VIM_REGEXP.token(comment))
            .flatten()
        {
            (Format::Vim, split(t, ", "))
        } else {
            (Format::Simple, Vec::new())
        };
        let tokens = tokens.into_iter().map(strip).collect();
        MagicComment {
            comment,
            format,
            tokens,
        }
    }

    #[allow(dead_code)]
    pub fn format(&self) -> Format {
        self.format
    }

    /// `EditorComment#match(keyword)`.
    fn editor_match(&self, re: &Lazy) -> Option<String> {
        self.tokens
            .iter()
            .find_map(|t| re.token(t))
            .map(str::to_lowercase)
    }

    /// `#any?`.
    pub fn any(&self) -> bool {
        // Every magic comment pattern has a literal `:` (`vim:` for Vim's).
        if !self.comment.contains(':') {
            return false;
        }
        self.frozen_string_literal_specified()
            || self.encoding_specified()
            || self.rbs_inline_specified()
            || self.warn_indent_specified()
            || self.shareable_constant_value_specified()
            || self.typed_specified()
    }

    /// `#valid?`.
    pub fn valid(&self) -> bool {
        self.comment.starts_with('#') && self.any()
    }

    /// `#encoding`.
    pub fn encoding(&self) -> Option<String> {
        match self.format {
            Format::Emacs => self.editor_match(&EMACS_ENCODING),
            // `VimComment#encoding`: only with at least one other token.
            Format::Vim if self.tokens.len() > 1 => self.editor_match(&VIM_ENCODING),
            Format::Vim => None,
            Format::Simple => SIMPLE_ENCODING.token(self.comment).map(str::to_string),
        }
    }

    /// `#encoding_specified?`.
    pub fn encoding_specified(&self) -> bool {
        self.encoding().is_some()
    }

    /// `#extract_frozen_string_literal` (Vim: `#frozen_string_literal` is nil).
    fn extract_frozen_string_literal(&self) -> Option<String> {
        match self.format {
            Format::Emacs => self.editor_match(&EMACS_FROZEN),
            Format::Vim => None,
            Format::Simple => SIMPLE_FROZEN.token(self.comment).map(str::to_string),
        }
    }

    /// `#frozen_string_literal`.
    #[allow(dead_code)]
    pub fn frozen_string_literal(&self) -> Option<FrozenStringLiteral> {
        let setting = self.extract_frozen_string_literal()?;
        Some(match setting.to_lowercase().as_str() {
            "true" => FrozenStringLiteral::Bool(true),
            "false" => FrozenStringLiteral::Bool(false),
            _ => FrozenStringLiteral::Other(setting),
        })
    }

    /// `#frozen_string_literal_specified?`.
    pub fn frozen_string_literal_specified(&self) -> bool {
        self.extract_frozen_string_literal().is_some()
    }

    /// `#extract_rbs_inline_value` (editor comments: nil).
    pub fn rbs_inline_value(&self) -> Option<&'a str> {
        match self.format {
            Format::Simple => SIMPLE_RBS_INLINE.token(self.comment),
            _ => None,
        }
    }

    /// `#rbs_inline_specified?` (= `#valid_rbs_inline_value?`).
    pub fn rbs_inline_specified(&self) -> bool {
        matches!(self.rbs_inline_value(), Some("enabled" | "disabled"))
    }

    /// `#warn_indent`.
    pub fn warn_indent(&self) -> Option<String> {
        match self.format {
            Format::Emacs => self.editor_match(&EMACS_WARN_INDENT),
            Format::Vim => None,
            Format::Simple => SIMPLE_WARN_INDENT.token(self.comment).map(str::to_string),
        }
    }

    pub fn warn_indent_specified(&self) -> bool {
        self.warn_indent().is_some()
    }

    /// `#shareable_constant_value`.
    pub fn shareable_constant_value(&self) -> Option<String> {
        match self.format {
            Format::Emacs => self.editor_match(&EMACS_SHAREABLE),
            Format::Vim => None,
            Format::Simple => SIMPLE_SHAREABLE.token(self.comment).map(str::to_string),
        }
    }

    pub fn shareable_constant_value_specified(&self) -> bool {
        self.shareable_constant_value().is_some()
    }

    /// `#typed` (editor comments: nil).
    pub fn typed(&self) -> Option<&'a str> {
        match self.format {
            Format::Simple => SIMPLE_TYPED.token(self.comment),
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
    fn formats_and_values() {
        let c = MagicComment::parse("# -*- encoding: ASCII-8BIT -*-");
        assert_eq!(c.format(), Format::Emacs);
        assert_eq!(c.encoding().as_deref(), Some("ascii-8bit"));
        assert!(c.valid());

        let v = MagicComment::parse("# vim: filetype=ruby, fileencoding=ascii-8bit");
        assert_eq!(v.format(), Format::Vim);
        assert_eq!(v.encoding().as_deref(), Some("ascii-8bit"));
        let v1 = MagicComment::parse("# vim: fileencoding=ascii-8bit");
        assert!(!v1.encoding_specified());

        let s = MagicComment::parse("# frozen_string_literal: true");
        assert_eq!(s.format(), Format::Simple);
        assert_eq!(
            s.frozen_string_literal(),
            Some(FrozenStringLiteral::Bool(true))
        );
        assert!(!s.encoding_specified());
        assert!(s.valid());
        assert!(!MagicComment::parse("  # frozen_string_literal: true").valid());

        let e = MagicComment::parse("# frozen_string_literal: true encoding: ascii");
        assert_eq!(e.encoding().as_deref(), Some("ascii"));
        assert!(!e.frozen_string_literal_specified());

        assert!(MagicComment::parse("# rbs_inline: enabled").valid());
        assert!(!MagicComment::parse("# rbs_inline: Enabled").valid());
        assert!(MagicComment::parse("# typed: strict").valid());
        assert!(MagicComment::parse("# -*- warn-indent: true -*-").valid());
        assert!(!MagicComment::parse("# -*- typed: true -*-").valid());
        assert!(!MagicComment::parse("# hello").valid());
    }

    #[test]
    fn frozen_string_literal_values() {
        use FrozenStringLiteral::{Bool, Other};
        let v = |s: &str| MagicComment::parse(s).frozen_string_literal();
        assert_eq!(v("# frozen_string_literal: true"), Some(Bool(true)));
        assert_eq!(v("  #  Frozen-String_LITERAL:  TRUE  "), Some(Bool(true)));
        assert_eq!(v("  #frozen-string-literal:FALSE  "), Some(Bool(false)));
        assert_eq!(v("# frozen_string_literal: yes"), Some(Other("yes".into())));
        assert_eq!(v("# frozen_string_literal: true # x"), None);
        assert_eq!(v("# frozen_string_literal:"), None);
        assert_eq!(v("# frozen_string_literal : true"), None);
        assert_eq!(v("x # frozen_string_literal: true"), None);
        // Onigmo folds U+017F LATIN SMALL LETTER LONG S to `s` under /i.
        assert_eq!(v("# frozen_\u{17f}tring_literal: true"), Some(Bool(true)));
        assert_eq!(
            v("# -*- coding: utf-8; frozen_string_literal: TRUE -*-"),
            Some(Bool(true))
        );
        assert_eq!(
            v("x -*- frozen-string-literal : False -*-"),
            Some(Bool(false))
        );
        // Editor comments match the keyword case-sensitively.
        assert_eq!(v("# -*- Frozen_string_literal: true -*-"), None);
        assert_eq!(v("# -*--*-"), None);
        // The Emacs regexp is greedy: the body runs to the last `-*-`.
        assert_eq!(v("# -*- frozen_string_literal: true -*- x -*-"), None);
        assert_eq!(v("# vim: frozen_string_literal=true"), None);
        assert!(MagicComment::parse("# frozen_string_literal: true encoding: utf-8").valid());
        assert!(!MagicComment::parse("# frozen_string_literal: true # encoding: utf-8").valid());
        assert!(!MagicComment::parse("# encoding:utf-8").valid());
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
