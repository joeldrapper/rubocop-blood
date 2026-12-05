//! `Style/Copyright`, on the token stream.
//!
//! Upstream (rubocop 1.92.3), all in `on_new_investigation`:
//!
//! * Nothing when `Notice` is empty. The notice regexp is `Notice` with a
//!   leading `\A#`, `^#`, `#` and any `\s`, `\s*`, `\s+`, `\s?` or
//!   whitespace after it removed (`notice.sub(/\A(?:\\A|\^)?#(?:\\s[*+?]?|\s)*/, '')`).
//! * `notice_found?`: walks `processed_source.tokens` while they are
//!   comments, appending each one's text minus a leading `/\A# */` and a
//!   newline, and stops after a comment whose raw text matches the regexp;
//!   the notice is found when the joined text matches.
//! * Otherwise a blank file (no AST) gets a global offense, and any other
//!   file an offense at line 1, column 0, length 1 (one character, the
//!   newline when line 1 is empty). The message shows `Notice` unstripped.
//! * The corrector block runs only when autocorrecting (`next unless
//!   autocorrect?`): elsewhere the corrector is empty and the offense is not
//!   correctable. It inserts the normalized `AutocorrectNotice` (each line
//!   not starting with `#` prefixed with `# `, an empty line as `#`) and a
//!   newline before the first token that is not a leading shebang comment
//!   or a following `coding: utf-8` comment.
//! * Before correcting, `verify_autocorrect_notice!` raises
//!   `RuboCop::Warning` when `AutocorrectNotice` is empty or, with every
//!   `^# *` removed, does not match the regexp. A native cop can't report a
//!   warning, and the default config's `AutocorrectNotice` is empty, so the
//!   cop corrects in the bridge (`native_autocorrect` is false); without
//!   autocorrect no warning is raised and the cop runs natively.
//!   [`Copyright::configure`] returns `Err` for a `Notice` that is not a
//!   string or nil, that Onigmo rejects (upstream raises on every file), or
//!   that has an escape Ruby's regexp preprocessing reads differently from
//!   `crate::config::regex` ([`unsupported_escape`]). A nil `Notice` gets
//!   upstream's `NoMethodError` (`notice.empty?`) on every file.

use crate::config::regex::{Lazy, compile};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};

pub const COP_NAME: &str = "Style/Copyright";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Copyright),
    notes: "zero diffs: spec corpus, rubocop spec suite, 5 repos src/default, Notice variants on the default repos, 72 Notice/AutocorrectNotice configs at TargetRubyVersion 2.7 and 3.4 on adversarial inputs (shebang/encoding placement, CRLF, BOM, blank/comment-only/__END__ files, =begin, multiline notices, ISO-8859-1, Shift_JIS), nil Notice (upstream's NoMethodError); forced-native -a/-A match upstream's corrections byte for byte when AutocorrectNotice matches Notice. Non-string Notice, Notice Onigmo rejects, or Notice with escapes Ruby reads differently (\\x{}, \\M-, \\o{}, \\y, high octal) go to the bridge. Corrects in the bridge: upstream raises RuboCop::Warning when correcting with an empty (default) or non-matching AutocorrectNotice, which the runner can't report natively",
};

pub struct Copyright;

/// `notice.sub(...)` in `notice_regexp`.
static NOTICE_PREFIX: Lazy = Lazy::new(r"\A(?:\\A|\^)?#(?:\\s[*+?]?|\s)*");
static SHEBANG: Lazy = Lazy::new(r"\A#!.*\z");
static ENCODING: Lazy = Lazy::new(r"\A#.*coding\s?[:=]\s?(?:UTF|utf)-8");
static COMMENT_PREFIX: Lazy = Lazy::new(r"^# *");

struct Cfg {
    /// `Notice`, for the message.
    notice: String,
    /// `notice_regexp`; `None` when `Notice` is empty (the cop does nothing).
    regexp: Option<onig::Regex>,
    /// `normalized_autocorrect_notice` and its newline; `None` when
    /// `verify_autocorrect_notice!` would raise.
    insertion: Option<String>,
    /// `Notice` is nil: `notice.empty?` raises.
    nil_notice: bool,
}

impl super::NativeCop for Copyright {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let notice = match cop_config.get("Notice") {
            Some(Value::Str(notice)) => notice,
            // `notice.empty?` raises `NoMethodError` on every file.
            None | Some(Value::Nil) => {
                return Ok(Box::new(Cfg {
                    notice: String::new(),
                    regexp: None,
                    insertion: None,
                    nil_notice: true,
                }));
            }
            Some(_) => return Err("Notice is not a string".into()),
        };
        if notice.is_empty() {
            return Ok(Box::new(Cfg {
                notice: String::new(),
                regexp: None,
                insertion: None,
                nil_notice: false,
            }));
        }
        let stripped = match NOTICE_PREFIX.get().find(notice) {
            Some((b, e)) => format!("{}{}", &notice[..b], &notice[e..]),
            None => notice.clone(),
        };
        if let Some(esc) = unsupported_escape(&stripped) {
            return Err(format!("Notice: Ruby reads the escape `{esc}` differently"));
        }
        let regexp = compile(&stripped, 0).map_err(|e| format!("Notice: {e}"))?;
        // `verify_autocorrect_notice!`: `None` where it raises
        // `RuboCop::Warning` (such runs correct in the bridge).
        let insertion = match cop_config.get("AutocorrectNotice") {
            Some(Value::Str(s)) if !s.is_empty() => {
                let normalized = normalize(s);
                let bare = COMMENT_PREFIX.get().replace_all(&normalized, "");
                regexp
                    .find(&bare)
                    .is_some()
                    .then(|| format!("{normalized}\n"))
            }
            _ => None,
        };
        Ok(Box::new(Cfg {
            notice: notice.clone(),
            regexp: Some(regexp),
            insertion,
            nil_notice: false,
        }))
    }
}

/// An escape in a regexp source that Ruby's regexp preprocessing reads
/// differently from Oniguruma's Ruby syntax (`crate::config::regex`), so
/// that `Regexp.new` raises, builds a binary regexp that raises on a UTF-8
/// match, or matches something else: `\x{..}` and `\x` without a hex digit
/// (invalid hex escape), `\M-` meta escapes and octal escapes of 0o200 and
/// up (binary), `\o{..}` and `\y` (literal letters in Ruby).
fn unsupported_escape(source: &str) -> Option<String> {
    let chars: Vec<char> = source.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] != '\\' {
            i += 1;
            continue;
        }
        let next = chars.get(i + 1).copied();
        let bad = match next {
            Some('x') => chars.get(i + 2).is_none_or(|c| !c.is_ascii_hexdigit()),
            Some('M' | 'o' | 'y') => true,
            Some('2' | '3') => chars
                .get(i + 2..i + 4)
                .is_some_and(|d| d.iter().all(|c| ('0'..='7').contains(c))),
            _ => false,
        };
        if bad {
            return Some(chars[i..(i + 2).min(chars.len())].iter().collect());
        }
        i += 2;
    }
    None
}

/// `normalized_autocorrect_notice`.
fn normalize(notice: &str) -> String {
    notice
        .split_inclusive('\n')
        .map(|line| {
            // `String#chomp`: one trailing "\r\n", "\n" or "\r".
            let chomped = line
                .strip_suffix("\r\n")
                .or_else(|| line.strip_suffix('\n'))
                .or_else(|| line.strip_suffix('\r'))
                .unwrap_or(line);
            if line.starts_with('#') {
                line.to_string()
            } else if chomped.is_empty() {
                "#\n".to_string()
            } else {
                format!("# {line}")
            }
        })
        .collect()
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.nil_notice {
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: None,
                column: None,
                class: "NoMethodError".into(),
                message: "undefined method `empty?' for nil".into(),
            });
            return vec![];
        }
        let Some(regexp) = &self.regexp else {
            return vec![];
        };
        let tokens = file.tokens();
        if notice_found(tokens, regexp) {
            return vec![];
        }
        let message = format!(
            "Include a copyright notice matching /{}/ before any code.",
            self.notice
        );
        let blank = file
            .parse
            .node()
            .as_program_node()
            .is_some_and(|p| p.statements().body().is_empty());
        if blank {
            return vec![Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message,
                global: true,
                ..Default::default()
            }];
        }
        // `source_range(buffer, 1, 0)`: the first character, or the line
        // break when line 1 is empty.
        let raw = &file.source.raw;
        let end = if raw.starts_with(b"\r\n") {
            2
        } else if raw.starts_with(b"\n") {
            1
        } else {
            file.source.byte_at(0, 1)
        };
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: 0,
            end,
            ..Default::default()
        };
        if let (true, Some(insertion)) = (file.autocorrect, &self.insertion) {
            // `insert_notice_before`.
            let toks = tokens.as_slice();
            let mut i = 0;
            let comment_matches = |i: usize, re: &Lazy| {
                toks.get(i)
                    .is_some_and(|t| t.comment() && re.is_match(&tokens.text_str(t)))
            };
            if comment_matches(i, &SHEBANG) {
                i += 1;
            }
            if comment_matches(i, &ENCODING) {
                i += 1;
            }
            let (b, e) = toks.get(i).map_or((0, 0), |t| (t.begin, t.end));
            let mut c = Corrector::new(raw.len());
            if c.insert_before(b, e, insertion.as_bytes()).is_ok() {
                offense.correctable = true;
                offense.corrector = Some(c);
            }
        }
        vec![offense]
    }
}

/// `notice_found?`.
fn notice_found(tokens: &crate::tokens::Tokens<'_>, regexp: &onig::Regex) -> bool {
    let mut multiline = String::new();
    for t in tokens.as_slice() {
        if !t.comment() {
            break;
        }
        let text = tokens.text_str(t);
        let bare = COMMENT_PREFIX_A
            .get()
            .find(&text)
            .map_or(&text[..], |(_, e)| &text[e..]);
        multiline.push_str(bare);
        multiline.push('\n');
        if regexp.find(&text).is_some() {
            break;
        }
    }
    regexp.find(&multiline).is_some()
}

/// `/\A# */` in `notice_found?`.
static COMMENT_PREFIX_A: Lazy = Lazy::new(r"\A# *");

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_like_upstream() {
        assert_eq!(normalize("Copyright 1"), "# Copyright 1");
        assert_eq!(normalize("# a\n\nb\n"), "# a\n#\n# b\n");
        assert_eq!(normalize("a\r\n\r\n#b"), "# a\r\n#\n#b");
    }

    #[test]
    fn strips_the_comment_prefix_from_notice() {
        let strip = |n: &str| {
            let (b, e) = NOTICE_PREFIX.get().find(n).unwrap();
            format!("{}{}", &n[..b], &n[e..])
        };
        assert_eq!(strip(r"^# Copyright"), "Copyright");
        assert_eq!(strip(r"\A#\s+Copyright"), "Copyright");
        assert_eq!(strip(r"#\s*\s?  Copyright"), "Copyright");
        assert!(NOTICE_PREFIX.get().find("Copyright #").is_none());
    }

    #[test]
    fn bridges_escapes_ruby_reads_differently() {
        for bad in [
            r"\x{A9}",
            r"\xZ",
            r"\M-a",
            r"\C-\M-a",
            r"\o{101}",
            r"\y",
            r"\377",
            r"[\x{80}-\x{ff}]",
        ] {
            assert!(unsupported_escape(bad).is_some(), "{bad}");
        }
        for ok in [
            r"\x41",
            r"\xC2\xA9",
            r"\\y",
            r"\101",
            r"\177",
            r"\u{a9}",
            r"\C-a",
            r"\h",
            r"\2",
        ] {
            assert!(unsupported_escape(ok).is_none(), "{ok}");
        }
    }
}
