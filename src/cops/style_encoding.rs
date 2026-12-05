//! `Style/Encoding`: a port of upstream's line-based cop (rubocop 1.92.3).
//!
//! Upstream walks `processed_source.lines` from the top, skipping lines that
//! start with `#!`, parses each with `RuboCop::MagicComment` and stops at the
//! first line that is not a valid magic comment. Every one of those leading
//! magic comments whose encoding is `utf-8` (ASCII case-insensitively) is an
//! offense covering its whole line (`Buffer#line_range`). The correction
//! replaces the line with the comment minus its encoding token, or, when
//! nothing is left, removes the line with the spaces/tabs and every newline
//! after it (`range_with_surrounding_space(side: :right)`), so blank lines
//! that follow go too.
//!
//! `MagicComment` (its Emacs, Vim and simple flavours) is ported privately
//! below as far as `valid?`, `encoding` and `without(:encoding)` need it,
//! with upstream's regexps compiled by `crate::config::regex` (Onigmo
//! semantics: Unicode `[[:alnum:]]`, ASCII `\s`, Unicode case folding under
//! `/i`). No shared magic-comment parser existed when this was written.
//!
//! Quirks reproduced: a UTF-8 BOM makes line 1 not start with `#`, so a file
//! with a BOM never has offenses; a Vim comment only specifies an encoding
//! when it has more than one token; Emacs tokens are rejoined with `;` (no
//! space); a simple comment led by `frozen_string_literal: true` is
//! "corrected" to itself.

use crate::offense::{Edit, Offense, Severity};
use std::sync::OnceLock;

pub const COP_NAME: &str = "Style/Encoding";

const MSG: &str = "Unnecessary utf-8 encoding comment.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Encoding),
    notes: "line-based; private port of MagicComment (Emacs/Vim/simple); 0 diffs: spec corpus, src+default repos, ISO-8859-1/Shift_JIS/binary LF+CRLF fixtures (-A byte-identical), difftest -a/-A repos and -A specs; no options",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct Encoding;

impl super::NativeCop for Encoding {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source)
    }
}

fn check(source: &crate::source::SourceFile) -> Vec<Offense> {
    let raw = &source.raw;
    if raw.is_empty() {
        return Vec::new();
    }
    let index = source.line_index();
    let binary = source.encoding().is_binary();
    let mut offenses = Vec::new();
    for line0 in 0..source.line_count() {
        let text = line(source, binary, line0);
        if text.starts_with("#!") {
            continue;
        }
        let comment = MagicComment::parse(&text);
        if !comment.valid() {
            break;
        }
        let Some(encoding) = comment.encoding() else {
            continue;
        };
        if !encoding.eq_ignore_ascii_case("utf-8") {
            continue;
        }
        let (begin, end) = buffer_line_range(raw, index, line0);
        let replacement = comment.without_encoding();
        let edit = if replacement.is_empty() {
            Edit {
                begin,
                end: space_and_newlines_after(raw, end),
                replacement: Vec::new(),
                replacement_json: None,
            }
        } else {
            Edit {
                begin,
                end,
                replacement: if binary {
                    from_binary_text(&replacement)
                } else {
                    replacement.into_bytes()
                },
                replacement_json: None,
            }
        };
        offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![edit],
            ..Offense::default()
        });
    }
    offenses
}

/// `processed_source.lines[line0]` as text to match upstream's regexps on.
/// A binary (ASCII-8BIT) line keeps its bytes: each byte above 0x7F becomes
/// a private-use character, which, like the byte in Ruby, is no letter,
/// digit or space and has no case ([`from_binary_text`] maps it back).
fn line(source: &crate::source::SourceFile, binary: bool, line0: usize) -> String {
    if !binary {
        return source.line_text(line0).into_owned();
    }
    source
        .line_bytes(line0)
        .iter()
        .map(|&b| {
            if b < 0x80 {
                b as char
            } else {
                char::from_u32(0xE000 + u32::from(b)).expect("private-use char")
            }
        })
        .collect()
}

/// The bytes of a text made by [`line`] for a binary source.
fn from_binary_text(s: &str) -> Vec<u8> {
    s.chars()
        .map(|c| {
            let c = c as u32;
            if c < 0x80 {
                c as u8
            } else {
                (c - 0xE000) as u8
            }
        })
        .collect()
}

/// `Buffer#line_range` of the 0-based `line0`, in raw bytes: the line up to
/// its LF, which in the buffer stands for a whole CRLF (so the range ends
/// before that CR, and only that one).
fn buffer_line_range(raw: &[u8], index: &crate::source::LineIndex, line0: usize) -> (usize, usize) {
    let begin = index.line_start(line0);
    let end = if line0 + 1 < index.line_count() {
        let lf = index.line_start(line0 + 1) - 1;
        if lf > begin && raw[lf - 1] == b'\r' {
            lf - 1
        } else {
            lf
        }
    } else {
        raw.len()
    };
    (begin, end)
}

/// The end of `range_with_surrounding_space(range, side: :right)` (default
/// `newlines: true`, no whitespace or continuations) for a range ending at
/// `pos`: past spaces and tabs, then past every newline (an LF, or a CRLF,
/// which is one LF in the buffer).
fn space_and_newlines_after(raw: &[u8], mut pos: usize) -> usize {
    while matches!(raw.get(pos), Some(b' ' | b'\t')) {
        pos += 1;
    }
    loop {
        match raw.get(pos) {
            Some(b'\n') => pos += 1,
            Some(b'\r') if raw.get(pos + 1) == Some(&b'\n') => pos += 2,
            _ => break,
        }
    }
    pos
}

// --- RuboCop::MagicComment, as far as this cop needs it ---------------------

const TOKEN: &str = r"(?<token>[[:alnum:]\-_]+)";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Flavour {
    Emacs,
    Vim,
    Simple,
}

struct MagicComment<'s> {
    comment: &'s str,
    flavour: Flavour,
}

impl<'s> MagicComment<'s> {
    /// `MagicComment.parse`.
    fn parse(comment: &'s str) -> MagicComment<'s> {
        let flavour = if res().emacs.find(comment).is_some() {
            Flavour::Emacs
        } else if res().vim.find(comment).is_some() {
            Flavour::Vim
        } else {
            Flavour::Simple
        };
        MagicComment { comment, flavour }
    }

    /// `MagicComment#valid?`.
    fn valid(&self) -> bool {
        self.comment.starts_with('#') && self.any()
    }

    /// `MagicComment#any?`.
    fn any(&self) -> bool {
        let r = res();
        match self.flavour {
            Flavour::Emacs => {
                let tokens = self.tokens();
                [
                    &r.emacs_encoding,
                    &r.emacs_frozen,
                    &r.emacs_warn_indent,
                    &r.emacs_shareable,
                ]
                .iter()
                .any(|re| editor_match(&tokens, re).is_some())
            }
            // Vim comments specify nothing but (sometimes) the encoding.
            Flavour::Vim => self.encoding().is_some(),
            Flavour::Simple => {
                let c = self.comment;
                extract(&r.simple_frozen, c).is_some()
                    || self.encoding().is_some()
                    || extract(&r.simple_rbs_inline, c)
                        .is_some_and(|v| v == "enabled" || v == "disabled")
                    || extract(&r.simple_warn_indent, c).is_some()
                    || extract(&r.simple_shareable, c).is_some()
                    || extract(&r.simple_typed, c).is_some()
            }
        }
    }

    /// `MagicComment#encoding` (Emacs and Vim values come downcased, which
    /// does not matter for the ASCII case-insensitive `utf-8` test).
    fn encoding(&self) -> Option<&'s str> {
        let r = res();
        match self.flavour {
            Flavour::Emacs => editor_match(&self.tokens(), &r.emacs_encoding),
            Flavour::Vim => {
                let tokens = self.tokens();
                if tokens.len() > 1 {
                    editor_match(&tokens, &r.vim_encoding)
                } else {
                    None
                }
            }
            Flavour::Simple => extract(&r.simple_encoding, self.comment),
        }
    }

    /// `MagicComment#without(:encoding)`.
    fn without_encoding(&self) -> String {
        match self.flavour {
            Flavour::Simple => {
                if res().simple_without.find(self.comment).is_some() {
                    String::new()
                } else {
                    self.comment.to_string()
                }
            }
            Flavour::Emacs | Flavour::Vim => {
                let keyword = if self.flavour == Flavour::Emacs {
                    &res().emacs_keyword
                } else {
                    &res().vim_keyword
                };
                let remaining: Vec<&str> = self
                    .tokens()
                    .into_iter()
                    .filter(|t| keyword.find(t).is_none())
                    .collect();
                if remaining.is_empty() {
                    String::new()
                } else if self.flavour == Flavour::Emacs {
                    format!("# -*- {} -*-", remaining.join(";"))
                } else {
                    format!("# vim: {}", remaining.join(", "))
                }
            }
        }
    }

    /// `EditorComment#tokens`: the editor comment's payload split on the
    /// separator (Ruby's `String#split`, which drops trailing empty
    /// strings), each `strip`ped.
    fn tokens(&self) -> Vec<&'s str> {
        let (re, sep) = match self.flavour {
            Flavour::Emacs => (&res().emacs, ";"),
            Flavour::Vim => (&res().vim, ", "),
            Flavour::Simple => unreachable!("simple comments have no tokens"),
        };
        let Some(payload) = extract(re, self.comment) else {
            return Vec::new();
        };
        let mut parts: Vec<&str> = payload.split(sep).collect();
        while parts.last().is_some_and(|p| p.is_empty()) {
            parts.pop();
        }
        parts.into_iter().map(ruby_strip).collect()
    }
}

/// Ruby's `String#strip`: whitespace and NUL at both ends.
fn ruby_strip(s: &str) -> &str {
    s.trim_matches(|c| matches!(c, '\0' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' '))
}

/// `@comment[pattern, :token]`: every pattern here has exactly one group,
/// the named `token` (Ruby leaves unnamed groups uncaptured next to it).
fn extract<'s>(re: &onig::Regex, s: &'s str) -> Option<&'s str> {
    let caps = re.captures(s)?;
    let (b, e) = caps.pos(1)?;
    Some(&s[b..e])
}

/// `EditorComment#match`: the value of the first token matching `re`.
fn editor_match<'s>(tokens: &[&'s str], re: &onig::Regex) -> Option<&'s str> {
    tokens.iter().find_map(|t| extract(re, t))
}

struct Regexes {
    emacs: onig::Regex,
    vim: onig::Regex,
    emacs_encoding: onig::Regex,
    emacs_frozen: onig::Regex,
    emacs_warn_indent: onig::Regex,
    emacs_shareable: onig::Regex,
    vim_encoding: onig::Regex,
    emacs_keyword: onig::Regex,
    vim_keyword: onig::Regex,
    simple_encoding: onig::Regex,
    simple_frozen: onig::Regex,
    simple_rbs_inline: onig::Regex,
    simple_warn_indent: onig::Regex,
    simple_shareable: onig::Regex,
    simple_typed: onig::Regex,
    simple_without: onig::Regex,
}

fn res() -> &'static Regexes {
    static C: OnceLock<Regexes> = OnceLock::new();
    C.get_or_init(|| {
        let re = |src: &str, icase: bool| {
            crate::config::regex::compile(src, i64::from(icase)).expect("built-in regexp")
        };
        let editor =
            |keyword: &str, op: char| re(&format!(r"\A{keyword}\s*{op}\s*{TOKEN}\z"), false);
        let simple = |keyword: &str| re(&format!(r"\A\s*#\s*{keyword}:\s*{TOKEN}\s*\z"), true);
        Regexes {
            emacs: re(r"-\*-(?<token>.+)-\*-", false),
            vim: re(r"#\s*vim:\s*(?<token>.+)", false),
            emacs_encoding: editor("(?:en)?coding", ':'),
            emacs_frozen: editor("frozen[_-]string[_-]literal", ':'),
            emacs_warn_indent: editor("warn[_-]indent", ':'),
            emacs_shareable: editor("shareable[_-]constant[_-]value", ':'),
            vim_encoding: editor("fileencoding", '='),
            emacs_keyword: re(r"\A(?:en)?coding", false),
            vim_keyword: re(r"\Afileencoding", false),
            simple_encoding: re(
                &format!(
                    r"\A\s*\#\s*(frozen_string_literal:\s*(true|false))?\s*(?:en)?coding: ({TOKEN})"
                ),
                true,
            ),
            simple_frozen: simple("frozen[_-]string[_-]literal"),
            simple_rbs_inline: simple("rbs_inline"),
            simple_warn_indent: simple("warn[_-]indent"),
            simple_shareable: simple("shareable[_-]constant[_-]value"),
            simple_typed: simple("typed"),
            simple_without: re(r"\A#\s*(?:en)?coding", true),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let source = crate::source::SourceFile::from_bytes(PathBuf::from("t.rb"), src.into());
        check(&source)
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                let mut out = src.as_bytes().to_vec();
                out.splice(e.begin..e.end, e.replacement.iter().copied());
                (o.begin, o.end, String::from_utf8(out).unwrap())
            })
            .collect()
    }

    #[test]
    fn simple() {
        assert_eq!(
            run("# encoding: utf-8\n\n\ndef foo() end\n"),
            vec![(0, 17, "def foo() end\n".to_string())]
        );
        assert!(run("# encoding: us-ascii\n").is_empty());
        assert!(run("# frozen_string_literal: true\n\n# encoding: utf-8\n").is_empty());
        assert_eq!(run("#!/usr/bin/env ruby\n# Encoding: UTF-8\nx\n").len(), 1);
        assert_eq!(
            run("# frozen_string_literal: true encoding: utf-8\n")[0].2,
            "# frozen_string_literal: true encoding: utf-8\n"
        );
    }

    #[test]
    fn editors() {
        assert_eq!(
            run("# -*- encoding : utf-8; mode: enh-ruby -*-\nx\n")[0].2,
            "# -*- mode: enh-ruby -*-\nx\n"
        );
        assert_eq!(
            run("# vim:filetype=ruby, fileencoding=utf-8\nx\n")[0].2,
            "# vim: filetype=ruby\nx\n"
        );
        assert!(run("# vim: fileencoding=utf-8\n").is_empty());
        assert_eq!(
            run("# -*- coding: utf-8 -*-\r\nx\r\n")[0],
            (0, 23, "x\r\n".into())
        );
    }
}
