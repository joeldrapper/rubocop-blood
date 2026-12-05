//! `Lint/DuplicateMagicComment`: a second (or later) encoding or
//! `frozen_string_literal` magic comment among the leading comment lines.
//!
//! Upstream (rubocop 1.92.3) works on lines, not on the AST:
//!
//! * The lines are `FrozenStringLiteral#leading_comment_lines`: the
//!   `processed_source.lines` before the line of the first non-comment
//!   token, or all of them (cut at a data `__END__`) when there is none;
//!   blank lines and `=begin` blocks included. Each is parsed with
//!   `MagicComment.parse` (`util::magic_comment`); a line that specifies an
//!   encoding counts as an encoding comment only (`elsif`), even when it
//!   also sets `frozen_string_literal` (an Emacs comment, or a simple
//!   `# frozen_string_literal: true encoding: utf-8`).
//! * Every encoding comment after the first, then every
//!   `frozen_string_literal` comment after the first, is flagged on its
//!   whole line (`buffer.line_range`). The correction removes
//!   `range_by_whole_lines(range, include_final_newline: true)`.
//!
//! Parser-vs-Prism mapping: nothing of Prism's AST is used. The lines are
//! `SourceFile::line_text` (`Buffer#source_lines`); a binary file's lines
//! are ASCII-8BIT strings there, so their non-ASCII bytes match neither
//! `[[:alnum:]]` nor `\s`: U+FFFD stands for each. The tokens are
//! `FileContext::tokens` (`processed_source.tokens`), lexed only when a
//! cheap scan of the lines that can precede every token finds a duplicate.

use super::util::magic_comment::MagicComment;
use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use std::borrow::Cow;

pub const COP: super::Cop = super::Cop {
    native: Some(&DuplicateMagicComment),
    status: super::Status::Verified,
    notes: "No config options. Native-confirmed (worker disabled). 0 diffs: copdiff spec corpus (6), \
            src/default repos (0 offenses), edge files (Emacs/Vim/simple, =begin, __END__, CRLF, \
            CR CR LF, BOM, binary, EUC-JP, ^D/^Z/NUL; targets 2.7, 3.4, 3.4 and 3.3 parser_prism; 169); \
            difftest repos src/default and --specs rubocop (9); autocorrect -a/-A native, 0 diffs \
            (rails/mastodon/discourse, --specs rubocop, edge files byte for byte)",
};

pub const COP_NAME: &str = "Lint/DuplicateMagicComment";

const MSG: &str = "Duplicate magic comment detected.";

pub struct DuplicateMagicComment;

struct Cfg;

impl super::NativeCop for DuplicateMagicComment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        // `return if processed_source.buffer.source.empty?`
        if src.raw.is_empty() {
            return vec![];
        }
        // `magic_comment_lines` over a prefix of the lines that holds every
        // leading comment line; the exact lines are a prefix of it.
        let mut encodings = vec![];
        let mut frozen = vec![];
        for line0 in 0..scan_limit(src) {
            let text = line_text(src, line0);
            let comment = MagicComment::parse(&text);
            if comment.encoding_specified() {
                encodings.push(line0);
            } else if comment.frozen_string_literal_specified() {
                frozen.push(line0);
            }
        }
        if encodings.len() <= 1 && frozen.len() <= 1 {
            return vec![];
        }
        let count = leading_comment_line_count(file);
        let mut offenses = vec![];
        for lines in [encodings, frozen] {
            let lines: Vec<usize> = lines.into_iter().filter(|&l| l < count).collect();
            for &line0 in lines.iter().skip(1) {
                offenses.push(line_offense(src, line0));
            }
        }
        offenses
    }
}

/// A line as `processed_source.lines` holds it (see the module docs for a
/// binary file).
fn line_text(src: &SourceFile, line0: usize) -> Cow<'_, str> {
    if !src.encoding().is_binary() {
        return src.line_text(line0);
    }
    Cow::Owned(
        src.line_bytes(line0)
            .iter()
            .map(|&b| if b.is_ascii() { b as char } else { '\u{FFFD}' })
            .collect(),
    )
}

/// How many lines the cheap scan keeps: every line up to the first one no
/// token-free prefix of a file can contain (not blank, a `#` comment, a `\`
/// continuation or inside `=begin`/`=end`), or all of them when that line
/// holds a character the lexer may stop at.
fn scan_limit(src: &SourceFile) -> usize {
    let count = src.line_count();
    let mut in_embdoc = false;
    for i in 0..count {
        let line = src.line_text(i);
        // `=endfoo`/`=beginfoo` end/start an embedded document in Parser but
        // not in Prism: leave those files to the exact path.
        let marker = |m: &str| {
            line.strip_prefix(m)
                .map(|rest| rest.is_empty() || rest.starts_with(char::is_whitespace))
        };
        if in_embdoc {
            match marker("=end") {
                Some(true) => in_embdoc = false,
                Some(false) => return count,
                None => {}
            }
            continue;
        }
        match marker("=begin") {
            Some(true) => {
                in_embdoc = true;
                continue;
            }
            Some(false) => return count,
            None => {}
        }
        let t = line.trim_start_matches([' ', '\t', '\x0b', '\x0c', '\r', '\u{feff}']);
        if t.is_empty() || t.starts_with('#') || t.starts_with('\\') {
            continue;
        }
        if line.contains(['\0', '\x04', '\x1a']) {
            return count;
        }
        return i;
    }
    count
}

/// `leading_comment_lines.size`.
fn leading_comment_line_count(file: &super::FileContext<'_>) -> usize {
    let tokens = file.tokens();
    if let Some(t) = tokens.as_slice().iter().find(|t| !t.comment()) {
        // `line` is 1-based; `lines[0...(line - 1)]`.
        return (tokens.line(t) - 1).min(processed_lines_count(file));
    }
    processed_lines_count(file)
}

/// `processed_source.lines.size`: `Buffer#source_lines`, cut at the first
/// `__END__` line at or after the last token's line.
fn processed_lines_count(file: &super::FileContext<'_>) -> usize {
    let src = file.source;
    let count = src.line_count();
    let tokens = file.tokens();
    let last_token_line = tokens.as_slice().last().map_or(count, |t| tokens.line(t));
    (last_token_line..count)
        .find(|&ix| src.line_text(ix) == "__END__")
        .unwrap_or(count)
}

/// The offense on `buffer.line_range(line0 + 1)` and its correction,
/// `range_by_whole_lines(range, include_final_newline: true)`, in raw byte
/// offsets.
///
/// The range runs to the LF ending the line (before the CR of a CRLF, which
/// Parser's buffer drops) or to the end of the source. The removal adds
/// `source_line.length - range.last_column + 1`: the line break, except
/// when the range ends in a CR, which `source_lines` chomps as well
/// (`"a\r\r\n"`): then the removal is the range alone.
fn line_offense(src: &SourceFile, line0: usize) -> Offense {
    let index = src.line_index();
    let begin = index.line_start(line0);
    let (end, remove_end) = if line0 + 1 < index.line_count() {
        let next = index.line_start(line0 + 1);
        let mut end = next - 1;
        if end > begin && src.raw[end - 1] == b'\r' {
            end -= 1;
        }
        if end > begin && src.raw[end - 1] == b'\r' {
            (end, end)
        } else {
            (end, next)
        }
    } else {
        (src.raw.len(), src.raw.len())
    };
    let edit = Edit {
        begin,
        end: remove_end,
        replacement: vec![],
        replacement_json: None,
    };
    offense(
        COP_NAME,
        Severity::Warning,
        MSG.to_string(),
        begin,
        end,
        Some(vec![edit]),
    )
}

#[cfg(test)]
mod tests {
    use super::super::util::magic_comment::MagicComment;
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};

    /// The messages for `src` under the default config (which must configure
    /// natively, or the runner would bridge the cop).
    fn messages(src: &str) -> Vec<String> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-duplicate-magic-comment-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(".rubocop.yml"), "AllCops:\n  NewCops: disable\n").unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop = DuplicateMagicComment
            .configure(&config.for_badge_owned(COP_NAME), &config)
            .expect("configures natively");
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let out = cop
            .investigate(&file)
            .into_iter()
            .map(|o| o.message)
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        out
    }

    #[test]
    fn configures_natively_with_default_config() {
        let src = "# encoding: ascii\n# frozen_string_literal: true\n\
                   # encoding: ascii\n# frozen_string_literal: true\nx = 1\n";
        assert_eq!(messages(src), [MSG, MSG]);
        assert!(messages("# frozen_string_literal: true\nx = 1\n").is_empty());
    }

    fn kind(line: &str) -> &'static str {
        let c = MagicComment::parse(line);
        if c.encoding_specified() {
            "encoding"
        } else if c.frozen_string_literal_specified() {
            "frozen"
        } else {
            "none"
        }
    }

    #[test]
    fn classifies_lines() {
        assert_eq!(kind("# encoding: ascii"), "encoding");
        assert_eq!(kind("# coding: utf-8"), "encoding");
        assert_eq!(kind("#Encoding: utf-8"), "encoding");
        assert_eq!(kind("# encoding:utf-8"), "none");
        assert_eq!(kind("# frozen_string_literal: true"), "frozen");
        assert_eq!(kind("# Frozen-String-Literal: yes  "), "frozen");
        assert_eq!(kind("# frozen_string_literal: true x"), "none");
        assert_eq!(
            kind("# frozen_string_literal: true encoding: utf-8"),
            "encoding"
        );
        assert_eq!(
            kind("# -*- frozen_string_literal: true; encoding: utf-8 -*-"),
            "encoding"
        );
        assert_eq!(kind("# -*- frozen_string_literal : true -*-"), "frozen");
        assert_eq!(kind("# -*- Encoding: utf-8 -*-"), "none");
        assert_eq!(kind("# vim: fileencoding=utf-8"), "none");
        assert_eq!(kind("# vim: ft=ruby, fileencoding=utf-8"), "encoding");
        assert_eq!(kind("# typed: true"), "none");
    }
}
