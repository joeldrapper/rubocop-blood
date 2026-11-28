//! `Lint/OrderedMagicComments`, on the file's leading comment lines.
//!
//! Upstream (rubocop 1.92.3) works on lines, not on the AST: it parses each
//! of `FrozenStringLiteral#leading_comment_lines` (the
//! `processed_source.lines` before the line of the first non-comment token,
//! or all of them when there is none) with `RuboCop::MagicComment.parse`,
//! notes the index of the latest comment that specifies an encoding and of
//! the latest other valid magic comment, stopping as soon as both are known,
//! and flags the encoding comment's whole line (`buffer.line_range`) when it
//! comes after the other one. The correction swaps the two lines' sources
//! with two `replace` calls.
//!
//! Parser-vs-Prism mapping: nothing of Prism's AST is used. The lines are
//! `SourceFile::line_text` (`Buffer#source_lines`, trimmed at a data
//! `__END__` as `ProcessedSource#lines` does); the tokens are
//! `FileContext::tokens` (`processed_source.tokens`); `MagicComment` is
//! `util::magic_comment`, upstream's regexps on Onigmo.
//!
//! The tokens are only lexed when the lines show an offense: a cheap scan
//! stops at the first line that cannot precede every token (one that is not
//! blank, a `#` comment, a `\` continuation or inside `=begin`/`=end`), which
//! keeps at least the leading comment lines. Since the search stops at the
//! first index where both lines are known, the exact lines give an offense
//! iff the scanned ones do and the encoding line comes before the first
//! non-comment token's line.

use super::util::magic_comment::MagicComment;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;

pub const COP_NAME: &str = "Lint/OrderedMagicComments";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OrderedMagicComments),
    notes: "0 diffs: spec corpus, src/default corpus repos, edge-case files \
            (Emacs/Vim/simple formats, =begin, __END__, CRLF, BOM, target 2.7 and 3.4); \
            autocorrect -a/-A native, 0 diffs",
};

const MSG: &str = "The encoding magic comment should precede all other magic comments.";

pub struct OrderedMagicComments;

pub struct Cfg;

impl super::NativeCop for OrderedMagicComments {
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
        let src = file.source;
        if src.raw.is_empty() {
            return vec![];
        }
        let lines: Vec<String> = (0..scan_limit(src))
            .map(|i| src.line_text(i).into_owned())
            .collect();
        let (Some(encoding_line), Some(other_line)) = magic_comment_lines(&lines) else {
            return vec![];
        };
        if encoding_line < other_line || encoding_line >= leading_comment_line_count(file) {
            return vec![];
        }
        let (b1, e1) = line_range(src, encoding_line);
        let (b2, e2) = line_range(src, other_line);
        // `Range#source` is Parser's buffer text: UTF-8, CRLF as LF.
        // `replace(range1, range2.source)`, `replace(range2, range1.source)`;
        // the corrector lists its edits by position: range2, the earlier line, first.
        let buffer = |b, e| {
            let mut out = Vec::new();
            src.buffer_bytes(b, e, &mut out);
            out
        };
        let edits = vec![
            Edit {
                begin: b2,
                end: e2,
                replacement: buffer(b1, e1),
                replacement_json: None,
            },
            Edit {
                begin: b1,
                end: e1,
                replacement: buffer(b2, e2),
                replacement_json: None,
            },
        ];
        vec![offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            b1,
            e1,
            Some(edits),
        )]
    }
}

/// How many lines the cheap scan keeps (see the module docs): every line
/// up to the first one no token-free prefix of a file can contain, or all
/// of them when that line holds a character the lexer may stop at.
fn scan_limit(src: &SourceFile) -> usize {
    let count = src.line_count();
    let mut in_embdoc = false;
    for i in 0..count {
        let line = src.line_text(i);
        // `=endfoo`/`=beginfoo` end/start an embedded document in Parser but
        // not in Prism (the 3.4+ engine): leave those files to the exact path.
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

/// `magic_comment_lines`: the indexes of the encoding comment and of the
/// other magic comment, as far as the search got.
fn magic_comment_lines(lines: &[String]) -> (Option<usize>, Option<usize>) {
    let mut found = (None, None);
    for (index, line) in lines.iter().enumerate() {
        let comment = MagicComment::parse(line);
        if comment.encoding_specified() {
            found.0 = Some(index);
        } else if comment.valid() {
            found.1 = Some(index);
        }
        if found.0.is_some() && found.1.is_some() {
            break;
        }
    }
    found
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
    let all: Vec<_> = (0..count).map(|i| src.line_text(i)).collect();
    if !all.iter().any(|l| l == "__END__") {
        return count;
    }
    let tokens = file.tokens();
    let last_token_line = tokens.as_slice().last().map_or(count, |t| tokens.line(t));
    all.iter()
        .enumerate()
        .position(|(ix, l)| ix >= last_token_line && l == "__END__")
        .unwrap_or(count)
}

/// `buffer.line_range(line0 + 1)` as raw byte offsets: the line up to the
/// LF that ends it (before the CR of a CRLF, which Parser's buffer drops),
/// or to the end of the source.
fn line_range(src: &SourceFile, line0: usize) -> (usize, usize) {
    let index = src.line_index();
    let begin = index.line_start(line0);
    if line0 + 1 >= index.line_count() {
        return (begin, src.raw.len());
    }
    let mut end = index.line_start(line0 + 1) - 1;
    if end > begin && src.raw[end - 1] == b'\r' {
        end -= 1;
    }
    (begin, end)
}
