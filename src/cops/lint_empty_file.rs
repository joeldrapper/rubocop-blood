//! `Lint/EmptyFile`, checked on the raw source.
//!
//! Upstream (rubocop 1.92.3) adds a global offense from
//! `on_new_investigation` when `processed_source.buffer.source` is empty,
//! or, with a falsy `AllowComments`, when every line of
//! `processed_source.lines` is `blank?` (`empty? || lstrip.empty?`, so only
//! NUL, `\t`, `\n`, `\v`, `\f`, `\r` and space) or a `comment_line?`
//! (`/^\s*#/`, ASCII `\s`, no NUL). Mapping decisions:
//!
//! * The buffer is empty exactly when the raw bytes are (a BOM is kept as a
//!   character, so a BOM-only file is neither empty nor blank).
//! * `buffer.source_lines` = the raw bytes split on `\n`. A CR before the LF
//!   (CRLF, which the buffer turns into LF) and a lone CR are whitespace for
//!   both predicates, so the raw lines classify like the buffer's. Both
//!   predicates only look at ASCII bytes, which never occur inside a
//!   multi-byte character of the encodings Parser accepts.
//! * `ProcessedSource#lines` drops everything from the first line equal to
//!   `__END__` at a 0-based index >= the line of the last token
//!   (`tokens.last.line`, comments included); with no tokens nothing is
//!   dropped, so `__END__` and its data count as code lines.
//! * The offense is global (`add_global_offense`: 1:1, length 0).

use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};

pub const COP_NAME: &str = "Lint/EmptyFile";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyFile),
    notes: "Verified 0 diffs: spec corpus, 5 src + 5 default repos, AllowComments: false on the 5 default repos, 28 edge files (empty, blank, BOM, CRLF, lone CR, NUL, VT/FF, multibyte, NBSP, =begin, __END__ variants, invalid UTF-8) under both AllowComments values. No corrector upstream.",
};

const MSG: &str = "Empty file detected.";

pub struct EmptyFile;

pub struct Cfg {
    allow_comments: bool,
}

impl super::NativeCop for EmptyFile {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            allow_comments: cop_config.get("AllowComments").is_some_and(|v| v.truthy()),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        let offending = raw.is_empty() || (!self.allow_comments && only_comments(file));
        if !offending {
            return vec![];
        }
        vec![Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message: MSG.to_string(),
            global: true,
            ..Offense::default()
        }]
    }
}

/// `processed_source.lines.all? { |line| line.blank? || comment_line?(line) }`.
fn only_comments(file: &super::FileContext<'_>) -> bool {
    let mut lines: Vec<&[u8]> = file.source.raw.split(|&b| b == b'\n').collect();
    let n = lines.len();
    // `line == '__END__'`; a CR ends a buffer line only as part of a CRLF.
    let marker = |ix: usize, l: &[u8]| l == b"__END__" || (ix + 1 < n && l == b"__END__\r");
    if lines.iter().enumerate().any(|(ix, l)| marker(ix, l)) {
        let tokens = file.tokens();
        let last_token_line = tokens.as_slice().last().map_or(n, |t| tokens.line(t));
        if let Some(end) = (last_token_line..n).find(|&ix| marker(ix, lines[ix])) {
            lines.truncate(end);
        }
    }
    lines.iter().all(|l| blank(l) || comment_line(l))
}

/// `String#blank?` from rubocop's core_ext: `lstrip` removes NUL and ASCII
/// whitespace.
fn blank(line: &[u8]) -> bool {
    line.iter().all(|&b| matches!(b, 0 | b'\t'..=b'\r' | b' '))
}

/// `/^\s*#/`.
fn comment_line(line: &[u8]) -> bool {
    line.iter()
        .find(|&&b| !matches!(b, b'\t'..=b'\r' | b' '))
        .is_some_and(|&b| b == b'#')
}
