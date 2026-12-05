//! `Layout/EmptyLines`: two or more consecutive blank lines.
//!
//! A port of upstream's token-based cop (rubocop 1.92.3), quirks included:
//!
//! * Only lines holding a token's *start* count as code (`token.line`), so
//!   blank lines inside a multi-line token (an `=begin`/`=end` comment, a
//!   string literal spanning lines) are checked too when the token starts
//!   two or more lines before the next token's line. Heredoc bodies and
//!   multi-line strings are split into one token per line by the lexer, so
//!   their blank lines mostly come out as token lines and are not reported.
//! * The quick exit looks for `"\n\n\n"` in the buffer's source, where every
//!   CRLF is LF (`"\r\r\n"` keeps one CR, so three such lines don't match).
//! * Emptiness is `processed_source[i].empty?`: `Buffer#source_lines`, whose
//!   `chomp!` also drops one CR before the LF, from `ProcessedSource#lines`,
//!   which ends at a `__END__` line at or after the last token's line.
//!   Indexing past those lines is `nil.empty?` there, a `NoMethodError` that
//!   aborts the cop; the offenses added before it stay, and the error is
//!   reported as upstream's `Commissioner` reports it (see [`check`]).
//! * The offense is `source_range(buffer, line, 0)`: the first character of
//!   the blank line (its LF, which is a CRLF in the raw file, or a lone CR
//!   that `chomp!` hid), and the correction removes it.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use crate::tokens::Tokens;

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLines),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus (23 offenses), 10 repo dirs src/default (264), TargetRubyVersion 2.7, 81 edge-case files (121) (CRLF, `\\r\\r\\n`, BOM, multibyte, binary, heredocs, `=begin`, `__END__`, directives, syntax errors), also under 2.7; no options. Upstream's `NoMethodError` (a heredoc on the last token's line holding `__END__` before blank lines in an interpolation) reproduced as a cop error.",
};

pub const COP_NAME: &str = "Layout/EmptyLines";
const MSG: &str = "Extra blank line detected.";
const LINE_OFFSET: usize = 2;

pub struct EmptyLines;

impl super::NativeCop for EmptyLines {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(EmptyLines))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for EmptyLines {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let (offenses, raised) = check(file.source, file.tokens());
        if raised {
            // `on_new_investigation` has no node: no line or column.
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: None,
                column: None,
                class: "NoMethodError".into(),
                message: "undefined method `empty?' for nil".into(),
            });
        }
        offenses
    }
}

/// Runs the cop over one file and its tokens: the offenses, and whether
/// upstream raises `NoMethodError` after adding them.
pub fn check(src: &SourceFile, tokens: &Tokens<'_>) -> (Vec<Offense>, bool) {
    let mut offenses = vec![];
    let toks = tokens.as_slice();
    let Some(last) = toks.last() else {
        return (offenses, false);
    };
    if !consecutive_blank_lines_possible(&src.raw) {
        return (offenses, false);
    }

    let lines = Lines::new(src, tokens.line(last));
    let mut token_lines: Vec<usize> = toks.iter().map(|t| tokens.line(t)).collect();
    token_lines.sort_unstable();
    token_lines.dedup();

    let mut prev_line = 1;
    for cur_line in token_lines {
        if cur_line.saturating_sub(prev_line) > LINE_OFFSET {
            for line in (prev_line + 1)..cur_line {
                // `processed_source[line - 2].empty? && processed_source[line - 1].empty?`
                match lines.empty(line - 2) {
                    None => return (offenses, true), // upstream: NoMethodError
                    Some(false) => continue,
                    Some(true) => {}
                }
                match lines.empty(line - 1) {
                    None => return (offenses, true),
                    Some(false) => continue,
                    Some(true) => {}
                }
                let begin = src.line_index().line_start(line - 1);
                let end = first_char_end(&src.raw, begin);
                offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: MSG.to_string(),
                    begin,
                    end,
                    correctable: true,
                    edits: vec![Edit {
                        begin,
                        end,
                        replacement: vec![],
                        replacement_json: None,
                    }],
                    ..Default::default()
                });
            }
        }
        prev_line = cur_line;
    }
    (offenses, false)
}

/// `buffer.source.include?("\n\n\n")`, with CRLF read as LF.
fn consecutive_blank_lines_possible(raw: &[u8]) -> bool {
    let mut run = 0;
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\n' {
            run += 1;
            if run == 3 {
                return true;
            }
        } else if !(raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n')) {
            run = 0;
        }
        i += 1;
    }
    false
}

/// The byte end of the one buffer character at `begin` (a line start): a
/// CRLF is one character there.
fn first_char_end(raw: &[u8], begin: usize) -> usize {
    if begin >= raw.len() {
        return begin;
    }
    if raw[begin] == b'\r' && raw.get(begin + 1) == Some(&b'\n') {
        begin + 2
    } else {
        begin + 1
    }
}

/// `ProcessedSource#lines`: `Buffer#source_lines`, cut at the first
/// `__END__` line at or after the last token's line.
struct Lines<'a> {
    src: &'a SourceFile,
    len: usize,
}

impl<'a> Lines<'a> {
    fn new(src: &'a SourceFile, last_token_line: usize) -> Lines<'a> {
        let all = src.line_count();
        let len = (last_token_line..all)
            .find(|&ix| src.line_bytes(ix).as_ref() == b"__END__")
            .unwrap_or(all);
        Lines { src, len }
    }

    /// `processed_source[ix].empty?`, or `None` where that line is `nil`.
    fn empty(&self, ix: usize) -> Option<bool> {
        (ix < self.len).then(|| self.src.line_bytes(ix).is_empty())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    /// (1-based line, byte begin, byte end) of each offense.
    fn run(src: &[u8]) -> Vec<(usize, usize, usize)> {
        run_raised(src).0
    }

    fn run_raised(src: &[u8]) -> (Vec<(usize, usize, usize)>, bool) {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.to_vec());
        let tokens = Tokens::new(&file);
        let (offenses, raised) = check(&file, &tokens);
        let found = offenses
            .iter()
            .map(|o| {
                assert_eq!(o.edits.len(), 1);
                assert_eq!((o.edits[0].begin, o.edits[0].end), (o.begin, o.end));
                (file.line_index().line_of(o.begin) + 1, o.begin, o.end)
            })
            .collect();
        (found, raised)
    }

    #[test]
    fn reports_each_extra_blank_line() {
        assert_eq!(run(b"a\n\n\nb\n"), [(3, 3, 4)]);
        assert_eq!(run(b"a\n\n\n\nb\n"), [(3, 3, 4), (4, 4, 5)]);
        assert_eq!(run(b"a\n\nb\n"), []);
        assert_eq!(run(b"\n\n\na\n"), [(2, 1, 2), (3, 2, 3)]);
    }

    #[test]
    fn no_tokens_or_only_trailing_blank_lines() {
        assert_eq!(run(b"\n\n\n\n"), []);
        assert_eq!(run(b""), []);
        assert_eq!(run(b"a\n\n\n\n"), []);
    }

    #[test]
    fn comments_and_crlf() {
        // Comments are tokens too.
        assert_eq!(run(b"a\n\n# c\n\nb\n"), []);
        assert_eq!(run(b"a\r\n\r\n\r\nb\r\n"), [(3, 5, 7)]);
        // `\r\r\n`: no "\n\n\n" in the buffer source.
        assert_eq!(run(b"a\r\r\n\r\r\n\r\r\nb\r\n"), []);
    }

    #[test]
    fn blank_lines_in_heredocs_and_begin_end() {
        assert_eq!(run(b"x = <<~T\n  a\n\n\n\n  b\nT\n"), []);
        assert_eq!(run(b"=begin\n\n\n\n=end\nx\n"), [(3, 8, 9), (4, 9, 10)]);
    }

    #[test]
    fn stops_where_upstream_raises() {
        // `ProcessedSource#lines` ends at the heredoc's `__END__` (line 6,
        // after the last token's line), so line 9 is `nil` upstream.
        let src = b"x\n\n\n\nfoo(<<~X)\n__END__\n#{a\n\n\n\n}\nX\n";
        assert_eq!(run_raised(src), (vec![(3, 3, 4), (4, 4, 5)], true));
        assert!(!run_raised(b"a\n\n\n\nb\n").1);
    }

    #[test]
    fn possible_check_reads_crlf_as_lf() {
        assert!(consecutive_blank_lines_possible(b"a\n\n\nb"));
        assert!(consecutive_blank_lines_possible(b"a\r\n\r\n\r\nb"));
        assert!(!consecutive_blank_lines_possible(b"a\n\n b\n\n"));
        assert!(!consecutive_blank_lines_possible(b"a\r\r\n\r\r\n\r\r\nb"));
    }

    #[test]
    fn first_char_end_spans_crlf() {
        assert_eq!(first_char_end(b"\r\nx", 0), 2);
        assert_eq!(first_char_end(b"\r\r\n", 0), 1);
        assert_eq!(first_char_end(b"\nx", 0), 1);
        assert_eq!(first_char_end(b"x", 1), 1);
    }
}
