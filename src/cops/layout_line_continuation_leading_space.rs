//! `Layout/LineContinuationLeadingSpace` (rubocop 1.92.3), on Prism.
//!
//! Upstream's `on_dstr` walks the raw source lines (`raw_source.lines`, CR
//! kept) a `dstr` spans, two at a time, and checks every line that ends in
//! a backslash-newline that no multi-line child of the `dstr` covers.
//!
//! Which Parser `dstr`s reach the checks: a `dstr` is either one literal
//! that Parser splits at its newlines (`'a<newline>b'`, `"a#{b}<newline>c"`,
//! `%W` elements with interpolation) or a juxtaposition of literals
//! (`'a' \ 'b'`). In the first kind the children are contiguous from the
//! literal's first line to its last, so every line but the last is covered
//! and nothing is ever checked. Only the second kind matters: Prism's
//! `InterpolatedStringNode` without an opening, whose parts are exactly
//! Parser's children with the same ranges (a heredoc part is its opener in
//! both). The coverage test only reads the union of the children's line
//! spans, and Parser's line pieces of a literal have the same union as
//! Prism's part, so every non-heredoc `InterpolatedStringNode` is checked
//! with its parts as the children. A heredoc `dstr` spans one line (its
//! opener) and has no pair of lines to check.
//!
//! Upstream quirks kept:
//!
//! * The lines include a heredoc body that sits inside a concatenation, so
//!   a body line ending in `\` is checked too.
//! * Positions are a buffer offset plus raw line lengths: every CRLF line of
//!   the `dstr` before the checked pair shifts the offense one character to
//!   the right (a CRLF line itself never ends in `"\\\n"`, so an all-CRLF
//!   file has no offenses).
//! * The corrector block reads the other line with a regexp that need not
//!   match: in trailing style a first line that does not end in a quote
//!   (`%q(a) \`, `<<~X \`), in leading style a second line that does not
//!   start with one (a heredoc body line). `nil.length` then raises
//!   `NoMethodError`, the offense is dropped and the rest of the `dstr` is
//!   skipped.
//! * `end_with?("\\\n")` only matches at a character boundary, so a
//!   Shift_JIS line ending in a trail byte `5C` is no continuation.
//! * The trailing-style match runs on the whole raw line, so the spaces
//!   after the opening quote of a part that spans lines include the line
//!   break.

use super::FileContext;
use super::nodes::Kind;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::LineIndex;
use ruby_prism::InterpolatedStringNode;
use std::collections::HashSet;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&LineContinuationLeadingSpace),
    status: super::Status::Verified,
    notes: "zero diffs: spec corpus, 5 repos src/default, rubocop spec suite, EnforcedStyle trailing/leading on rails/discourse, both styles (and AutoCorrect: false) on hand-written edge sets at 2.7 and 3.4 (quoted/interpolated/%q pieces, heredocs in concatenations, comments, directives, CRLF position drift, BOM, multibyte, tabs/\\v/\\f, Latin-1, binary, Shift_JIS/CP932/EUC-JP trail-byte backslashes, __END__, the NoMethodError when the other line has no quote), -a/-A on repos, the spec mini corpus and the edge sets; unknown EnforcedStyle values are rejected by upstream's config validation",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/LineContinuationLeadingSpace";
const MSG_LEADING: &str = "Move trailing spaces to the start of the next line.";
const MSG_TRAILING: &str = "Move leading spaces to the end of the previous line.";

/// The native-cop hook.
pub struct LineContinuationLeadingSpace;

#[derive(Debug, Clone, Default)]
pub struct Cfg {
    /// `cop_config['EnforcedStyle'] == 'leading'`; anything else is trailing.
    pub leading: bool,
}

impl super::NativeCop for LineContinuationLeadingSpace {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            leading: cop_config.str("EnforcedStyle") == Some("leading"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            idx: file.source.line_index(),
            buffer_len: file.source.line_index().char_offset(file.source.raw.len()),
            seen: HashSet::new(),
            offenses: vec![],
        };
        for (_, node) in file.nodes().of(Kind::InterpolatedStringNode) {
            v.visit_interpolated_string_node(&node.as_interpolated_string_node().unwrap());
        }
        v.offenses
    }
}

/// An exception upstream's `on_dstr` raises.
struct Raised {
    class: &'static str,
    message: String,
}

impl Raised {
    fn no_length() -> Raised {
        Raised {
            class: "NoMethodError",
            message: "undefined method `length' for nil".into(),
        }
    }

    fn out_of_bounds(begin: usize, end: usize) -> Raised {
        Raised {
            class: "IndexError",
            message: format!("The range {begin}...{end} is outside the bounds of the source"),
        }
    }
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    idx: &'a LineIndex,
    /// Characters in Parser's buffer (`source_buffer.source.size`).
    buffer_len: usize,
    /// `current_offense_locations`, as buffer character offsets.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'pr> Checker<'_, '_> {
    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        let heredoc = node
            .opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"<<"));
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        // A one-line `dstr` (a heredoc's is its opener) has no pair of lines.
        if !heredoc && self.idx.line_of(begin) < self.idx.line_of(end) {
            let children: Vec<(usize, usize)> = node
                .parts()
                .iter()
                .map(|p| {
                    let l = p.location();
                    (l.start() as usize, l.end() as usize)
                })
                .collect();
            if let Err(e) = self.on_dstr(begin, end, &children) {
                let (line, column) = self.idx.line_col(begin);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: e.class.into(),
                    message: e.message,
                });
            }
        }
    }
}

impl Checker<'_, '_> {
    /// Upstream's `on_dstr` for a `dstr` at bytes `begin..end` whose
    /// children are at `children`.
    fn on_dstr(
        &mut self,
        begin: usize,
        end: usize,
        children: &[(usize, usize)],
    ) -> Result<(), Raised> {
        if !self.file.source.text(begin, end).contains('\\') {
            return Ok(());
        }
        let raw = &self.file.source.raw;
        let first_line0 = self.idx.line_of(begin);
        let last_line0 = self.idx.line_of(end);
        // `(c.first_line...c.last_line)` of each multi-line child.
        let covered: Vec<(usize, usize)> = children
            .iter()
            .map(|&(b, e)| (self.idx.line_of(b), self.idx.line_of(e)))
            .filter(|&(f, l)| l > f)
            .collect();
        let line_range = |line0: usize| -> (usize, usize) {
            let b = self.idx.line_start(line0);
            let e = if line0 + 1 < self.idx.line_count() {
                self.idx.line_start(line0 + 1)
            } else {
                raw.len()
            };
            (b, e)
        };
        // `node.source_range.begin_pos - node.source_range.column`, then
        // raw line lengths added to it. `Buffer#source=` re-tags
        // `raw_source` (the same string) with the magic comment's encoding,
        // so `String#length` counts the characters the buffer has, plus the
        // CR of a CRLF.
        let mut end_of_first_line = self.idx.char_offset(self.idx.line_start(first_line0));
        for line0 in first_line0..last_line0 {
            let (b, e) = line_range(line0);
            let one = &raw[b..e];
            let two = {
                let (b, e) = line_range(line0 + 1);
                &raw[b..e]
            };
            end_of_first_line += self.idx.char_len(b, e) + usize::from(one.ends_with(b"\r\n"));
            if !self.continuation(one) || covered.iter().any(|&(f, l)| f <= line0 && line0 < l) {
                continue;
            }
            if self.cfg.leading {
                self.investigate_leading_style(one, two, end_of_first_line)?;
            } else {
                self.investigate_trailing_style(one, two, end_of_first_line)?;
            }
        }
        Ok(())
    }

    /// `line.end_with?("\\\n")`: Ruby only matches the suffix at a
    /// character boundary, so a Shift_JIS/CP932 line ending in `ソ` (`83 5C`)
    /// plus a newline is not a continuation.
    fn continuation(&self, line: &[u8]) -> bool {
        if !line.ends_with(b"\\\n") {
            return false;
        }
        let target = line.len() - 2;
        let mut i = 0;
        while i < target {
            i += self.file.source.char_len_at(line, i);
        }
        i == target
    }

    fn investigate_leading_style(
        &mut self,
        one: &[u8],
        two: &[u8],
        end_of_first_line: usize,
    ) -> Result<(), Raised> {
        // LEADING_STYLE_OFFENSE: /(?<trailing_spaces>\s+)(?<ending>['"]\s*\\\n)/
        let Some(q) = line_1_ending(one) else {
            return Ok(());
        };
        let spaces_begin = space_run_before(one, q);
        if spaces_begin == q {
            return Ok(());
        }
        let ending_len = one.len() - q;
        let end_pos = end_of_first_line - ending_len;
        let begin_pos = end_pos - (q - spaces_begin);
        let spaces = &one[spaces_begin..q];
        self.add_offense(begin_pos, end_pos, MSG_LEADING, spaces, || {
            let beginning = line_2_beginning(two).ok_or_else(Raised::no_length)?;
            Ok(end_of_first_line + beginning)
        })
    }

    fn investigate_trailing_style(
        &mut self,
        one: &[u8],
        two: &[u8],
        end_of_first_line: usize,
    ) -> Result<(), Raised> {
        // TRAILING_STYLE_OFFENSE: /(?<beginning>\A\s*['"])(?<leading_spaces>\s+)/
        let Some(beginning) = line_2_beginning(two) else {
            return Ok(());
        };
        let spaces_end = beginning
            + two[beginning..]
                .iter()
                .take_while(|&&b| is_space(b))
                .count();
        if spaces_end == beginning {
            return Ok(());
        }
        let begin_pos = end_of_first_line + beginning;
        let end_pos = begin_pos + (spaces_end - beginning);
        let spaces = &two[beginning..spaces_end];
        self.add_offense(begin_pos, end_pos, MSG_TRAILING, spaces, || {
            let q = line_1_ending(one).ok_or_else(Raised::no_length)?;
            Ok(end_of_first_line - (one.len() - q))
        })
    }

    /// `add_offense(range_between(begin_pos, end_pos))` with the cop's
    /// corrector block: `insert_pos` computes where the spaces go (and may
    /// raise), then `autocorrect` removes the offense range and inserts
    /// `spaces` there. Positions are buffer character offsets.
    /// The raw byte where buffer character offset `c` begins (past the
    /// end, as many bytes past it).
    fn byte_at_char(&self, c: usize) -> usize {
        super::util::byte_at_char(self.file.source, c)
    }

    fn add_offense(
        &mut self,
        begin_pos: usize,
        end_pos: usize,
        message: &str,
        spaces: &[u8],
        insert_pos: impl FnOnce() -> Result<usize, Raised>,
    ) -> Result<(), Raised> {
        if !self.seen.insert((begin_pos, end_pos)) {
            return Ok(());
        }
        let begin = self.byte_at_char(begin_pos);
        let end = self.byte_at_char(end_pos);
        let mut edits = vec![];
        if self.file.enabled_lines(COP_NAME, begin, end) {
            let pos = insert_pos()?;
            // `corrector.remove(offense_range)`, then
            // `corrector.replace(range_between(pos, pos), spaces)`.
            if end_pos > self.buffer_len {
                return Err(Raised::out_of_bounds(begin_pos, end_pos));
            }
            if pos > self.buffer_len {
                return Err(Raised::out_of_bounds(pos, pos));
            }
            let at = self.byte_at_char(pos);
            edits.push(Edit {
                begin,
                end,
                replacement: vec![],
                replacement_json: None,
            });
            edits.push(Edit {
                begin: at,
                end: at,
                replacement: spaces.to_vec(),
                replacement_json: None,
            });
            edits.sort_by_key(|e| e.begin);
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            edits,
            ..Default::default()
        });
        Ok(())
    }
}

/// Ruby's `\s`: space, `\t`, `\n`, `\v`, `\f`, `\r`.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// Where `LINE_1_ENDING` (`/['"]\s*\\\n/`) matches in a line ending in
/// `"\\\n"`: the quote that only spaces separate from the backslash.
fn line_1_ending(line: &[u8]) -> Option<usize> {
    if !line.ends_with(b"\\\n") {
        return None;
    }
    let body = &line[..line.len() - 2];
    let q = body.iter().rposition(|&b| !is_space(b))?;
    matches!(body[q], b'\'' | b'"').then_some(q)
}

/// The start of the run of spaces that ends at `q`.
fn space_run_before(line: &[u8], q: usize) -> usize {
    q - line[..q].iter().rev().take_while(|&&b| is_space(b)).count()
}

/// The length of the `LINE_2_BEGINNING` (`/\A\s*['"]/`) match, if any.
fn line_2_beginning(line: &[u8]) -> Option<usize> {
    let n = line.iter().take_while(|&&b| is_space(b)).count();
    matches!(line.get(n), Some(b'\'' | b'"')).then_some(n + 1)
}

#[cfg(test)]
mod tests;
