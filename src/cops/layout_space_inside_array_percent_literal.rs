//! `Layout/SpaceInsideArrayPercentLiteral`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_array` on every array whose `loc.begin`
//! is `%i(` / `%I(` / `%w(` / `%W(` (the `PercentLiteral` mixin's `process`),
//! scans the source between the delimiters (`contents_range`) with
//! `MULTIPLE_SPACES_BETWEEN_ITEMS_REGEX` and reports the first group of each
//! match, corrected by replacing it with one space.
//!
//! In Prism every `%i %I %w %W` literal is an `ArrayNode` whose opening
//! location is Parser's `loc.begin` and whose closing location is its
//! `loc.end`, wherever it appears (pattern matching included). The scan runs
//! on the raw source bytes, interpolated code (`%W(#{a  b})`) and heredoc
//! bodies between the delimiters included, as upstream's does.
//!
//! No tokens: the cop and `MatchRange` only use node locations and the
//! source.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ArrayNode, Visit};

pub const COP_NAME: &str = "Layout/SpaceInsideArrayPercentLiteral";

const MSG: &str = "Use only a single space inside array percent literal.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceInsideArrayPercentLiteral),
    notes: "0 diffs incl. -a/-A: spec corpus (64 offenses), 5 default repos + 2 config variants (25), edge cases (281: %w %W %i %I x 15 delimiters, multi-line, escaped spaces, interpolation, heredoc, tabs, CRLF, BOM, Latin-1)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceInsideArrayPercentLiteral;

struct Settings;

impl super::NativeCop for SpaceInsideArrayPercentLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: &file.source.raw,
            index: file.source.line_index(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    index: &'a crate::source::LineIndex,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `on_array` → `PercentLiteral#process(node, '%i', '%I', '%w', '%W')`:
    /// `loc.begin` starts with `%` and its source minus the delimiter is one
    /// of the four types.
    fn on_array(&mut self, node: &ArrayNode<'_>) {
        let (Some(open), Some(close)) = (node.opening_loc(), node.closing_loc()) else {
            return;
        };
        let begin = open.as_slice();
        // `type`: `loc.begin.source[0..-2]` (delimiters are one ASCII byte).
        if !matches!(&begin[..begin.len() - 1], b"%i" | b"%I" | b"%w" | b"%W") {
            return;
        }
        self.on_percent_literal(open.end() as usize, close.start() as usize);
    }

    /// `on_percent_literal`: one offense per match of
    /// `each_unnecessary_space_match` on `contents_range(node)`
    /// (`loc.begin.end_pos...loc.end.begin_pos`), corrected with
    /// `corrector.replace(range, ' ')`.
    fn on_percent_literal(&mut self, begin: usize, end: usize) {
        // A byte starts a character unless the line index skips it (a
        // continuation byte in the file's encoding).
        let index = self.index;
        let starts_char =
            |i: usize| index.char_offset(begin + i + 1) > index.char_offset(begin + i);
        for (b, e) in unnecessary_spaces(&self.src[begin..end], starts_char) {
            let (b, e) = (begin + b, begin + e);
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: b,
                end: e,
                correctable: true,
                edits: vec![Edit {
                    begin: b,
                    end: e,
                    replacement: b" ".to_vec(),
                    replacement_json: None,
                }],
                ..Offense::default()
            });
        }
    }
}

/// Ruby's `\s` (`[ \t\r\n\f\v]`); `\S` is every other character, multibyte
/// ones included.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b'\x0c' | b'\x0b')
}

/// `MatchRange#each_match_range(range, MULTIPLE_SPACES_BETWEEN_ITEMS_REGEX)`:
/// the byte range of group 1 of each match of
/// `/(?:[\S&&[^\\]](?:\\ )*)( {2,})(?=\S)/` found by `String#scan`.
///
/// The regexp's backtracking never succeeds where the greedy path fails
/// (fewer `\ ` repetitions leave a `\` where a space is needed; fewer spaces
/// leave a space where `\S` is needed), so each start position is tried
/// greedily once. The regexp runs on characters, not bytes: in Shift_JIS a
/// multibyte character can end in byte `0x5c` (`\`), and it is still one
/// `\S` character, so only character starts (`starts_char`, relative to `s`)
/// are tried and a character is consumed whole. A match ends after the
/// spaces, where `scan` resumes.
fn unnecessary_spaces(s: &[u8], starts_char: impl Fn(usize) -> bool) -> Vec<(usize, usize)> {
    let char_end = |i: usize| {
        let mut j = i + 1;
        while j < s.len() && !starts_char(j) {
            j += 1;
        }
        j
    };
    let mut out = vec![];
    let mut start = 0;
    while start < s.len() {
        let x = s[start];
        let first_end = char_end(start);
        // `[\S&&[^\\]]`: a single-byte `\` or space is excluded.
        if first_end == start + 1 && (is_space(x) || x == b'\\') {
            start = first_end;
            continue;
        }
        // `(?:\\ )*`
        let mut i = first_end;
        while s.get(i) == Some(&b'\\') && s.get(i + 1) == Some(&b' ') {
            i += 2;
        }
        // `( {2,})(?=\S)`
        let spaces = i;
        while s.get(i) == Some(&b' ') {
            i += 1;
        }
        if i - spaces >= 2 && s.get(i).is_some_and(|&b| !is_space(b)) {
            out.push((spaces, i));
            start = i;
        } else {
            start = first_end;
        }
    }
    out
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        self.on_array(node);
        ruby_prism::visit_array_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::unnecessary_spaces;

    fn unnecessary_spaces_utf8(s: &[u8]) -> Vec<(usize, usize)> {
        unnecessary_spaces(s, |i| s[i] & 0xc0 != 0x80)
    }

    #[test]
    fn matches_like_the_upstream_regexp() {
        assert_eq!(unnecessary_spaces_utf8(b"1   2"), [(1, 4)]);
        assert_eq!(unnecessary_spaces_utf8(b"1   2   3"), [(1, 4), (5, 8)]);
        assert_eq!(unnecessary_spaces_utf8(b"a\\   b \\ c"), [(3, 5)]);
        assert_eq!(unnecessary_spaces_utf8(b"a\\  b\\ \\  c"), []);
        assert_eq!(unnecessary_spaces_utf8(b"a b c"), []);
        assert_eq!(unnecessary_spaces_utf8(b"a b\n   c"), []);
        assert_eq!(unnecessary_spaces_utf8(b"  a  "), []);
        assert_eq!(unnecessary_spaces_utf8(b"a\t  b"), []);
        assert_eq!(unnecessary_spaces_utf8(b"a  \tb"), []);
        assert_eq!(unnecessary_spaces_utf8(b"\\\\  b"), []);
        assert_eq!(unnecessary_spaces_utf8("é  b".as_bytes()), [(2, 4)]);
        // Shift_JIS `表` is `95 5c`: one `\S` character, not a backslash.
        let sjis = b"a \x95\x5c  b";
        assert_eq!(unnecessary_spaces(sjis, |i| i != 3), [(4, 6)]);
        assert_eq!(unnecessary_spaces(sjis, |_| true), []);
    }
}
