//! `Style/RedundantPercentQ`, matched on Prism's AST.
//!
//! Upstream checks every Parser `str`/`dstr` with both `loc.begin` and
//! `loc.end` whose source starts with `%q`/`%Q`. In Prism terms that is a
//! `StringNode` or `InterpolatedStringNode` with an opening (and closing):
//! parts of a concatenation keep theirs, while the line pieces of a
//! multi-line literal and `%w`/`%W` elements have none, as in Parser.
//! Every test is a regexp on the node's source (the delimiters included),
//! here as byte scans. `node.str_type?` (in `acceptable_capital_q?`) is false
//! for a multi-line static `%Q`, which Parser splits into a `dstr`.

use super::style_string_literals::{double_quotes_required, line_chunks};
use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{InterpolatedStringNode, Location, Node, StringNode, Visit};
use std::cell::OnceCell;

pub const COP_NAME: &str = "Style/RedundantPercentQ";

const DYNAMIC_MSG: &str = ", or for dynamic strings that contain double quotes";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantPercentQ),
    notes: "zero diffs: spec corpus (incl. Lint/RedundantCopDisableDirective groups naming it), 5 repos (own + default config, and --only), autocorrect -a/-A --only on repos and spec corpus; edge fixtures (every delimiter, #{ in %q, escapes, multi-line, CRLF, lone CR, ISO-8859-1, binary, Shift_JIS, EUC-JP, BOM, heredoc-adjacent, &., numblock/itblock) at TargetRubyVersion 2.7 and 3.4 incl. edits and -a/-A; no options",
};

pub struct RedundantPercentQ;

struct Configured;

impl super::NativeCop for RedundantPercentQ {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node())
    }
}

pub fn check(source: &SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        buffer: OnceCell::new(),
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    /// `Buffer#source` with its map to raw offsets, when it differs from
    /// the raw bytes; built on the first `%q`/`%Q` literal.
    buffer: OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// The text Parser's buffer holds (UTF-8, CRLF turned into LF) and the
    /// raw byte range `begin..end` mapped into it. Every test is a regexp on
    /// `node.source`, so scanning the raw bytes would see the `\r` of `\r\n`
    /// and, in Shift_JIS, a `\` that is the second byte of a character.
    fn buffer_range(&self, begin: usize, end: usize) -> (&[u8], usize, usize) {
        match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => (&self.source.raw, begin, end),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                (buf, at(begin), at(end))
            }
        }
    }

    /// `check(node)` for a literal with `loc.begin`/`loc.end`; `content` is
    /// a `StringNode`'s content range (whether Parser makes it a `str` is
    /// decided here), `None` for an `InterpolatedStringNode` (a `dstr`).
    fn check(
        &mut self,
        loc: Location<'_>,
        opening: Location<'_>,
        closing: Location<'_>,
        content: Option<Location<'_>>,
    ) {
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let raw = &self.source.raw[begin..end];
        if !(raw.starts_with(b"%q") || raw.starts_with(b"%Q")) {
            return;
        }
        let capital = raw.starts_with(b"%Q");
        // `node.str_type?`: Parser splits a multi-line static literal into a
        // `dstr` of its lines.
        let str_type = content.is_some_and(|c| {
            let (buf, cb, ce) = self.buffer_range(c.start() as usize, c.end() as usize);
            line_chunks(buf, cb, ce, capital).len() <= 1
        });
        let (buf, b, e) = self.buffer_range(begin, end);
        let s = &buf[b..e];
        // interpolated_quotes?
        if s.contains(&b'\'') && s.contains(&b'"') {
            return;
        }
        // allowed_percent_q?
        let allowed = if capital {
            acceptable_capital_q(s, str_type)
        } else {
            acceptable_q(s)
        };
        if allowed {
            return;
        }
        let delimiter: &[u8] = if double_quotes_delimiter(s) {
            b"\""
        } else {
            b"'"
        };
        let edits = vec![
            Edit {
                begin: opening.start() as usize,
                end: opening.end() as usize,
                replacement: delimiter.to_vec(),
                replacement_json: None,
            },
            Edit {
                begin: closing.start() as usize,
                end: closing.end() as usize,
                replacement: delimiter.to_vec(),
                replacement_json: None,
            },
        ];
        let message = format!(
            "Use `{}` only for strings that contain both single quotes and double quotes{}.",
            if capital { "%Q" } else { "%q" },
            if capital { DYNAMIC_MSG } else { "" }
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(edits),
        ));
    }
}

/// `STRING_INTERPOLATION_REGEXP` (`/#\{.+\}/`): a `#{` followed, on the same
/// line, by at least one character and then a `}`.
fn interpolation_like(s: &[u8]) -> bool {
    (0..s.len().saturating_sub(1)).any(|i| {
        s[i] == b'#' && s[i + 1] == b'{' && {
            let rest = &s[i + 2..];
            let line = rest
                .iter()
                .position(|&b| b == b'\n')
                .map_or(rest, |n| &rest[..n]);
            line.iter().skip(1).any(|&b| b == b'}')
        }
    })
}

/// `src.scan(/\\./).any?(ESCAPED_NON_BACKSLASH)`: a backslash pair (scanned
/// left to right, `.` not matching a newline) whose second character is not
/// a backslash.
fn escaped_non_backslash(s: &[u8]) -> bool {
    let mut i = 0;
    while i < s.len() {
        if s[i] == b'\\' && i + 1 < s.len() && s[i + 1] != b'\n' {
            if s[i + 1] != b'\\' {
                return true;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    false
}

/// Whether some `"` is preceded by a maximal run of backslashes of odd
/// (`ESCAPED_QUOTE`) or even (`UNESCAPED_QUOTE`) length.
fn quote_with_backslash_run(s: &[u8], odd: bool) -> bool {
    s.iter().enumerate().any(|(i, &b)| {
        b == b'"' && {
            let run = s[..i].iter().rev().take_while(|&&c| c == b'\\').count();
            (run % 2 == 1) == odd
        }
    })
}

fn acceptable_q(s: &[u8]) -> bool {
    if interpolation_like(s) && s.contains(&b'\'') {
        return true;
    }
    escaped_non_backslash(s)
}

fn acceptable_capital_q(s: &[u8], str_type: bool) -> bool {
    s.contains(&b'"')
        && (interpolation_like(s)
            || (str_type && double_quotes_required(s))
            || (quote_with_backslash_run(s, true) && quote_with_backslash_run(s, false)))
}

/// `double_quotes_delimiter?`: `/\A%Q[^"]+\z|'/`, or a `%Q` with an escaped `"`.
fn double_quotes_delimiter(s: &[u8]) -> bool {
    if s.contains(&b'\'') {
        return true;
    }
    if let Some(rest) = s.strip_prefix(b"%Q")
        && !rest.is_empty()
        && !rest.contains(&b'"')
    {
        return true;
    }
    s.starts_with(b"%Q") && quote_with_backslash_run(s, true)
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        if let (Some(opening), Some(closing)) = (node.opening_loc(), node.closing_loc()) {
            self.check(node.location(), opening, closing, Some(node.content_loc()));
        }
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        if let (Some(opening), Some(closing)) = (node.opening_loc(), node.closing_loc()) {
            self.check(node.location(), opening, closing, None);
        }
        ruby_prism::visit_interpolated_string_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offenses(src: &[u8]) -> Vec<Offense> {
        let result = ruby_prism::parse(src);
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let source = SourceFile::from_bytes("t.rb".into(), src.to_vec());
        check(&source, &result.node())
    }

    fn run(src: &str) -> Vec<(String, String)> {
        offenses(src.as_bytes())
            .into_iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                let mut edits = o.edits.clone();
                edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
                for e in edits {
                    out.splice(e.begin..e.end, e.replacement);
                }
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn redundant_percent_q() {
        assert_eq!(run("%q('hi')")[0].1, "\"'hi'\"");
        assert_eq!(run("%q(\"hi\")")[0].1, "'\"hi\"'");
        assert_eq!(run("%Q(hi#{4})")[0].1, "\"hi#{4}\"");
        assert_eq!(run(r#"%Q(\"hi\")"#)[0].1, r#""\"hi\"""#);
        assert!(run(r#"%Q("hi\")"#).is_empty());
        assert!(run(r#"%Q("\thi")"#).is_empty());
        assert!(run("%q(it's #{foo})").is_empty());
        assert!(run(r"%q(\'foo\')").is_empty());
        assert_eq!(run(r"%q(\\foo\\)").len(), 1);
        assert_eq!(run("%Q(\n  \"x\\t\"\n)").len(), 1);
        assert!(run("\"%Q(a)#{b}\"").is_empty());
        assert_eq!(run("%Q(#{%q(x)})").len(), 2);
    }

    #[test]
    fn tests_run_on_the_buffer_source() {
        // CRLF: `node.source` has LF only.
        assert_eq!(run("%Q(\"x\"\r\n\\t)").len(), 1);
        assert!(run("%q(#{x}\r\n} it's)").is_empty());
        // Shift_JIS `\x95\x5c` is one character, not a backslash.
        let sjis = b"# encoding: shift_jis\na = %q(\x95\x5c)\nb = %q(\"\x95\x5c\")\n";
        assert_eq!(offenses(sjis).len(), 2);
    }
}
