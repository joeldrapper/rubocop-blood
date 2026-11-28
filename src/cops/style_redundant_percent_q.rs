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
use ruby_prism::{InterpolatedStringNode, Location, Node, StringNode, Visit};

pub const COP_NAME: &str = "Style/RedundantPercentQ";

const DYNAMIC_MSG: &str = ", or for dynamic strings that contain double quotes";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&RedundantPercentQ),
    notes: "zero offense diffs: spec corpus, real-world corpus (default and own config); no options",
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
        check(&file.source.raw, &file.parse.node())
    }
}

pub fn check(src: &[u8], root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        src,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `check(node)` for a literal with `loc.begin`/`loc.end`; `str_type`
    /// is whether Parser makes it a `str`.
    fn check(
        &mut self,
        loc: Location<'_>,
        opening: Location<'_>,
        closing: Location<'_>,
        str_type: bool,
    ) {
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let raw = &self.src[begin..end];
        if !(raw.starts_with(b"%q") || raw.starts_with(b"%Q")) {
            return;
        }
        // `node.source` comes from Parser's buffer, which drops the `\r` of `\r\n`.
        let normalized;
        let s: &[u8] = if raw.windows(2).any(|w| w == b"\r\n") {
            normalized = normalize_crlf(raw);
            &normalized
        } else {
            raw
        };
        let capital = s.starts_with(b"%Q");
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

fn normalize_crlf(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    for (i, &b) in s.iter().enumerate() {
        if b == b'\r' && s.get(i + 1) == Some(&b'\n') {
            continue;
        }
        out.push(b);
    }
    out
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
            let content = node.content_loc();
            let interpolating = opening.as_slice().starts_with(b"%Q");
            let str_type = line_chunks(
                self.src,
                content.start() as usize,
                content.end() as usize,
                interpolating,
            )
            .len()
                <= 1;
            self.check(node.location(), opening, closing, str_type);
        }
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        if let (Some(opening), Some(closing)) = (node.opening_loc(), node.closing_loc()) {
            self.check(node.location(), opening, closing, false);
        }
        ruby_prism::visit_interpolated_string_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &result.node())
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
}
