//! `Style/TrailingCommaInArrayLiteral`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `array` whose `loc.begin`
//! is `[` (`square_brackets?`) and that has children, through the
//! `TrailingComma` mixin's `check_literal` (see
//! [`super::style_trailing_comma_in_arguments::trailing_comma`]). In Prism
//! terms that is an `ArrayNode` whose `opening_loc` is `[`: percent literals
//! (`%w[...]`, `%i[...]`) open with `%`, and implicit arrays (`a = 1, 2`,
//! `a = *b`) have no opening. Array patterns (`in [a, b]`) are
//! `ArrayPatternNode`s in Prism and `array_pattern`s in Parser, so neither
//! side checks them.
//!
//! The children are Prism's elements with the same ranges Parser gives
//! them (a braceless `a: 1` element is a `KeywordHashNode` / `hash`, a
//! heredoc's range is its opening in both). The checked text runs from the
//! end of the last element to the `]`.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::Offense;
use crate::source::LineIndex;
use ruby_prism::ArrayNode;
use std::collections::HashSet;

use super::style_trailing_comma_in_arguments::trailing_comma::{self, Ctx, Item, Style, Subject};

pub const COP_NAME: &str = "Style/TrailingCommaInArrayLiteral";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TrailingCommaInArrayLiteral),
    notes: "0 diffs: spec corpus (g01-g04), 10 corpus variants (copdiff + difftest), -a/-A difftests (corpus + spec mini corpus); fixtures for all 4 EnforcedStyleForMultiline values plus invalid/custom/non-string styles (same config error), TargetRubyVersion 2.6/3.4, CRLF, latin-1 magic encoding, UTF-8, no final newline, heredocs (plain, method-chained, in call args, in hash values), comments before/after the comma, disable directives, nested arrays, braceless-hash items, splats, csend, `::Const`, `_1`/`it` blocks, %w/pattern/index/masgn non-arrays, each style corrected with -a/-A",
};

const KIND: &str = "item of %<article>s array";

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingCommaInArrayLiteral;

#[derive(Debug, Clone, Copy)]
pub struct Config {
    pub style: Style,
}

impl super::NativeCop for TrailingCommaInArrayLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config {
            style: trailing_comma::configured_style(cop_config)?,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(
            &file.source.raw,
            file.source.line_index(),
            file.parse,
            file.nodes(),
            self.style,
        )
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    src: &[u8],
    lines: &LineIndex,
    parse: &ruby_prism::ParseResult<'_>,
    nodes: &super::nodes::NodeIndex<'_>,
    style: Style,
) -> Vec<Offense> {
    let comments = trailing_comma::comment_index(parse, lines);
    let mut v = Checker {
        ctx: Ctx {
            src,
            lines,
            comments: &comments,
            style,
            cop_name: COP_NAME,
        },
        offenses: vec![],
        seen: HashSet::new(),
    };
    for (_, node) in nodes.of(Kind::ArrayNode) {
        v.on_array(&node.as_array_node().unwrap());
    }
    v.offenses
}

struct Checker<'a> {
    ctx: Ctx<'a>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_> {
    /// `on_array` -> `check_literal(node, 'item of %<article>s array')`.
    fn on_array(&mut self, node: &ArrayNode<'_>) {
        let (Some(open), Some(close)) = (node.opening_loc(), node.closing_loc()) else {
            return;
        };
        if open.as_slice() != b"[" {
            return;
        }
        let items: Vec<Item> = node
            .elements()
            .iter()
            .map(|e| {
                let l = e.location();
                Item {
                    begin: l.start() as usize,
                    end: l.end() as usize,
                    heredoc: trailing_comma::heredoc(&e),
                    no_put: false,
                }
            })
            .collect();
        let Some(&last) = items.last() else {
            return;
        };
        let loc = node.location();
        let close = (close.start() as usize, close.end() as usize);
        let subject = Subject {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            elements: items.iter().map(|i| (i.begin, i.end)).collect(),
            end_loc: close,
            call: None,
            items,
        };
        let first_new = self.offenses.len();
        self.ctx.check(
            &subject,
            KIND,
            last.end,
            close.0,
            &mut self.offenses,
            &mut self.seen,
        );
        // `put_comma` corrects with `corrector.insert_after(last_item, ',')`:
        // an insertion anchored to the whole item, not a replacement.
        for o in &mut self.offenses[first_new..] {
            if o.message.starts_with("Put a") {
                let mut c = Corrector::new(self.ctx.src.len());
                if c.insert_after(last.begin, last.end, ",").is_ok() {
                    o.corrector = Some(c);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, source corrected by that offense alone).
    fn run(src: &str, style: Style) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let lines = LineIndex::new(src.as_bytes());
        let mut offs = check(
            src.as_bytes(),
            &lines,
            &result,
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            style,
        );
        offs.sort_by_key(|o| o.begin);
        offs.into_iter()
            .map(|o| {
                let out = match &o.corrector {
                    Some(c) => String::from_utf8(c.rewrite(src.as_bytes())).unwrap(),
                    None => {
                        let mut out = src.to_string();
                        for e in o.edits.iter().rev() {
                            out.replace_range(e.begin..e.end, &e.replacement_str());
                        }
                        out
                    }
                };
                (src[o.begin..o.end].to_string(), o.message, out)
            })
            .collect()
    }

    #[test]
    fn no_comma_single_line() {
        let offs = run("a = [1, 2,]\nb = %w[a b]\nc = []\n", Style::NoComma);
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].1, "Avoid comma after the last item of an array.");
        assert_eq!(offs[0].2, "a = [1, 2]\nb = %w[a b]\nc = []\n");
    }

    #[test]
    fn comma_style_puts_comma() {
        let src = "a = [\n  1,\n  2\n]\n";
        let offs = run(src, Style::Comma);
        assert_eq!(offs.len(), 1);
        assert_eq!(
            offs[0].1,
            "Put a comma after the last item of a multiline array."
        );
        assert_eq!(offs[0].2, "a = [\n  1,\n  2,\n]\n");
        assert!(run("a = [\n  1, 2,\n  3\n]\n", Style::Comma).is_empty());
        assert_eq!(
            run("a = [\n  1, 2,\n  3\n]\n", Style::ConsistentComma).len(),
            1
        );
    }

    #[test]
    fn avoid_message_extra_info() {
        let offs = run("a = [1, 2,\n     3, 4,]\n", Style::DiffComma);
        assert_eq!(
            offs[0].1,
            "Avoid comma after the last item of an array, unless that item immediately precedes a newline."
        );
    }

    #[test]
    fn heredoc_items() {
        let offs = run("a = [\n  1,\n  <<~X\n  x\n  X\n]\n", Style::Comma);
        assert_eq!(offs[0].2, "a = [\n  1,\n  <<~X,\n  x\n  X\n]\n");
        assert_eq!(run("a = [\n  <<~X,\n  x\nX\n]\n", Style::NoComma).len(), 1);
    }
}
