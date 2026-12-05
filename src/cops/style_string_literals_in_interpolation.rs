//! `Style/StringLiteralsInInterpolation`, matched on Prism's AST.
//!
//! Upstream (`StringHelp#on_str`) checks every Parser `str` with a
//! `loc.begin` that `inside_interpolation?`: below a `begin` that is itself
//! below a `dstr`/`dsym`/`regexp`. Below such a node a `begin` can only come
//! from an interpolation, so in Prism terms the string sits inside an
//! `EmbeddedStatementsNode` of an interpolated string, symbol or regexp
//! (heredocs and `%W`/`%I` elements included, backticks not). Unlike the
//! other `StringHelp` cops this one does not ignore regexps. Which Prism
//! strings are Parser `str`s is as in `Style/StringLiterals`: a `'`/`"`
//! literal whose content spans several physical lines is a `dstr` there.

use super::style_string_literals::{
    EnforcedStyle, ValueEncoding, line_chunks, node_correction, wrong_quotes,
};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    InterpolatedMatchLastLineNode, InterpolatedRegularExpressionNode, InterpolatedStringNode,
    InterpolatedSymbolNode, Node, NodeList, StringNode, Visit,
};

pub const COP_NAME: &str = "Style/StringLiteralsInInterpolation";

const MSG_SINGLE: &str = "Prefer single-quoted strings inside interpolations.";
const MSG_DOUBLE: &str = "Prefer double-quoted strings inside interpolations.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StringLiteralsInInterpolation),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest, -a/-A (corpus + spec mini corpus), \
            fixtures for both EnforcedStyles, Preview, bad style, TargetRubyVersion 2.6/3.4 \
            (_1/it blocks), CRLF, latin-1/shift_jis/invalid UTF-8, heredocs, dsym, regexp, %r, \
            %W/%I, xstr nesting, csend, ::Const, directives, escapes and %/?/__FILE__ literals",
};

pub struct StringLiteralsInInterpolation;

struct Configured {
    style: EnforcedStyle,
}

impl super::NativeCop for StringLiteralsInInterpolation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => EnforcedStyle::SingleQuotes,
            Some(v) => match v.as_str() {
                Some("single_quotes") => EnforcedStyle::SingleQuotes,
                Some("double_quotes") => EnforcedStyle::DoubleQuotes,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(
            &file.source.raw,
            &file.parse.node(),
            self.style,
            ValueEncoding::of(file.source),
        )
    }
}

pub fn check(
    src: &[u8],
    root: &Node<'_>,
    style: EnforcedStyle,
    enc: ValueEncoding<'_>,
) -> Vec<Offense> {
    let mut v = Checker {
        src,
        style,
        enc,
        interpolation: 0,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    style: EnforcedStyle,
    enc: ValueEncoding<'a>,
    /// Depth of interpolations of `dstr`/`dsym`/`regexp` nodes we are in.
    interpolation: u32,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn visit_parts(&mut self, parts: &NodeList<'_>) {
        for part in parts {
            let interp = part.as_embedded_statements_node().is_some();
            if interp {
                self.interpolation += 1;
            }
            self.visit(&part);
            if interp {
                self.interpolation -= 1;
            }
        }
    }

    fn on_string(&mut self, node: &StringNode<'_>) {
        if self.interpolation == 0 {
            return;
        }
        let Some(opening) = node.opening_loc() else {
            return;
        };
        let opening = opening.as_slice();
        // Heredocs have no `loc.begin`; `?a` and `%q()` never have wrong quotes.
        if opening != b"'" && opening != b"\"" {
            return;
        }
        let content = node.content_loc();
        if line_chunks(
            self.src,
            content.start() as usize,
            content.end() as usize,
            opening == b"\"",
        )
        .len()
            > 1
        {
            return; // a `dstr` in Parser
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if !wrong_quotes(&self.src[begin..end], self.style) {
            return;
        }
        let edits = node_correction(node, self.enc, self.style)
            .map(|replacement| {
                vec![Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                }]
            })
            .unwrap_or_default();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: match self.style {
                EnforcedStyle::SingleQuotes => MSG_SINGLE,
                EnforcedStyle::DoubleQuotes => MSG_DOUBLE,
            }
            .to_string(),
            begin,
            end,
            correctable: true,
            edits,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.on_string(node);
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.visit_parts(&node.parts());
    }

    fn visit_interpolated_symbol_node(&mut self, node: &InterpolatedSymbolNode<'pr>) {
        self.visit_parts(&node.parts());
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.visit_parts(&node.parts());
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.visit_parts(&node.parts());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: EnforcedStyle) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &result.node(), style, ValueEncoding::Utf8)
            .into_iter()
            .map(|o| src[o.begin..o.end].to_string())
            .collect()
    }

    #[test]
    fn single_quotes() {
        let sq = EnforcedStyle::SingleQuotes;
        assert_eq!(run("\"#{\"A\"}\"", sq), vec!["\"A\""]);
        assert_eq!(run(":\"#{\"A\"}\"", sq), vec!["\"A\""]);
        assert_eq!(run("/a#{\"A\"}/", sq), vec!["\"A\""]);
        assert_eq!(run("<<~X\n#{\"A\"}\nX\n", sq), vec!["\"A\""]);
        assert_eq!(run("%W[#{\"A\"}]", sq), vec!["\"A\""]);
        assert!(run("\"A\"", sq).is_empty());
        assert!(run("`#{\"A\"}`", sq).is_empty());
        assert!(run("\"#{'A'}\"", sq).is_empty());
        assert!(run("\"#{\"a\nb\"}\"", sq).is_empty());
        assert!(run("\"#{?a}\"", sq).is_empty());
        assert_eq!(run("\"#{`#{\"A\"}`}\"", sq), vec!["\"A\""]);
    }

    #[test]
    fn double_quotes() {
        let dq = EnforcedStyle::DoubleQuotes;
        assert_eq!(run("\"#{'A'}\"", dq), vec!["'A'"]);
        assert!(run("\"#{\"A\"}\"", dq).is_empty());
    }
}
