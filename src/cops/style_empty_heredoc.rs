//! `Style/EmptyHeredoc`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), through the `Heredoc` mixin, calls
//! `on_heredoc` for every `str`/`dstr`/`xstr` with a heredoc map, skips
//! `xstr` (a backtick heredoc runs a command) and reports the heredoc's
//! opening (`<<~EOS`, its expression) when `loc.heredoc_body` is empty.
//!
//! Parser builds an empty heredoc as a childless `dstr` whose body is the
//! empty range at the start of the terminator line, with either parser
//! engine. Prism builds it as a `StringNode` whose opening starts with `<<`
//! and whose `content_loc` is that same empty range; a heredoc with any
//! body (even one blank line) is never empty in either. `XStringNode` and
//! `InterpolatedXStringNode` are the skipped backtick heredocs.
//!
//! The correction replaces the opening with `preferred_string_literal`
//! (`""` when `Style/StringLiterals` is enabled with `EnforcedStyle:
//! double_quotes`, `''` otherwise) and removes `range_by_whole_lines` of the
//! body and of the terminator, both of which are the terminator's line with
//! its newline: one removal here, as upstream's two identical removals
//! merge into one.

use super::nodes::Kind;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::StringNode;

pub const COP_NAME: &str = "Style/EmptyHeredoc";
pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyHeredoc),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus, 5 repos src/default, rubocop spec suite (21 offenses) and its mini corpus, Style/StringLiterals variants (single, double_quotes, disabled double_quotes) on edge cases (quoted/backtick/dotted/nested/interpolated heredocs, several per line, &., numblock/itblock, `;` on the opener line, no final newline, CRLF, ISO-8859-1, Shift_JIS); the cop has no options of its own",
};

const MSG: &str = "Use an empty string literal instead of heredoc.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyHeredoc;

impl super::NativeCop for EmptyHeredoc {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `config.for_enabled_cop('Style/StringLiterals')['EnforcedStyle']`.
        let sl = config.for_cop_owned("Style/StringLiterals");
        let double_quotes = sl.enabled().truthy()
            && sl.get("EnforcedStyle").and_then(|v| v.as_str()) == Some("double_quotes");
        Ok(Box::new(Configured { double_quotes }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// `enforce_double_quotes?`.
    double_quotes: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        if !raw.windows(2).any(|w| w == b"<<") {
            return vec![];
        }
        let mut v = Checker {
            raw,
            literal: if self.double_quotes { b"\"\"" } else { b"''" },
            offenses: vec![],
        };
        for (_, n) in file.nodes().of(Kind::StringNode) {
            v.on_str(&n.as_string_node().unwrap());
        }
        v.offenses
    }
}

struct Checker<'a> {
    raw: &'a [u8],
    literal: &'static [u8; 2],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_str(&mut self, node: &StringNode<'_>) {
        if let (Some(open), Some(close)) = (node.opening_loc(), node.closing_loc())
            && open.as_slice().starts_with(b"<<")
            && node.content_loc().start() == node.content_loc().end()
        {
            let (begin, end) = (open.start() as usize, open.end() as usize);
            let removal = super::util::whole_lines_removal(
                self.raw,
                close.start() as usize,
                close.start() as usize,
            );
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin,
                end,
                correctable: true,
                edits: vec![
                    Edit {
                        begin,
                        end,
                        replacement: self.literal.to_vec(),
                        replacement_json: None,
                    },
                    removal,
                ],
                ..Default::default()
            });
        }
    }
}
