//! `Style/VariableInterpolation`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), through the `Interpolation` mixin, looks at
//! the children of every `dstr`, `xstr`, `dsym` and `regexp` and reports
//! each one that is `variable?` (`lvar`/`ivar`/`cvar`/`gvar`) or
//! `reference?` (`nth_ref`/`back_ref`). Such a direct child is what Parser
//! builds for `#@ivar`, `#@@cvar`, `#$gvar`, `#$1` and `#$+`; `#{...}`
//! interpolations are `begin` children and never match.
//!
//! In Prism every one of those is an `EmbeddedVariableNode`, whatever holds
//! it (string, xstring, symbol, regexp, match-last-line regexp, `%W`/`%I`
//! element, heredoc, juxtaposed part): Parser nests each of these as its
//! own `dstr`/`xstr`/`dsym`/`regexp`, so every embedded variable is a
//! direct child of exactly one node upstream inspects. The offense is the
//! variable (`variable()`, without the `#`), the message quotes its source,
//! and the correction replaces it with `{<source>}`.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{EmbeddedVariableNode, Visit};

pub const COP_NAME: &str = "Style/VariableInterpolation";
pub const COP: super::Cop = super::Cop {
    native: Some(&VariableInterpolation),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff (30 offenses), difftest corpus+specs, autocorrect -a/-A (corpus+mini); no options; edge file (heredocs, CRLF, multibyte, %W/%I, dsym, xstr, &., numblock/itblock) at 2.7/3.4/parser_prism",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct VariableInterpolation;

impl super::NativeCop for VariableInterpolation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity`, `AutoCorrect` and `Safe*` are applied
        // by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        if !raw
            .windows(2)
            .any(|w| w[0] == b'#' && (w[1] == b'@' || w[1] == b'$'))
        {
            return vec![];
        }
        let mut v = Checker {
            file,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_embedded_variable_node(&mut self, node: &EmbeddedVariableNode<'pr>) {
        let loc = node.variable().location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        // `range.source` / `var_node.source`: UTF-8 buffer text.
        let source = self.file.source.text(begin, end);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Replace interpolated variable `{source}` with expression `#{{{source}}}`."
            ),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: format!("{{{source}}}").into_bytes(),
                replacement_json: None,
            }],
            ..Default::default()
        });
        ruby_prism::visit_embedded_variable_node(self, node);
    }
}
