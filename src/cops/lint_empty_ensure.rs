//! `Lint/EmptyEnsure`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every `ensure` node whose `branch` (the
//! second Parser child, the ensure body) is `nil`, at `loc.keyword`, and
//! corrects by removing exactly the keyword (no whitespace, no comments).
//! Parser-vs-Prism mapping:
//!
//! * Parser `ensure` = Prism's EnsureNode, wherever it hangs: a
//!   BeginNode's `ensure_clause` for `begin`, `def`/`defs` bodies, block
//!   bodies (`do`/`{}`, numbered and `it` blocks, lambdas), `class`,
//!   `sclass` and `module` bodies.
//! * Parser `branch` nil = no `statements`: an ensure holding only
//!   comments, `;` or newlines. Anything else (`nil`, `()`) is a node.
//! * `loc.keyword` = `ensure_keyword_loc`.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{EnsureNode, Visit};

pub const COP_NAME: &str = "Lint/EmptyEnsure";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyEnsure),
    notes: "0 diffs: spec corpus, 10 real-repo runs (own+default config), edge files \
            (def/defs/begin/rescue+ensure, do/numblock/itblock/lambda/&. blocks, class/module/sclass, \
            one-line, nested, comment-only, `;`, nil/() bodies, heredoc, CRLF, multibyte, TRV 2.7/3.4); \
            autocorrect -a/-A on rails/mastodon/discourse and -A on rubocop specs. No options.",
};

const MSG: &str = "Empty `ensure` block detected.";

pub struct EmptyEnsure;

pub struct Cfg;

impl super::NativeCop for EmptyEnsure {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_ensure_node(&mut self, node: &EnsureNode<'pr>) {
        if node.statements().is_none() {
            let kw = node.ensure_keyword_loc();
            let (begin, end) = (kw.start() as usize, kw.end() as usize);
            let edit = Edit {
                begin,
                end,
                replacement: vec![],
                replacement_json: None,
            };
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                Some(vec![edit]),
            ));
        }
        ruby_prism::visit_ensure_node(self, node);
    }
}
