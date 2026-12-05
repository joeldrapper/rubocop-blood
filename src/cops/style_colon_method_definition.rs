//! `Style/ColonMethodDefinition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_defs` only: a singleton method
//! definition whose `loc.operator` source is `::` is reported at that
//! operator with ``Do not use `::` for defining class methods.``, and the
//! correction replaces the operator with `.`. No options.
//!
//! Parser `defs` = a Prism DefNode with a receiver; Parser's
//! `loc.operator` = its `operator_loc` (`.` or `::`, any receiver
//! including `self`, a constant or a parenthesized expression). A plain
//! `def` has no operator.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Visit};

pub const COP_NAME: &str = "Style/ColonMethodDefinition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ColonMethodDefinition),
    notes: "Verified: 0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture",
};

const MSG: &str = "Do not use `::` for defining class methods.";

pub struct ColonMethodDefinition;

struct Cfg;

impl super::NativeCop for ColonMethodDefinition {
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
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if node.receiver().is_some()
            && let Some(op) = node.operator_loc()
            && op.as_slice() == b"::"
        {
            let (begin, end) = (op.start() as usize, op.end() as usize);
            let edit = Edit {
                begin,
                end,
                replacement: b".".to_vec(),
                replacement_json: None,
            };
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                begin,
                end,
                Some(vec![edit]),
            ));
        }
        ruby_prism::visit_def_node(self, node);
    }
}
