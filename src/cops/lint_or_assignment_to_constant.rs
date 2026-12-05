//! `Lint/OrAssignmentToConstant`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags the `||=` operator of every Parser
//! `or_asgn` whose lhs is a `casgn`, and corrects it to `=` unless the node
//! has a `def`/`defs` ancestor (inside a method the corrector block yields
//! nothing, so the offense is not correctable). Parser-vs-Prism mapping:
//!
//! * `(or_asgn (casgn nil :C) ...)` = Prism's ConstantOrWriteNode (`C ||= 1`);
//!   `(or_asgn (casgn scope :C) ...)` = ConstantPathOrWriteNode (`M::C ||= 1`,
//!   `::C ||= 1`, `self::C ||= 1`). Every other `||=` target (variables,
//!   attributes, index) has another Prism node and never offends.
//! * `node.loc.operator` = the node's `operator_loc`.
//! * `each_ancestor(:any_def)` = any enclosing Prism DefNode (both `def` and
//!   `def self.x`, endless or not), counted while walking; it covers the
//!   def's parameters and singleton receiver as well as its body, as
//!   Parser's ancestors do. Blocks (`define_method`) do not count.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ConstantOrWriteNode, ConstantPathOrWriteNode, DefNode, Location, Visit};

pub const COP_NAME: &str = "Lint/OrAssignmentToConstant";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OrAssignmentToConstant),
    notes: "Verified: spec corpus, 5 repos (own and default config), autocorrect -a/-A on rails/mastodon/discourse and specs. No options.",
};

const MSG: &str = "Avoid using or-assignment with constants.";

pub struct OrAssignmentToConstant;

impl super::NativeCop for OrAssignmentToConstant {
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

pub struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            offenses: vec![],
            def_depth: 0,
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
    /// Enclosing DefNodes (Parser's `def`/`defs` ancestors).
    def_depth: usize,
}

impl Walker {
    fn on_or_asgn(&mut self, operator: Location<'_>) {
        let (begin, end) = (operator.start() as usize, operator.end() as usize);
        let edits = (self.def_depth == 0).then(|| {
            vec![Edit {
                begin,
                end,
                replacement: b"=".to_vec(),
                replacement_json: None,
            }]
        });
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            edits,
        ));
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.def_depth += 1;
        ruby_prism::visit_def_node(self, node);
        self.def_depth -= 1;
    }

    fn visit_constant_or_write_node(&mut self, node: &ConstantOrWriteNode<'pr>) {
        self.on_or_asgn(node.operator_loc());
        ruby_prism::visit_constant_or_write_node(self, node);
    }

    fn visit_constant_path_or_write_node(&mut self, node: &ConstantPathOrWriteNode<'pr>) {
        self.on_or_asgn(node.operator_loc());
        ruby_prism::visit_constant_path_or_write_node(self, node);
    }
}
