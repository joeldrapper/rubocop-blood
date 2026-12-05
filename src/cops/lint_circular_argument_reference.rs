//! `Lint/CircularArgumentReference`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `optarg`/`kwoptarg` (method,
//! lambda and block parameters alike): a default value that is
//! `(lvar <arg name>)` is flagged; otherwise a bare chain of `lvasgn`s is
//! followed to its innermost value, which is flagged when it is an `lvar`
//! naming the argument or any variable assigned in the chain. The message
//! always names the argument. Parser-vs-Prism mapping:
//!
//! * `optarg`/`kwoptarg` = OptionalParameterNode/OptionalKeywordParameterNode
//!   wherever they appear (def, lambda and block parameters).
//! * `lvar` = LocalVariableReadNode (any depth); `lvasgn` =
//!   LocalVariableWriteNode. A parenthesised default (`x = (y = x)`) is a
//!   Parser `begin` / Prism ParenthesesNode and is not followed; neither is
//!   an operator assignment or a call on the variable (`x = x.foo`).
//! * Ruby 2.7 to 3.3 reject `def m(x = x)` ("circular argument reference"):
//!   the worker's parser rejects the file for those targets, so only
//!   `Lint/Syntax` reports it (the runner sends such files to the bridge).
//!   Targets before 2.7 and from 3.4 parse it and reach this cop.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, OptionalKeywordParameterNode, OptionalParameterNode, Visit};

pub const COP_NAME: &str = "Lint/CircularArgumentReference";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CircularArgumentReference),
    notes: "No options, no autocorrect. 0 diffs: spec corpus (7), 10 real-repo runs (src+default, 0 offenses), adversarial edge cases at TargetRubyVersion 3.4/3.3/2.6 (163: lvasgn chains, parens, kwoptarg, lambda/block/define_method params, nested defs and lambdas, op-asgn, rescue modifier, heredoc, defined?, mlhs).",
};

pub struct CircularArgumentReference;

pub struct Cfg;

impl super::NativeCop for CircularArgumentReference {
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

impl Walker {
    /// `check_for_circular_argument_references` and `check_assignment_chain`.
    fn check(&mut self, arg_name: &[u8], value: Node<'_>) {
        let mut seen: Vec<&[u8]> = vec![];
        let mut current = value;
        while let Some(w) = current.as_local_variable_write_node() {
            seen.push(w.name().as_slice());
            current = w.value();
        }
        let Some(read) = current.as_local_variable_read_node() else {
            return;
        };
        let name = read.name().as_slice();
        if name != arg_name && !seen.contains(&name) {
            return;
        }
        let loc = read.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!(
                "Circular argument reference - `{}`.",
                String::from_utf8_lossy(arg_name)
            ),
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_optional_parameter_node(&mut self, node: &OptionalParameterNode<'pr>) {
        self.check(node.name().as_slice(), node.value());
        ruby_prism::visit_optional_parameter_node(self, node);
    }

    fn visit_optional_keyword_parameter_node(&mut self, node: &OptionalKeywordParameterNode<'pr>) {
        self.check(node.name().as_slice(), node.value());
        ruby_prism::visit_optional_keyword_parameter_node(self, node);
    }
}
