//! `Lint/ToJSON`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_def`/`on_defs`: a method named `to_json`
//! whose Parser `args` is empty. In Prism that is a `DefNode` (with or
//! without a receiver) named `to_json` without a `ParametersNode` (an empty
//! `()` has none either; `...`, `&`, `*` and `**` are parameters in both
//! ASTs). The offense is the whole `def` (an endless def ends with its body,
//! a heredoc body at its opener, as in Parser).
//!
//! The correction inserts `*_args` after the Parser `args`' opening
//! parenthesis (Prism's `lparen_loc`) when there is one, else `(*_args)`
//! after the method name.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Visit};

pub const COP_NAME: &str = "Lint/ToJSON";
const MSG: &str = "`#to_json` requires an optional argument to be parsable via JSON.generate(obj).";

pub const COP: super::Cop = super::Cop {
    native: Some(&ToJson),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, corpus (default config, AutoCorrect/Severity overrides), edge cases",
};

pub struct ToJson;

struct Cfg;

impl super::NativeCop for ToJson {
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
        let mut v = Visitor { offenses: vec![] };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Visitor {
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Visitor {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if node.name().as_slice() == b"to_json" && node.parameters().is_none() {
            let (at, text): (usize, &[u8]) = match node.lparen_loc() {
                Some(lp) => (lp.end() as usize, b"*_args"),
                None => (node.name_loc().end() as usize, b"(*_args)"),
            };
            let edit = Edit {
                begin: at,
                end: at,
                replacement: text.to_vec(),
                replacement_json: None,
            };
            let loc = node.location();
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                loc.start() as usize,
                loc.end() as usize,
                Some(vec![edit]),
            ));
        }
        ruby_prism::visit_def_node(self, node);
    }
}
