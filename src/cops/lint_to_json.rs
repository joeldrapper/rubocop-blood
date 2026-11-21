//! `Lint/ToJSON`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_def`/`on_defs`: a method named `to_json`
//! whose Parser `args` is empty. In Prism that is a `DefNode` (with or
//! without a receiver) named `to_json` without a `ParametersNode` (an empty
//! `()` has none either; `...`, `&`, `*` and `**` are parameters in both
//! ASTs). The offense is the whole `def` (an endless def ends with its body,
//! a heredoc body at its opener, as in Parser).
//!
//! The correction is `corrector.insert_after` of `*_args` after the Parser
//! `args`' opening parenthesis (Prism's `lparen_loc`) when there is one,
//! else of `(*_args)` after the method name (`loc.name`).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor {
            len: file.source.raw.len(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Visitor {
    len: usize,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Visitor {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if node.name().as_slice() == b"to_json" && node.parameters().is_none() {
            // `corrector.insert_after(range, text)` on the opening
            // parenthesis or the name: a wrap of that whole range.
            let (begin, end, text): (usize, usize, &[u8]) = match node.lparen_loc() {
                Some(lp) => (lp.start() as usize, lp.end() as usize, b"*_args"),
                None => {
                    let name = node.name_loc();
                    (name.start() as usize, name.end() as usize, b"(*_args)")
                }
            };
            let mut corrector = Corrector::new(self.len);
            let loc = node.location();
            let mut o = offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                loc.start() as usize,
                loc.end() as usize,
                Some(vec![]),
            );
            if corrector.insert_after(begin, end, text).is_ok() {
                o.corrector = Some(corrector);
            }
            self.offenses.push(o);
        }
        ruby_prism::visit_def_node(self, node);
    }
}
