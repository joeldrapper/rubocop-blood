//! `Style/BeginBlock`, matched on Prism's AST.
//!
//! Upstream (`on_preexe`) flags every Parser `preexe` node at its
//! `loc.keyword`, the `BEGIN` keyword. In Prism that is a
//! `PreExecutionNode` and its `keyword_loc`. No autocorrect.
//!
//! `BEGIN` is only valid at the top level, so files with a nested one are
//! syntax errors and never reach a cop; the visitor still walks the whole
//! tree rather than relying on that.

use crate::offense::{Offense, Severity};
use ruby_prism::{Node, PreExecutionNode, Visit};

pub const COP_NAME: &str = "Style/BeginBlock";

const MSG: &str = "Avoid the use of `BEGIN` blocks.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BeginBlock),
    notes: "Verified: 0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture",
};

pub struct BeginBlock;

struct Configured;

impl super::NativeCop for BeginBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node())
    }
}

pub fn check(root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    v.visit(root);
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_pre_execution_node(&mut self, node: &PreExecutionNode<'pr>) {
        let kw = node.keyword_loc();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: kw.start() as usize,
            end: kw.end() as usize,
            correctable: false,
            ..Default::default()
        });
        ruby_prism::visit_pre_execution_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&result.node())
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    #[test]
    fn begin_block() {
        assert_eq!(found("BEGIN { test }"), vec![("BEGIN".into(), MSG.into())]);
        assert_eq!(found("x = 1\nBEGIN { a }\nBEGIN { b }\n").len(), 2);
    }

    #[test]
    fn end_block_is_not_flagged() {
        assert!(found("END { test }").is_empty());
    }
}
