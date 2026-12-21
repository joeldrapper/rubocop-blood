//! `Lint/EnsureReturn`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_ensure`: every `return` node in the
//! ensure branch (`each_node(:return)`, which includes the branch itself and
//! descends into everything) is an offense at the `return` node's range,
//! unless an ancestor between it and the `ensure` node is a `def`/`defs` or a
//! lambda block (`any_block_type? && send_node.method?(:lambda)`). There is
//! no autocorrect and no option. Parser-vs-Prism mapping:
//!
//! * Parser `ensure` = Prism EnsureNode (inside the BeginNode of a
//!   `begin`, a `def`, a `do ... end` block, a lambda or a class body); its
//!   branch = the EnsureNode's statements (none: nothing to check).
//! * `return` = ReturnNode; its location is Parser's expression range
//!   (keyword through the last argument).
//! * `def`/`defs` = DefNode: the whole node (parameters included) is skipped.
//! * Lambda block = a LambdaNode (`->`), or a CallNode named `lambda` (any
//!   receiver, `&.` too) with a literal BlockNode. In Parser the send is a
//!   child of the block, so its receiver and arguments are skipped as well.
//!   Plain blocks, `proc`, `super { }` and block-pass `lambda(&b)` are not
//!   lambdas, so a `return` there stays an offense.
//! * A nested `ensure` inside the branch reports its own returns again;
//!   same-range offenses are dropped, as `add_offense` does.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, DefNode, LambdaNode, Node, ReturnNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/EnsureReturn";

const MSG: &str = "Do not return from an `ensure` block.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EnsureReturn),
    notes: "0 diffs: spec corpus, 5 repos own+default config, edge cases (lambda/-> forms, &., def/defs, nested ensure, numblock/itblock, CRLF, heredoc, multibyte) at Ruby 2.7 and 3.4; no options, no autocorrect",
};

pub struct EnsureReturn;

pub struct Cfg;

impl super::NativeCop for EnsureReturn {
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
        let mut w = Walker::default();
        for (_, node) in file.nodes().of(super::nodes::Kind::EnsureNode) {
            w.on_node(node);
        }
        w.ranges
            .into_iter()
            .map(|(b, e)| offense(COP_NAME, Severity::Warning, MSG.to_string(), b, e, None))
            .collect()
    }
}

/// Finds every `ensure`.
#[derive(Default)]
struct Walker {
    ranges: Vec<(usize, usize)>,
    seen: HashSet<(usize, usize)>,
}

impl Walker {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_ensure_node() {
            let node = &node;
            if let Some(branch) = node.statements() {
                let mut returns = Returns { found: vec![] };
                returns.visit_statements_node(&branch);
                for r in returns.found {
                    if self.seen.insert(r) {
                        self.ranges.push(r);
                    }
                }
            }
        }
    }
}

/// Collects the `return` nodes of an ensure branch outside inner scopes.
struct Returns {
    found: Vec<(usize, usize)>,
}

impl<'pr> Visit<'pr> for Returns {
    fn visit_return_node(&mut self, node: &ReturnNode<'pr>) {
        let loc = node.location();
        self.found.push((loc.start() as usize, loc.end() as usize));
        ruby_prism::visit_return_node(self, node);
    }

    fn visit_def_node(&mut self, _node: &DefNode<'pr>) {}

    fn visit_lambda_node(&mut self, _node: &LambdaNode<'pr>) {}

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let lambda_block = node.name().as_slice() == b"lambda"
            && node.block().is_some_and(|b| b.as_block_node().is_some());
        if !lambda_block {
            ruby_prism::visit_call_node(self, node);
        }
    }
}
