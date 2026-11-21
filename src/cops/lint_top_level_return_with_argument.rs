//! `Lint/TopLevelReturnWithArgument`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `return` node that has
//! arguments and no `any_block` (`block`/`numblock`/`itblock`) or `any_def`
//! (`def`/`defs`) ancestor, and corrects it by replacing the whole node with
//! `return`. Parser-vs-Prism mapping:
//!
//! * `return` = Prism's ReturnNode. rubocop-ast's `arguments` for `return`
//!   (`WrappedArguments`) is the first child's children when that child is a
//!   `begin` (a parenthesized argument, Prism's ParenthesesNode), and all
//!   children otherwise. So `return()` / `return ()` (`(return (begin))`)
//!   have no arguments, and neither has `return (), 2` (an upstream bug,
//!   reproduced): `arguments?` = Prism's `arguments` is present and its
//!   first argument is not a ParenthesesNode with an empty body.
//! * A Parser `block` node holds the call it is attached to (receiver and
//!   arguments included) as well as its parameters and body. In Prism the
//!   BlockNode is a child of the CallNode (or SuperNode/ForwardingSuperNode),
//!   so the whole call is the block ancestor when its `block` is a literal
//!   BlockNode (a `&blk` BlockArgumentNode is a `block_pass`, not a block).
//!   Numbered-parameter and `it` blocks are BlockNodes too.
//! * A lambda literal `-> {}` is `(block (lambda) ...)` in Parser: Prism's
//!   LambdaNode, parameters included.
//! * `def`/`defs` = Prism's DefNode (receiver, parameters and body).
//!
//! Nothing inside those nodes can offend, so the walk does not descend into
//! them. The offense and its replacement cover the ReturnNode's location
//! (Parser's `expression`; a heredoc argument ends at its opening in both).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallNode, DefNode, ForwardingSuperNode, LambdaNode, ReturnNode, SuperNode, Visit,
};

pub const COP_NAME: &str = "Lint/TopLevelReturnWithArgument";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TopLevelReturnWithArgument),
    notes: "0 diffs: spec corpus, 10 real-repo runs (own/default config), edge cases (blocks, lambdas, super, `return ()`); autocorrect a/A on rails/mastodon/discourse and the rubocop spec corpus.",
};

const MSG: &str = "Top level return with argument detected.";

pub struct TopLevelReturnWithArgument;

impl super::NativeCop for TopLevelReturnWithArgument {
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
        let mut w = Walker { offenses: vec![] };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// `return_node.arguments?` (see the module docs).
fn has_arguments(node: &ReturnNode<'_>) -> bool {
    let Some(args) = node.arguments() else {
        return false;
    };
    match args.arguments().iter().next() {
        None => false,
        Some(first) => match first.as_parentheses_node() {
            None => true,
            Some(p) => p.body().is_some_and(|b| {
                b.as_statements_node()
                    .is_none_or(|st| st.body().iter().next().is_some())
            }),
        },
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_return_node(&mut self, node: &ReturnNode<'pr>) {
        if has_arguments(node) {
            let loc = node.location();
            let (begin, end) = (loc.start() as usize, loc.end() as usize);
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                Some(vec![Edit {
                    begin,
                    end,
                    replacement: b"return".to_vec(),
                    replacement_json: None,
                }]),
            ));
        }
        ruby_prism::visit_return_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if node.block().is_some() {
            return;
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, _node: &LambdaNode<'pr>) {}

    fn visit_def_node(&mut self, _node: &DefNode<'pr>) {}
}
