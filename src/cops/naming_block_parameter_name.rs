//! `Naming/BlockParameterName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `UncommunicativeName#check` (see
//! [`super::naming_method_parameter_name::uncommunicative_name`]) with name
//! type `block parameter` on every `block` node that has arguments, over the
//! children of its `args` node. It has no `on_numblock`/`on_itblock`, so
//! numbered-parameter and `it` blocks are never checked. Parser-vs-Prism
//! mapping (checked against Parser for targets 2.7 and 3.4):
//!
//! * `block` = a Prism BlockNode (on a call, `super`, `zsuper`, `yield`-less
//!   forms alike) or a LambdaNode (`->(a) {}` and `-> a {}` are Parser
//!   `(block (lambda) (args ...) ...)`), whose `parameters` is a
//!   BlockParametersNode. A NumberedParametersNode (`_1`) or
//!   ItParametersNode (`it`) is a `numblock`/`itblock`: skipped.
//! * `node.arguments?` = the `args` node has children; checking an empty
//!   list is the same, so `{ || }`, `->() {}` and `-> {}` give nothing.
//! * `args` children: BlockParametersNode#parameters, mapped as for a
//!   method's (`params_of`), then each BlockParametersNode#locals entry
//!   (BlockLocalVariableNode, Parser's `shadowarg`, as `|a; b|`, `|;b|`,
//!   `->(a; b) {}`) as a plain argument named by its identifier and starting
//!   at it.
//! * `|a|` is a plain `arg` (not `procarg0`) under RuboCop's builder, and
//!   `|a,|` is `(args (arg :a))`: Prism's trailing ImplicitRestNode has no
//!   Parser node (`params_of` drops it).
//! * `|(a, b)|` / `|(a)|` are `mlhs`, named by the s-expression of their
//!   first element (`(arg :a)`), which `params_of` rebuilds; such a name
//!   holds no uppercase letter or trailing digit, but can be forbidden,
//!   allowed or too short like any other string.

use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use ruby_prism::{BlockNode, LambdaNode, Node, Visit};

use super::naming_method_parameter_name::uncommunicative_name::{self, Param, ParamKind};

pub const COP_NAME: &str = "Naming/BlockParameterName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BlockParameterName),
    notes: "0 diffs: spec corpus, 5 repos src+default, default repos and Ruby 2.7/3.4 edge files with MinNameLength 2/3/4, AllowNamesEndingInNumbers false, AllowedNames (list or string), ForbiddenNames (incl. overlapping AllowedNames); shadow args, lambdas, mlhs, numbered/it blocks.",
};

pub struct BlockParameterName;

pub struct Cfg {
    settings: uncommunicative_name::Settings,
}

impl super::NativeCop for BlockParameterName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            settings: uncommunicative_name::Settings::from_config(cop_config)?,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    /// `on_block` for a block's or lambda's `parameters`.
    fn check(&mut self, parameters: Option<Node<'_>>) {
        let Some(bp) = parameters.and_then(|p| p.as_block_parameters_node()) else {
            return;
        };
        let src = self.file.source;
        let mut params: Vec<Param> = bp
            .parameters()
            .map(|p| uncommunicative_name::params_of(src, &p))
            .unwrap_or_default();
        params.extend(bp.locals().iter().map(|l| {
            let loc = l.location();
            Param {
                begin: loc.start() as usize,
                kind: ParamKind::Plain,
                name: Some(
                    src.text(loc.start() as usize, loc.end() as usize)
                        .into_owned(),
                ),
            }
        }));
        uncommunicative_name::check(
            src,
            COP_NAME,
            "block parameter",
            &self.cfg.settings,
            &params,
            &mut self.offenses,
        );
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        self.check(node.parameters());
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.check(node.parameters());
        ruby_prism::visit_lambda_node(self, node);
    }
}
