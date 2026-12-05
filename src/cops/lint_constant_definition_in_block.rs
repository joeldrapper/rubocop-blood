//! `Lint/ConstantDefinitionInBlock`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a `casgn` with a `nil` scope, a `class`
//! or a `module` that sits directly in an `any_block` body: the body itself
//! (`^any_block`) or a child of a `begin` body (`^begin ^^any_block`).
//! Parser-vs-Prism mapping:
//!
//! * `any_block` (`block`/`numblock`/`itblock`, whatever the target Ruby):
//!   a CallNode (with or without `&.`) with a literal BlockNode, a
//!   SuperNode/ForwardingSuperNode with one (method name `super`), or a
//!   LambdaNode (`(block (lambda) ...)`, method name `lambda`).
//! * The block's body: Prism's StatementsNode with one statement is that
//!   statement; with two or more it is a Parser `begin`, whose children are
//!   the statements. A single ParenthesesNode statement is a `begin` too
//!   (Parser keeps one `begin` per pair of parentheses), so only its own
//!   statements count. A BeginNode body (`do ... rescue/ensure ... end`) is
//!   a `rescue`/`ensure` in Parser, so nothing inside it counts.
//! * `casgn` with `nil` scope: ConstantWriteNode. `::A = 1`/`Foo::A = 1`
//!   (ConstantPathWriteNode) have a scope; `A ||= 1`, `A += 1`, `A &&= 1`
//!   put the `casgn` under `or_asgn`/`op_asgn`/`and_asgn`, and multiple
//!   assignment under `mlhs`, so none of those match.
//! * `class`/`module`: ClassNode/ModuleNode (not `class << self`).
//!
//! `AllowedMethods` (plus `IgnoredMethods`/`ExcludedMethods` unless one
//! holds a regexp) is compared with `include?(name.to_s)`, so only string
//! entries can match the enclosing block's method name.

use super::util::{literal_block, offense};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};

pub const COP_NAME: &str = "Lint/ConstantDefinitionInBlock";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ConstantDefinitionInBlock),
    notes: "0 diffs: spec corpus, 10 real-repo runs (src+default), AllowedMethods, \
            IgnoredMethods/ExcludedMethods (strings, symbol entry, regexp entry), \
            Ruby 3.4 it/numblock, adversarial edge files (parens, rescue/ensure bodies, \
            lambda/super/csend/index blocks, op/or/multi-assign, scoped casgn).",
};

const MSG: &str = "Do not define constants this way within a block.";

pub struct ConstantDefinitionInBlock;

pub struct Cfg {
    allowed_methods: Vec<Vec<u8>>,
}

impl super::NativeCop for ConstantDefinitionInBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let list = |key: &str| cop_config.get(key).map(Value::to_array).unwrap_or_default();
        let deprecated = [list("IgnoredMethods"), list("ExcludedMethods")].concat();
        let mut methods = list("AllowedMethods");
        if !deprecated.iter().any(|v| matches!(v, Value::Regexp(_))) {
            methods.extend(deprecated);
        }
        let allowed_methods = methods
            .iter()
            .filter_map(|v| match v {
                Value::Str(s) => Some(s.as_bytes().to_vec()),
                _ => None,
            })
            .collect();
        Ok(Box::new(Cfg { allowed_methods }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// Checks the nodes sitting directly in the body of a block on `name`.
    fn block_body(&mut self, name: &[u8], body: Option<Node<'_>>) {
        let Some(stmts) = body.and_then(|b| b.as_statements_node()) else {
            return;
        };
        let list: Vec<Node<'_>> = stmts.body().iter().collect();
        let children = match list.as_slice() {
            [only] => match only.as_parentheses_node() {
                Some(p) => match p.body() {
                    Some(b) => match b.as_statements_node() {
                        Some(s) => s.body().iter().collect(),
                        None => vec![b],
                    },
                    None => vec![],
                },
                None => list,
            },
            _ => list,
        };
        for node in children {
            let hit = node.as_constant_write_node().is_some()
                || node.as_class_node().is_some()
                || node.as_module_node().is_some();
            if hit && !self.cfg.allowed_methods.iter().any(|m| m == name) {
                let loc = node.location();
                self.offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.to_string(),
                    loc.start() as usize,
                    loc.end() as usize,
                    None,
                ));
            }
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        if let Some(b) = literal_block(node) {
            self.block_body(node.name().as_slice(), b.body());
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.block_body(b"super", b.body());
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            self.block_body(b"super", b.body());
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.block_body(b"lambda", node.body());
        ruby_prism::visit_lambda_node(self, node);
    }
}
