//! `Lint/NestedMethodDefinition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every `def`/`defs` that has a `def`/`defs`
//! ancestor, unless some `any_block`/`sclass` ancestor (anywhere up to the
//! root, not only below the outer `def`) is a scoping call: a `sclass`, an
//! `instance_eval`/`class_eval`/`module_eval`/`*_exec` block on a `send`, a
//! `Class`/`Module`/`Struct.new` or `Data.define` block, or a block whose
//! method name is in `AllowedMethods` or matches `AllowedPatterns`. A `defs`
//! whose receiver is a variable, a constant or a call is never flagged.
//! Parser-vs-Prism mapping:
//!
//! * `def`/`defs` = a Prism DefNode (with a `receiver` for `defs`). The
//!   offense covers the node, `def` through `end` (or the endless body).
//! * `defs` subject: Parser drops the parentheses of `def (expr).m`, Prism
//!   keeps them as a ParenthesesNode, unwrapped once here (`def ((e)).m` is
//!   a `begin` in Parser, a ParenthesesNode after unwrapping). `variable?` (`lvar`/`ivar`/`cvar`/`gvar`) = the
//!   Local/It/Instance/Class/GlobalVariableReadNode; `const` =
//!   ConstantRead/PathNode; `call` (`send`/`csend`) = a CallNode (a bare
//!   `foo` is a variable call). `self`, `nil` and the like are not allowed.
//! * `any_block` ancestor = a CallNode, SuperNode or ForwardingSuperNode
//!   with a literal BlockNode (Parser's `block` wraps the whole call, so the
//!   call's receiver and arguments have it as an ancestor too), or a
//!   LambdaNode (`(block (lambda) ...)`, method name `lambda`). `super`
//!   blocks have method name `super`.
//! * `eval_call?`/`exec_call?` and `class_constructor?` match a `send`, not a
//!   `csend` (`&.`); `allowed_method_name?` matches either.
//! * `sclass` = a SingletonClassNode.

use super::mixins::allowed_methods::AllowedMethods;
use super::nodes::Kind;
use super::util::{is_class_constructor_send, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, DefNode, Node};

pub const COP_NAME: &str = "Lint/NestedMethodDefinition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NestedMethodDefinition),
    notes: "Verified on the spec corpus and real repos (own and default config), \
            with AllowedMethods and AllowedPatterns exercised.",
};

const MSG: &str = "Method definitions must not be nested. Use `lambda` instead.";

const EVAL_EXEC: &[&[u8]] = &[
    b"instance_eval",
    b"class_eval",
    b"module_eval",
    b"instance_exec",
    b"class_exec",
    b"module_exec",
];

pub struct NestedMethodDefinition;

pub struct Cfg {
    allowed: AllowedMethods,
}

impl super::NativeCop for NestedMethodDefinition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            allowed: AllowedMethods::from_config(cop_config)?,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            allowed: &self.allowed,
            source: file.source,
            defs: 0,
            scoping: 0,
            offenses: vec![],
        };
        let index = file.nodes();
        for (id, node) in index.of(Kind::DefNode) {
            // What the old walk counted on its way down: every Prism
            // ancestor (its overrides ran however a node was reached).
            w.defs = 0;
            w.scoping = 0;
            for a in index.ancestors(id) {
                let a = index.node(a);
                if a.as_def_node().is_some() {
                    w.defs += 1;
                } else if w.scoping_ancestor(a) {
                    w.scoping += 1;
                }
            }
            w.on_def(&node.as_def_node().unwrap());
        }
        w.offenses
    }
}

struct Walker<'a> {
    allowed: &'a AllowedMethods,
    source: &'a crate::source::SourceFile,
    /// `def`/`defs` ancestors of the current `def`.
    defs: usize,
    /// Scoping `any_block`/`sclass` ancestors of the current `def`.
    scoping: usize,
    offenses: Vec<Offense>,
}

/// `allowed_subject_type?`: `variable?`, `const_type?` or `call_type?`.
fn allowed_subject_type(subject: &Node<'_>) -> bool {
    subject.as_local_variable_read_node().is_some()
        || subject.as_it_local_variable_read_node().is_some()
        || subject.as_instance_variable_read_node().is_some()
        || subject.as_class_variable_read_node().is_some()
        || subject.as_global_variable_read_node().is_some()
        || subject.as_constant_read_node().is_some()
        || subject.as_constant_path_node().is_some()
        || subject.as_call_node().is_some()
}

impl Walker<'_> {
    fn on_def(&mut self, node: &DefNode<'_>) {
        if node.receiver().is_some_and(|subject| {
            let subject = match subject.as_parentheses_node().and_then(|p| p.body()) {
                Some(body) => match body.as_statements_node() {
                    Some(s) if s.body().iter().count() == 1 => s.body().iter().next().unwrap(),
                    _ => body,
                },
                None => subject,
            };
            allowed_subject_type(&subject)
        }) {
            return;
        }
        if self.defs == 0 || self.scoping > 0 {
            return;
        }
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

    /// `scoping_method_call?` for the block of `call`.
    fn scoping_call(&self, call: &CallNode<'_>) -> bool {
        let name = call.name();
        let name = name.as_slice();
        (!call.is_safe_navigation() && EVAL_EXEC.contains(&name))
            || is_class_constructor_send(call)
            || match (std::str::from_utf8(name), call.message_loc()) {
                // A name in a non-UTF-8 source encoding: Parser's buffer is
                // transcoded to UTF-8, so match the decoded selector.
                (Err(_), Some(sel)) => self
                    .allowed
                    .allowed(&self.source.text(sel.start() as usize, sel.end() as usize)),
                _ => self.allowed_name(name),
            }
    }

    /// `allowed_method_name?`.
    fn allowed_name(&self, name: &[u8]) -> bool {
        std::str::from_utf8(name).is_ok_and(|n| self.allowed.allowed(n))
    }

    /// Whether `node` is a scoping `any_block`/`sclass` (what the old
    /// walk's `visit_*` overrides counted in `scoping` while visiting its
    /// children).
    fn scoping_ancestor(&self, node: &Node<'_>) -> bool {
        match node {
            Node::CallNode { .. } => {
                let call = node.as_call_node().unwrap();
                call.block().is_some_and(|b| b.as_block_node().is_some())
                    && self.scoping_call(&call)
            }
            Node::SuperNode { .. } => {
                let s = node.as_super_node().unwrap();
                s.block().is_some_and(|b| b.as_block_node().is_some())
                    && self.allowed_name(b"super")
            }
            Node::ForwardingSuperNode { .. } => {
                let s = node.as_forwarding_super_node().unwrap();
                s.block().is_some() && self.allowed_name(b"super")
            }
            Node::LambdaNode { .. } => self.allowed_name(b"lambda"),
            Node::SingletonClassNode { .. } => true,
            _ => false,
        }
    }
}
