//! `Lint/ShadowingOuterLocalVariable`, on the shared VariableForce port
//! (`mixins::variable_force`).
//!
//! Upstream (rubocop 1.92.3) joins `VariableForce` and, in
//! `before_declaring_variable` (the variable is built but not yet in its
//! scope's table), looks the name up with `VariableTable#find_variable`
//! (through enclosing block scopes only). A hit is an offense at the new
//! variable's declaration node, unless:
//!
//! * the name starts with `_` (`should_be_unused?`);
//! * the declaring scope is a `(block (send (const nil? :Ractor) :new ...) ...)`;
//! * an ancestor of the scope node is `==` to the outer declaration node
//!   (`foo = bar { |foo| }`);
//! * both sit in different `in` branches of one `case ... in`;
//! * the scope node's parent (its `case` when the parent is a `when`) is, or
//!   has an ancestor that is, a conditional (`if while until case
//!   case_match`), and the outer declaration's nearest conditional ancestor
//!   is `==` to that parent node, or is an `if` whose `else_branch` is.
//!
//! Parser-vs-Prism mapping: all of it lives in the force's [`Tree`], a
//! Parser-shaped mirror of Prism's AST (see `mixins/variable_force.rs`).
//! What this file relies on:
//!
//! * Only arguments ever offend (other declarations happen only when the
//!   name is not found): `arg`, `optarg`, `restarg`, `kwarg`, `kwoptarg`,
//!   `kwrestarg`, `blockarg`, `shadowarg` (block locals) of a `block`
//!   (a Prism call or `super` with a literal BlockNode, or a LambdaNode as
//!   `(block (send nil :lambda) ...)`); the offense covers the Parser
//!   argument's expression (`a = 1`, `*a`, `a:`, `&a` ...).
//!   `numblock`/`itblock` have no `args`.
//! * The Ractor matcher is a `block` whose call is a CallNode `new`
//!   without `&.` on a bare `ConstantReadNode` `Ractor`.
//! * AST `==` (in `each_ancestor.any?`, the `when`/conditional compares and
//!   the `in_pattern` compares) is Parser's structural equality,
//!   [`Tree::parser_eq`].
//! * `unless` is Parser's `(if cond else_body body)`, so `else_branch` is
//!   `children[1]` for an `unless` (Prism's UnlessNode) and `children[2]`
//!   otherwise.
//! * The name reaches the message transcoded to UTF-8 (`decode_bytes`), as
//!   Parser's symbols are for a Shift_JIS or other non-UTF-8 source.

use super::mixins::variable_force::{Child, Hooks, NodeId, Tree, Type, VarId, VariableForce};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};

pub const COP_NAME: &str = "Lint/ShadowingOuterLocalVariable";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ShadowingOuterLocalVariable),
    notes: "0 diffs: spec corpus, 5 repos (own/default config), all 1921 \
            rubocop spec-snippet dirs (Ruby 2.7 and 3.4), edge files (2.7/3.4: \
            all arg kinds, block locals, lambdas, super, _1/it, Ractor.new, \
            if/unless/elsif/case-when/case-in/loops, CRLF, Shift_JIS); no \
            options, no autocorrect; on the shared VariableForce \
            (mixins/variable_force.rs)",
};

pub struct ShadowingOuterLocalVariable;

pub struct Cfg;

impl super::NativeCop for ShadowingOuterLocalVariable {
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
        let tree = file.variable_force_tree();
        let mut checker = Checker {
            file,
            tree: &tree,
            offenses: Vec::new(),
        };
        VariableForce::run_joined(&tree, &mut checker, COP_NAME, file);
        checker.offenses
    }
}

struct Checker<'t, 'f, 'pr> {
    file: &'t super::FileContext<'f>,
    tree: &'t Tree<'pr>,
    offenses: Vec<Offense>,
}

impl<'pr> Hooks<'pr> for Checker<'_, '_, 'pr> {
    fn before_declaring_variable(&mut self, vf: &VariableForce<'_, 'pr>, var: VarId) {
        if vf.should_be_unused(var) {
            return;
        }
        let variable = &vf.variables[var];
        let scope_node = vf.scopes[variable.scope].node;
        if self.ractor_block(scope_node) {
            return;
        }
        let Some(outer) = vf.find_variable(variable.name) else {
            return;
        };
        let outer_decl = vf.variables[outer].declaration_node;
        if self.variable_used_in_declaration_of_outer(scope_node, outer_decl) {
            return;
        }
        if self.same_conditions_node_different_branch(scope_node, outer_decl) {
            return;
        }
        let message = format!(
            "Shadowing outer local variable - `{}`.",
            self.file.source.decode_bytes(variable.name)
        );
        let (begin, end) = self.tree.range(variable.declaration_node);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message,
            begin,
            end,
            ..Default::default()
        });
    }
}

impl Checker<'_, '_, '_> {
    /// `ractor_block?`: `(block (send (const nil? :Ractor) :new ...) ...)`.
    fn ractor_block(&self, node: NodeId) -> bool {
        let t = self.tree;
        if t.ty(node) != Type::Block {
            return false;
        }
        let Some(send) = t.child_node(node, 0) else {
            return false;
        };
        if t.ty(send) != Type::Send {
            return false;
        }
        let Some(call) = t.nodes[send].prism.as_ref().and_then(|n| n.as_call_node()) else {
            return false;
        };
        call.name().as_slice() == b"new"
            && call
                .receiver()
                .and_then(|r| r.as_constant_read_node())
                .is_some_and(|c| c.name().as_slice() == b"Ractor")
    }

    /// `variable.scope.node.each_ancestor.any?(outer.declaration_node)`.
    fn variable_used_in_declaration_of_outer(&self, scope_node: NodeId, outer: NodeId) -> bool {
        let t = self.tree;
        t.ancestors(scope_node).any(|a| t.parser_eq(a, outer))
    }

    fn same_conditions_node_different_branch(&self, scope_node: NodeId, outer: NodeId) -> bool {
        let t = self.tree;
        if self.different_case_in_branch(scope_node, outer) {
            return true;
        }
        let Some(variable_node) = self.variable_node(scope_node) else {
            // Upstream would raise on `nil`; a block scope with an outer
            // variable always has a parent.
            return false;
        };
        if !self.node_or_its_ascendant_conditional(variable_node) {
            return false;
        }
        let Some(outer_node) = self.find_conditional_node_from_ascendant(outer) else {
            return false;
        };
        if t.parser_eq(variable_node, outer_node) {
            return true;
        }
        t.ty(outer_node) == Type::If
            && match self.else_branch(outer_node) {
                Some(Child::Node(e)) => t.parser_eq(variable_node, e),
                _ => false,
            }
    }

    /// `IfNode#else_branch`.
    fn else_branch(&self, node: NodeId) -> Option<Child<'_>> {
        let unless = self.tree.nodes[node]
            .prism
            .as_ref()
            .is_some_and(|n| n.as_unless_node().is_some());
        self.tree.child(node, if unless { 1 } else { 2 })
    }

    /// `different_case_in_branch?`.
    fn different_case_in_branch(&self, scope_node: NodeId, outer: NodeId) -> bool {
        let t = self.tree;
        let nearest = |n: NodeId| t.ancestors(n).find(|&a| t.ty(a) == Type::InPattern);
        let (Some(inner), Some(outer)) = (nearest(scope_node), nearest(outer)) else {
            return false;
        };
        if t.parser_eq(inner, outer) {
            return false;
        }
        match (t.parent(inner), t.parent(outer)) {
            (Some(a), Some(b)) => t.parser_eq(a, b),
            _ => false,
        }
    }

    /// `variable_node`: the scope node's parent, or its `case` for a `when`.
    fn variable_node(&self, scope_node: NodeId) -> Option<NodeId> {
        let t = self.tree;
        let parent = t.parent(scope_node)?;
        if t.ty(parent) == Type::When {
            t.parent(parent)
        } else {
            Some(parent)
        }
    }

    fn find_conditional_node_from_ascendant(&self, node: NodeId) -> Option<NodeId> {
        self.tree
            .ancestors(node)
            .find(|&a| conditional(self.tree.ty(a)))
    }

    fn node_or_its_ascendant_conditional(&self, node: NodeId) -> bool {
        conditional(self.tree.ty(node)) || self.find_conditional_node_from_ascendant(node).is_some()
    }
}

/// `conditional?` (`CONDITIONALS`).
fn conditional(ty: Type) -> bool {
    matches!(
        ty,
        Type::If | Type::While | Type::Until | Type::Case | Type::CaseMatch
    )
}
