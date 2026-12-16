//! `Lint/ShadowedArgument`, on the shared VariableForce port
//! (`mixins::variable_force`).
//!
//! Upstream (rubocop 1.92.3) joins `VariableForce` and, after leaving each
//! scope, looks at every method or block argument (not a `;` block local)
//! that is referenced at all. It walks the argument's assignments in order
//! (`reduce(true)` over "is the location known"): an operator assignment
//! (`op_asgn`/`or_asgn`/`and_asgn` meta node) or a parentless one makes the
//! location unknown; one whose meta node (or itself) contains no
//! `(lvar :name)` is the shadowing one, unless it sits under a conditional
//! (`if`/`while`/`until`/`case`/`case_match`), a `block` or a `rescue`
//! below the scope node, which also makes the location unknown. The
//! shadowing assignment is flagged (or the argument's declaration when the
//! location is unknown) unless some reference of the argument, other than
//! an explicit one that also reached one of its assignments, begins at or
//! before the assignment (`masgn` references measured from the `masgn`), or
//! is implicit (`zsuper`, `binding`) with `IgnoreImplicitReferences`.
//!
//! Parser-vs-Prism mapping: all of it lives in the force's [`Tree`], a
//! Parser-shaped mirror of Prism's AST (see `mixins/variable_force.rs`).
//! What this file relies on:
//!
//! * the offense range is the Parser node's expression: the `lvasgn`
//!   (`LocalVariableWriteNode`, or a bare `LocalVariableTargetNode` name in
//!   a multiple assignment / `rescue => a` / `for`), the whole
//!   `match_with_lvasgn` (`MatchWriteNode`), a pattern's `match_var`, or the
//!   argument declaration (`arg` = the name, `optarg` `a = 1`, `kwarg`
//!   `a:`, `restarg` `*a`, `blockarg` `&a`, ...);
//! * `block_type?` (both for `block_argument?` and the conditional walk) is
//!   a literal block or `-> {}` with explicit parameters, not a numbered or
//!   `it` block (`numblock`/`itblock`);
//! * `conditional?`: `if` covers `if`/`unless`/ternary/modifiers, `while`/
//!   `until` are not their `begin...end while` (`while_post`) forms;
//!   `rescue` includes `a rescue b`;
//! * `node == stop_search_node` is Parser's structural `==`, which for an
//!   ancestor of a node inside the scope only holds for the scope node
//!   itself, so it is identity here;
//! * argument names reach the message transcoded to UTF-8 (`decode_bytes`),
//!   as Parser's symbols are for a Shift_JIS or other non-UTF-8 source.
//!
//! Upstream's cops share one VariableForce, so a `HookError` raised by
//! another joined cop (`Lint/UselessAssignment` on a `for` with a nested
//! `mlhs`) also stops this cop for the rest of the file:
//! `VariableForce::run_joined` stops the walk at the same hook.

use super::mixins::variable_force::{
    Hooks, NodeId, Reference, ScopeId, Tree, Type, VarId, VariableForce,
};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/ShadowedArgument";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ShadowedArgument),
    notes: "0 diffs: spec corpus, 5 repos (own/default config), \
            IgnoreImplicitReferences: true on the default repos, all 30k \
            rubocop spec snippets at Ruby 2.7 and 3.4 (both option values \
            at 3.4), edge files (2.7/3.4, CRLF, Shift_JIS); on the shared \
            VariableForce (mixins/variable_force.rs), stopping with it on \
            Lint/UselessAssignment's HookError",
};

const MSG: &str = "Argument `%s` was shadowed by a local variable before it was used.";

pub struct ShadowedArgument;

pub struct Cfg {
    ignore_implicit_references: bool,
}

impl super::NativeCop for ShadowedArgument {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            ignore_implicit_references: cop_config
                .get("IgnoreImplicitReferences")
                .is_some_and(|v| v.truthy()),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let tree = file.variable_force_tree();
        let mut checker = Checker {
            file,
            cfg: self,
            tree: &tree,
            offenses: Vec::new(),
            locations: HashSet::new(),
        };
        VariableForce::run_joined(&tree, &mut checker, COP_NAME, file);
        checker.offenses
    }
}

struct Checker<'t, 'f, 'pr> {
    file: &'t super::FileContext<'f>,
    cfg: &'t Cfg,
    tree: &'t Tree<'pr>,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    locations: HashSet<(usize, usize)>,
}

impl<'pr> Hooks<'pr> for Checker<'_, '_, 'pr> {
    fn after_leaving_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {
        for &v in &vf.scopes[scope].variables {
            self.check_argument(vf, v);
        }
    }
}

impl<'pr> Checker<'_, '_, 'pr> {
    fn check_argument(&mut self, vf: &VariableForce<'_, 'pr>, v: VarId) {
        if !(vf.method_argument(v) || vf.block_argument(v)) {
            return;
        }
        // Block local variables (after `;` inside `|...|`) aren't arguments.
        if vf.explicit_block_local_variable(v) {
            return;
        }
        let Some(node) = self.shadowing_assignment(vf, v) else {
            return;
        };
        let t = self.tree;
        let range = t.range(node);
        if !self.locations.insert(range) {
            return;
        }
        let name = self.file.source.decode_bytes(vf.variables[v].name);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message: MSG.replace("%s", &name),
            begin: range.0,
            end: range.1,
            ..Default::default()
        });
    }

    /// `shadowing_assignment`: the node to flag, if any.
    fn shadowing_assignment(&self, vf: &VariableForce<'_, 'pr>, v: VarId) -> Option<NodeId> {
        let var = &vf.variables[v];
        if var.references.is_empty() {
            return None;
        }
        let (node, location_known) = self.assignment_without_argument_usage(vf, v)?;
        let assignment_pos = self.tree.range(node).0;
        let shadowed_after_use = self.argument_references(vf, v).any(|r| {
            if !vf.reference_explicit(r) && self.cfg.ignore_implicit_references {
                return true;
            }
            self.reference_pos(r.node) <= assignment_pos
        });
        if shadowed_after_use {
            return None;
        }
        Some(if location_known {
            node
        } else {
            var.declaration_node
        })
    }

    /// `assignment_without_argument_usage`: the first assignment whose
    /// (meta) node does not read the argument, with whether its location
    /// is known.
    fn assignment_without_argument_usage(
        &self,
        vf: &VariableForce<'_, 'pr>,
        v: VarId,
    ) -> Option<(NodeId, bool)> {
        let t = self.tree;
        let var = &vf.variables[v];
        let scope_node = vf.scopes[var.scope].node;
        let mut location_known = true;
        for &a in &var.assignments {
            let anode = vf.assignments[a].node;
            let assignment_node = vf.meta_assignment_node(a).unwrap_or(anode);
            // Shorthand assignments always use their arguments.
            if matches!(
                t.ty(assignment_node),
                Type::OpAsgn | Type::OrAsgn | Type::AndAsgn
            ) {
                location_known = false;
                continue;
            }
            let Some(parent) = t.parent(assignment_node) else {
                location_known = false;
                continue;
            };
            let conditional = self.conditional_assignment(parent, scope_node);
            if !self.uses_var(assignment_node, var.name) {
                if conditional {
                    location_known = false;
                    continue;
                }
                return Some((anode, location_known));
            }
        }
        None
    }

    /// `uses_var?`: `(lvar name)` at the node or below.
    fn uses_var(&self, node: NodeId, name: &[u8]) -> bool {
        let t = self.tree;
        std::iter::once(node)
            .chain(t.descendants(node))
            .any(|n| t.ty(n) == Type::Lvar && t.nodes[n].name == name)
    }

    /// `conditional_assignment?`: a conditional, `block` or `rescue` between
    /// the node (included) and the scope node (excluded).
    fn conditional_assignment(&self, node: NodeId, stop: NodeId) -> bool {
        let t = self.tree;
        let mut cur = Some(node);
        while let Some(n) = cur {
            if n == stop {
                return false;
            }
            if matches!(
                t.ty(n),
                Type::If
                    | Type::While
                    | Type::Until
                    | Type::Case
                    | Type::CaseMatch
                    | Type::Block
                    | Type::Rescue
            ) {
                return true;
            }
            cur = t.parent(n);
        }
        false
    }

    /// `reference_pos`.
    fn reference_pos(&self, node: NodeId) -> usize {
        let t = self.tree;
        let node = match t.parent(node) {
            Some(p) if t.ty(p) == Type::Masgn => p,
            _ => node,
        };
        t.range(node).0
    }

    /// `argument_references`: the argument's references, less the explicit
    /// ones whose range is that of a reference of one of its assignments.
    fn argument_references<'v>(
        &self,
        vf: &'v VariableForce<'_, 'pr>,
        v: VarId,
    ) -> impl Iterator<Item = &'v Reference> + 'v {
        let t = vf.tree;
        let var = &vf.variables[v];
        let assignment_references: HashSet<(usize, usize)> = var
            .assignments
            .iter()
            .flat_map(|&a| vf.assignments[a].references.iter().map(|&n| t.range(n)))
            .collect();
        var.references.iter().filter(move |r| {
            !vf.reference_explicit(r) || !assignment_references.contains(&t.range(r.node))
        })
    }
}
