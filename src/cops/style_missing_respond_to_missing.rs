//! `Style/MissingRespondToMissing`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports every `def`/`defs` named
//! `method_missing` unless a node *of the same type* (`def` for `def`,
//! `defs` for `def self.x`/`def obj.x`) named `respond_to_missing?` is a
//! descendant of the search root and has the same enclosing scope. The
//! enclosing scope is the nearest `class`/`module`/`sclass` ancestor
//! (Prism's `ClassNode`/`ModuleNode`/`SingletonClassNode`, whichever child
//! of it the def sits in); the search root is that scope or, at the top
//! level, the def's Parser parent. So inside a scope the search is the
//! scope's whole subtree without nested scopes; at the top level it is the
//! Parser parent's subtree without any scope.
//!
//! The Parser parent at the top level, from Prism:
//!
//! * A `StatementsNode` of two or more statements is a Parser `begin` (or,
//!   for `begin`/parentheses, the node holding the statements directly:
//!   the same descendants), so the parent is those statements.
//! * A single statement has no wrapper: the parent is the statements' owner,
//!   seen through Prism-only nodes. A program's lone statement is the root,
//!   which has no parent, so upstream reports it (`search_root` is `nil`).
//! * `BlockNode` is part of Parser's `block`, which wraps the call: the
//!   parent is the `CallNode` (or `super`) that owns the block.
//!   `ArgumentsNode` (`private def ...`) is part of the call.
//! * `BeginNode` with `rescue` is Parser's `(rescue body resbody... else)`
//!   inside `ensure` and `kwbegin`: a lone body or `else` statement's parent
//!   is the `rescue` node (body, rescue clauses and `else`, not `ensure`). A
//!   lone `ensure` statement's parent is the `ensure` node (the whole
//!   `BeginNode`). A `RescueNode` is one `resbody`, without the later
//!   clauses Prism chains through `subsequent`.
//! * An `ElseNode` of `if`/`unless`/`case` is part of that node.
//!
//! The parent itself is never a candidate (`each_descendant`).
//!
//! `AllCops: UseProjectIndex` sends the cop to the bridge (see
//! `docs/project-index.md`); without an index upstream is file-local, which
//! is what runs here.

use crate::config::value::Value;
use crate::config::{Config as RcConfig, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Style/MissingRespondToMissing";

const MSG: &str = "When using `method_missing`, define `respond_to_missing?`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MissingRespondToMissing),
    notes: "file-local search (scope, or the top-level Parser parent rebuilt from Prism); zero diffs on the spec corpus, 10 real-world runs and adversarial top-level/rescue/ensure/block shapes; no options; UseProjectIndex goes to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MissingRespondToMissing;

impl super::NativeCop for MissingRespondToMissing {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &RcConfig,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // With the project index, upstream also consults other definitions
        // of the class (`respond_to_missing_elsewhere?`): leave that to the
        // bridge.
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        Ok(Box::new(Configured))
    }
}

/// The cop (it has no options).
pub struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node())
    }
}

/// Runs the cop over one parsed file.
pub fn check(root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        stack: vec![],
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

/// Prism's generated visitor reaches a field of a fixed node type (a
/// body's `StatementsNode`, a `RescueNode`, an `ElseNode`, ...) through its
/// typed `visit_*` method, without `visit_branch_node_enter`: these push it
/// on the stack unless `visit` already did.
macro_rules! typed_fields {
    ($($method:ident: $ty:ident,)*) => {
        $(
            fn $method(&mut self, node: &ruby_prism::$ty<'pr>) {
                let as_node = node.as_node();
                if self.on_top(&as_node) {
                    ruby_prism::$method(self, node);
                } else {
                    self.stack.push(as_node);
                    ruby_prism::$method(self, node);
                    self.stack.pop();
                }
            }
        )*
    };
}

struct Checker<'pr> {
    /// The branch nodes enclosing the current node, outermost first.
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if let Some(def) = node.as_def_node() {
            self.on_def(&def);
        }
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    typed_fields! {
        visit_arguments_node: ArgumentsNode,
        visit_block_argument_node: BlockArgumentNode,
        visit_block_node: BlockNode,
        visit_call_node: CallNode,
        visit_constant_path_node: ConstantPathNode,
        visit_else_node: ElseNode,
        visit_ensure_node: EnsureNode,
        visit_local_variable_target_node: LocalVariableTargetNode,
        visit_parameters_node: ParametersNode,
        visit_rescue_node: RescueNode,
        visit_splat_node: SplatNode,
        visit_statements_node: StatementsNode,
    }
}

impl<'pr> Checker<'pr> {
    /// Whether `node` is the top of the stack (entered through `visit`).
    fn on_top(&self, node: &Node<'pr>) -> bool {
        self.stack.last().is_some_and(|top| {
            std::mem::discriminant(top) == std::mem::discriminant(node)
                && top.location().start() == node.location().start()
                && top.location().end() == node.location().end()
        })
    }
}

fn is_scope(node: &Node<'_>) -> bool {
    node.as_class_node().is_some()
        || node.as_module_node().is_some()
        || node.as_singleton_class_node().is_some()
}

/// Where upstream's `each_descendant` looks.
enum Region<'a, 'pr> {
    /// The subtree of this node, without the node itself.
    Below(&'a Node<'pr>),
    /// These nodes and their subtrees.
    Parts(Vec<Node<'pr>>),
}

impl<'pr> Checker<'pr> {
    fn on_def(&mut self, def: &DefNode<'pr>) {
        if def.name().as_slice() != b"method_missing" {
            return;
        }
        let defs = def.receiver().is_some();
        if self.implements_respond_to_missing(defs) {
            return;
        }
        let loc = def.location();
        self.offenses.push(crate::cops::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }

    fn implements_respond_to_missing(&self, defs: bool) -> bool {
        let region = match self.stack.iter().rev().find(|n| is_scope(n)) {
            Some(scope) => Region::Below(scope),
            None => match self.parser_parent() {
                Some(r) => r,
                None => return false,
            },
        };
        let mut s = Search {
            defs,
            root_pending: false,
            found: false,
        };
        match region {
            Region::Below(node) => {
                // Only an overridden `visit_*` takes the flag, so set it
                // only when the root is visited by one of them.
                s.root_pending = node.as_def_node().is_some() || is_scope(node);
                s.visit(node);
            }
            Region::Parts(parts) => {
                for part in &parts {
                    s.visit(part);
                }
            }
        }
        s.found
    }

    /// The Parser parent of the def being entered (the top of the stack is
    /// its Prism parent), at the top level; `None` at the root.
    fn parser_parent(&self) -> Option<Region<'_, 'pr>> {
        let mut i = self.stack.len().checked_sub(1)?;
        loop {
            let node = &self.stack[i];
            if let Some(s) = node.as_statements_node() {
                if s.body().iter().count() >= 2 {
                    return Some(Region::Below(node));
                }
            } else if node.as_program_node().is_some() {
                return None;
            } else if let Some(b) = node.as_begin_node() {
                // Reached from its statements.
                if b.rescue_clause().is_some() {
                    return Some(Region::Parts(rescue_parts(&b)));
                }
                return Some(Region::Below(node));
            } else if node.as_else_node().is_some() {
                let owner = &self.stack[i.checked_sub(1)?];
                if let Some(b) = owner.as_begin_node() {
                    return Some(Region::Parts(rescue_parts(&b)));
                }
                return Some(Region::Below(owner));
            } else if node.as_ensure_node().is_some() {
                return Some(Region::Below(&self.stack[i.checked_sub(1)?]));
            } else if let Some(r) = node.as_rescue_node() {
                let mut parts: Vec<Node<'pr>> = r.exceptions().iter().collect();
                parts.extend(r.reference());
                parts.extend(r.statements().map(|s| s.as_node()));
                return Some(Region::Parts(parts));
            } else if node.as_block_node().is_some() || node.as_arguments_node().is_some() {
                return Some(Region::Below(&self.stack[i.checked_sub(1)?]));
            } else {
                return Some(Region::Below(node));
            }
            i = i.checked_sub(1)?;
        }
    }
}

/// Parser's `(rescue body resbody... else)`.
fn rescue_parts<'pr>(b: &ruby_prism::BeginNode<'pr>) -> Vec<Node<'pr>> {
    let mut parts = vec![];
    parts.extend(b.statements().map(|s| s.as_node()));
    parts.extend(b.rescue_clause().map(|r| r.as_node()));
    parts.extend(b.else_clause().map(|e| e.as_node()));
    parts
}

/// Looks for a same-type `respond_to_missing?` def whose enclosing scope is
/// the searched one: nested scopes are not entered.
struct Search {
    defs: bool,
    /// The next def or scope visited is the search root (not a candidate).
    root_pending: bool,
    found: bool,
}

impl Search {
    fn scope_root(&mut self) -> bool {
        std::mem::take(&mut self.root_pending)
    }
}

impl<'pr> Visit<'pr> for Search {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        let root = self.scope_root();
        if !root
            && node.name().as_slice() == b"respond_to_missing?"
            && node.receiver().is_some() == self.defs
        {
            self.found = true;
        }
        if !self.found {
            ruby_prism::visit_def_node(self, node);
        }
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        if self.scope_root() {
            ruby_prism::visit_class_node(self, node);
        }
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        if self.scope_root() {
            ruby_prism::visit_module_node(self, node);
        }
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        if self.scope_root() {
            ruby_prism::visit_singleton_class_node(self, node);
        }
    }
}
