//! `Style/MixinUsage`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` for `include`/`extend`/`prepend`
//! and reports the `send` when it matches `(send nil? {:include :extend
//! :prepend} const+)` and `in_top_level_scope?`, which holds for the AST
//! root, or for a node whose parent is a `kwbegin`, `begin`, `if` or `def`
//! that is itself in top-level scope. In Prism terms:
//!
//! * The `send` is a `CallNode` without a receiver, named `include`, `extend`
//!   or `prepend`, with at least one argument, every argument a
//!   `ConstantReadNode` or `ConstantPathNode` (Parser's `const`, including
//!   `::M` and `expr::M`). A block pass (`&b`, Prism's `BlockArgumentNode` in
//!   `block`) is a Parser argument that is not a `const`; a literal block
//!   (`BlockNode`) makes the `send` the child of a Parser `block`, which is
//!   not in the list. Either way there is no offense.
//! * The scope is tracked top-down: a node is in top-level scope exactly when
//!   it is the root or its parent is one of the four types and in scope.
//!   Once a non-listed ancestor appears the answer is false for everything
//!   below it.
//! * Prism's `ProgramNode` is the root. `StatementsNode` has no Parser node of
//!   its own (one statement is the parent's direct child, several are a
//!   `begin`, which is listed), so it passes the scope through. So does
//!   `ElseNode` (Parser puts the else branch straight into the `if`).
//! * `begin`: Prism's `ParenthesesNode` (`(expr)`). `EmbeddedStatementsNode`
//!   (`"#{...}"`) is a Parser `begin` too, but its parent is always a
//!   `dstr`/`dsym`/`xstr`/`regexp`, so it is out of scope.
//! * `kwbegin`: a `BeginNode` without `rescue`/`ensure`. With either, Parser
//!   puts the body under a `rescue`/`ensure` node (also for the implicit
//!   `BeginNode` of a `def`, block or class body), so it is out of scope.
//! * `if`: `IfNode` (`if`, `elsif`, modifier, ternary) and `UnlessNode`,
//!   all of their children (the condition too).
//! * `def`: a `DefNode` without a receiver (with one it is a `defs`), for its
//!   body only: parameter default values sit under `optarg`/`kwoptarg`.
//! * The offense is the whole `send` (no block), so the `CallNode`'s range.
//!   No correction.

use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/MixinUsage";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MixinUsage),
    notes: "0 diffs on the spec corpus, 5 real-world trees (own and default config) and adversarial inputs (scope through begin/kwbegin/if/unless/elsif/ternary/def, rescue/ensure, defs, param defaults, blocks, interpolation, block-pass, non-ASCII constants, CRLF, endless def); no options",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MixinUsage;

/// The cop has no options of its own.
struct Configured;

impl super::NativeCop for MixinUsage {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `Severity` is applied by the runner.
        Ok(Box::new(Configured))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node())
    }
}

/// Runs the cop over one parsed file.
pub fn check(root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        scope: true,
        here: true,
        saved: vec![],
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker {
    /// Whether a node visited now is in top-level scope.
    scope: bool,
    /// Whether the node just entered is in top-level scope.
    here: bool,
    saved: Vec<bool>,
    offenses: Vec<Offense>,
}

/// Whether `node`'s children are in top-level scope when it is: the Parser
/// `begin`/`kwbegin`/`if`/`def`, and the Prism nodes Parser has no node for.
fn passes_scope(node: &Node<'_>) -> bool {
    match node {
        Node::ProgramNode { .. }
        | Node::StatementsNode { .. }
        | Node::ElseNode { .. }
        | Node::ParenthesesNode { .. }
        | Node::IfNode { .. }
        | Node::UnlessNode { .. } => true,
        Node::BeginNode { .. } => {
            let b = node.as_begin_node().unwrap();
            b.rescue_clause().is_none() && b.ensure_clause().is_none()
        }
        Node::DefNode { .. } => node.as_def_node().unwrap().receiver().is_none(),
        _ => false,
    }
}

/// Whether Parser reads `node` as a `const`: Prism's constant read or path,
/// unless its (last) name starts with a non-ASCII character, which Parser
/// lexes as an identifier (`Ä` and `A::Ä` are `send`s; `Ä::B` is a `const`).
fn parser_const(node: &Node<'_>) -> bool {
    let name = match node {
        Node::ConstantReadNode { .. } => node.as_constant_read_node().unwrap().name().as_slice(),
        Node::ConstantPathNode { .. } => {
            node.as_constant_path_node().unwrap().name_loc().as_slice()
        }
        _ => return false,
    };
    name.first().is_some_and(u8::is_ascii)
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.saved.push(self.scope);
        self.here = self.scope;
        if !passes_scope(&node) {
            self.scope = false;
        }
    }

    fn visit_branch_node_leave(&mut self) {
        self.scope = self.saved.pop().unwrap_or(false);
    }

    fn visit_leaf_node_enter(&mut self, _node: Node<'pr>) {
        self.here = self.scope;
    }

    // Visited directly by `visit_def_node` (no enter hook): parameter
    // defaults are under `optarg`/`kwoptarg`, never in scope.
    fn visit_parameters_node(&mut self, node: &ruby_prism::ParametersNode<'pr>) {
        let saved = self.scope;
        self.scope = false;
        ruby_prism::visit_parameters_node(self, node);
        self.scope = saved;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.here {
            self.on_send(node);
        }
        ruby_prism::visit_call_node(self, node);
    }
}

impl Checker {
    fn on_send(&mut self, node: &CallNode<'_>) {
        if node.receiver().is_some() || node.block().is_some() {
            return;
        }
        let statement = match node.name().as_slice() {
            b"include" => "include",
            b"extend" => "extend",
            b"prepend" => "prepend",
            _ => return,
        };
        let Some(args) = node.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.is_empty() || !args.iter().all(|a| parser_const(&a)) {
            return;
        }
        let loc = node.location();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "`{statement}` is used at the top level. Use inside `class` or `module`."
            ),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            ..Default::default()
        });
    }
}
