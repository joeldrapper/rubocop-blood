//! `Lint/AssignmentInCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `traverse_node` over the condition of
//! every Parser `if` (`if`, `unless`, ternaries, modifiers, `elsif`),
//! `while` and `until` (not `while_post`/`until_post`, i.e. not
//! `begin ... end while`). The mapping onto Prism:
//!
//! * Parser `if` = `IfNode`/`UnlessNode`, except the guard of an `in`
//!   clause (Prism's `InNode` pattern is an `IfNode`/`UnlessNode`; Parser's
//!   `if_guard` gets no `on_if`). `while`/`until` = `WhileNode`/`UntilNode`
//!   without the begin-modifier flag.
//! * The walk stops at any block (a `CallNode`/`SuperNode`/
//!   `ForwardingSuperNode` with a `BlockNode`, a `LambdaNode`) and at
//!   `defined?`.
//! * `send`/`csend` = `CallNode`: one that is not an assignment method (name
//!   ending in `=`, not a comparison) skips its subtree; a setter's operator
//!   is `equal_loc` (absent for `a.[]=(1, 2)`, as in Parser). Call and index
//!   op-assignments (`a.b += c`, `a[i] ||= c`) keep only their value: the
//!   wrapped `send` skips the rest. `/(?<x>)/ =~ y` (`MatchWriteNode`) is
//!   Parser's `match_with_lvasgn`, not a `send`: its operands are walked.
//! * Parser `begin` = `ParenthesesNode`, `EmbeddedStatementsNode`, or a
//!   `StatementsNode` with >= 2 statements that is not the direct body of a
//!   rescue-less, ensure-less `BeginNode` (Parser's `kwbegin` holds those
//!   statements itself). An empty one, or (with `AllowSafeAssignment`) one
//!   holding just an `=` assignment or setter call, skips its subtree; the
//!   statements of a multi-statement one are "discarded" (no offense).
//! * Assignment targets (`LocalVariableTargetNode`, `CallTargetNode`, the
//!   target of op-assignments, ...) have no operator: no offense.
//!
//! The same assignment can be reached from nested conditions; offenses are
//! deduplicated by range, as `add_offense` does.

use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/AssignmentInCondition";

const MSG_WITH_SAFE: &str = "Use `==` if you meant to do a comparison or wrap the expression \
     in parentheses to indicate you meant to assign in a condition.";
const MSG_WITHOUT_SAFE: &str =
    "Use `==` if you meant to do a comparison or move the assignment up out of the condition.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AssignmentInCondition),
    notes: "0 diffs: spec corpus, 5 repos own + default config, AllowSafeAssignment: false \
            on default repos, adversarial edge files (2.7 and 3.4, both option values); \
            autocorrect -a/-A on rails/mastodon/discourse and -A on the rubocop specs",
};

pub struct AssignmentInCondition;

pub struct Cfg {
    safe_allowed: bool,
}

impl super::NativeCop for AssignmentInCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            safe_allowed: cop_config
                .get("AllowSafeAssignment")
                .is_some_and(Value::truthy),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut finder = Finder {
            safe_allowed: self.safe_allowed,
            len: file.source.raw.len(),
            seen: HashSet::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::IfNode,
            super::nodes::Kind::UnlessNode,
            super::nodes::Kind::WhileNode,
            super::nodes::Kind::UntilNode,
        ]) {
            let n = nodes.node(id);
            // A guard is Parser's `if_guard`/`unless_guard`, not an `if`:
            // an `IfNode`/`UnlessNode` whose parent is an `InNode` is its
            // pattern (the other child is a `StatementsNode`).
            if nodes
                .parent_node(id)
                .is_some_and(|p| p.as_in_node().is_some())
            {
                continue;
            }
            if let Some(n) = n.as_if_node() {
                finder.visit_if_node(&n);
            } else if let Some(n) = n.as_unless_node() {
                finder.visit_unless_node(&n);
            } else if let Some(n) = n.as_while_node() {
                finder.visit_while_node(&n);
            } else if let Some(n) = n.as_until_node() {
                finder.visit_until_node(&n);
            }
        }
        finder.offenses
    }
}

/// Finds the conditions (`on_if`/`on_while`/`on_until`).
struct Finder {
    safe_allowed: bool,
    len: usize,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Finder {
    fn check(&mut self, condition: &Node<'_>) {
        let mut t = Traverse {
            safe_allowed: self.safe_allowed,
            kwbegin_direct: false,
            discarded: HashSet::new(),
            found: vec![],
        };
        t.visit(condition);
        for (op, node) in t.found {
            if !self.seen.insert(op) {
                continue;
            }
            let corrector = self.safe_allowed.then(|| {
                let mut c = Corrector::new(self.len);
                let _ = c.wrap(node.0, node.1, "(", ")");
                c
            });
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Warning,
                message: if self.safe_allowed {
                    MSG_WITH_SAFE
                } else {
                    MSG_WITHOUT_SAFE
                }
                .to_string(),
                begin: op.0,
                end: op.1,
                correctable: corrector.is_some(),
                corrector,
                ..Default::default()
            });
        }
    }
}

impl Finder {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'_>) {
        self.check(&node.predicate());
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'_>) {
        self.check(&node.predicate());
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'_>) {
        if !node.is_begin_modifier() {
            self.check(&node.predicate());
        }
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'_>) {
        if !node.is_begin_modifier() {
            self.check(&node.predicate());
        }
    }
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// rubocop-ast `assignment_method?`.
fn assignment_method(name: &[u8]) -> bool {
    name.ends_with(b"=") && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=")
}

/// `equals_asgn?` or `setter_method?` (a call with an operator).
fn safe_target(node: &Node<'_>) -> bool {
    node.as_local_variable_write_node().is_some()
        || node.as_instance_variable_write_node().is_some()
        || node.as_class_variable_write_node().is_some()
        || node.as_global_variable_write_node().is_some()
        || node.as_constant_write_node().is_some()
        || node.as_constant_path_write_node().is_some()
        || node.as_multi_write_node().is_some()
        || node.as_call_node().is_some_and(|c| c.equal_loc().is_some())
}

/// `traverse_node` over one condition.
struct Traverse {
    safe_allowed: bool,
    /// The next `StatementsNode` is a `kwbegin`'s own children.
    kwbegin_direct: bool,
    /// Ranges of the statements of multi-statement Parser `begin`s.
    discarded: HashSet<(usize, usize)>,
    /// (operator range, assignment range) of each offense.
    found: Vec<((usize, usize), (usize, usize))>,
}

impl Traverse {
    fn assignment(&mut self, node: (usize, usize), op: Option<Location<'_>>) {
        if let Some(op) = op
            && !self.discarded.contains(&node)
        {
            self.found.push((range(&op), node));
        }
    }

    /// Whether a Parser `begin` with these children skips its subtree.
    fn skip_begin(&self, children: &[Node<'_>]) -> bool {
        match children {
            [] => true,
            [one] => self.safe_allowed && safe_target(one),
            _ => false,
        }
    }
}

macro_rules! equals_asgn {
    ($($visit:ident: $ty:ident),* $(,)?) => {
        $(fn $visit(&mut self, node: &ruby_prism::$ty<'pr>) {
            self.assignment(range(&node.location()), Some(node.operator_loc()));
            ruby_prism::$visit(self, node);
        })*
    };
}

macro_rules! value_only {
    ($($visit:ident: $ty:ident),* $(,)?) => {
        $(fn $visit(&mut self, node: &ruby_prism::$ty<'pr>) {
            self.visit(&node.value());
        })*
    };
}

impl<'pr> Visit<'pr> for Traverse {
    equals_asgn! {
        visit_local_variable_write_node: LocalVariableWriteNode,
        visit_instance_variable_write_node: InstanceVariableWriteNode,
        visit_class_variable_write_node: ClassVariableWriteNode,
        visit_global_variable_write_node: GlobalVariableWriteNode,
        visit_constant_write_node: ConstantWriteNode,
        visit_constant_path_write_node: ConstantPathWriteNode,
        visit_multi_write_node: MultiWriteNode,
    }

    value_only! {
        visit_call_operator_write_node: CallOperatorWriteNode,
        visit_call_and_write_node: CallAndWriteNode,
        visit_call_or_write_node: CallOrWriteNode,
        visit_index_operator_write_node: IndexOperatorWriteNode,
        visit_index_and_write_node: IndexAndWriteNode,
        visit_index_or_write_node: IndexOrWriteNode,
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some())
            || !assignment_method(node.name().as_slice())
        {
            return;
        }
        self.assignment(range(&node.location()), node.equal_loc());
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, _node: &ruby_prism::ForwardingSuperNode<'pr>) {
        // `zsuper` has no children; with a block it is a block.
    }

    fn visit_lambda_node(&mut self, _node: &ruby_prism::LambdaNode<'pr>) {}

    fn visit_defined_node(&mut self, _node: &ruby_prism::DefinedNode<'pr>) {}

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        if let Some(a) = call.arguments() {
            self.visit_arguments_node(&a);
        }
    }

    fn visit_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'pr>) {
        let children: Vec<Node<'pr>> = match node.body() {
            None => vec![],
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![b],
            },
        };
        if !self.skip_begin(&children) {
            ruby_prism::visit_parentheses_node(self, node);
        }
    }

    fn visit_embedded_statements_node(&mut self, node: &ruby_prism::EmbeddedStatementsNode<'pr>) {
        let children: Vec<Node<'pr>> = node
            .statements()
            .map(|s| s.body().iter().collect())
            .unwrap_or_default();
        if !self.skip_begin(&children) {
            ruby_prism::visit_embedded_statements_node(self, node);
        }
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        self.kwbegin_direct = node.statements().is_some()
            && node.rescue_clause().is_none()
            && node.ensure_clause().is_none();
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let kwbegin_direct = std::mem::take(&mut self.kwbegin_direct);
        let body = node.body();
        if body.iter().count() >= 2 && !kwbegin_direct {
            for child in body.iter() {
                self.discarded.insert(range(&child.location()));
            }
        }
        ruby_prism::visit_statements_node(self, node);
    }
}
