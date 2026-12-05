//! `Lint/NoReturnInBeginEndBlocks`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), on every `lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/
//! `casgn`/`or_asgn`/`op_asgn` node (not `and_asgn`, not `masgn`), walks
//! every `kwbegin` descendant and, within it, every `return` descendant, and
//! flags the `return` unless an ancestor between it and that `kwbegin` is a
//! `def`/`defs` or a lambda block. Repeated reports of one `return` (nested
//! assignments, nested `kwbegin`s) collapse into one, as `add_offense` does.
//!
//! So a `return` is flagged exactly when some `kwbegin` above it lies inside
//! one of those assignments and no def/lambda sits between that `kwbegin`
//! and the `return`. One walk tracks that with two flags: `in_asgn` (an
//! ancestor is such an assignment) and `armed` (a `kwbegin` inside an
//! assignment was entered since the last def/lambda).
//!
//! Parser-vs-Prism mapping:
//!
//! * `lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/`casgn` with a value = the
//!   `*WriteNode`s (`ConstantPathWriteNode` for `A::B = v`, whose scope is
//!   inside the node in both ASTs).
//! * `or_asgn` = every `*OrWriteNode`, `op_asgn` = every `*OperatorWriteNode`
//!   (`Call*`/`Index*` included: `a.b ||= v`, `a[i] += v`). The whole node
//!   counts, receiver and index arguments too, as Parser's children do.
//! * Value-less `casgn`s Parser builds as targets (`A::B, c = ...`,
//!   `for A::B in x`, `rescue => A::B`) = `ConstantPathTargetNode`, whose
//!   scope can hold a `kwbegin`. The other `*TargetNode`s have no children.
//! * `and_asgn` itself is not handled, but its target is: Parser's
//!   `(and_asgn (casgn scope :C) v)` fires on the `casgn`, so a
//!   `ConstantPathAndWriteNode`'s target (only) counts as an assignment.
//! * `kwbegin` = a BeginNode with a `begin` keyword (Prism also uses
//!   keyword-less BeginNodes for implicit `rescue`/`ensure` bodies, which
//!   are not `kwbegin`).
//! * `return` = ReturnNode; the offense is its whole range.
//! * `any_def_type?` = DefNode. A lambda block (`send_node.method?(:lambda)`,
//!   any receiver, any block kind) = LambdaNode (`->`) or a CallNode named
//!   `lambda` whose `block` is a BlockNode; Parser's block node covers the
//!   send's receiver and arguments, as Prism's CallNode does.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{ConstantPathAndWriteNode, Node, Visit};

pub const COP_NAME: &str = "Lint/NoReturnInBeginEndBlocks";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NoReturnInBeginEndBlocks),
    notes: "0 diffs: spec corpus (35), rails/mastodon/discourse/sinatra/rubocop-rspec own+default config (44), 85 edge files at TargetRubyVersion 2.7 and 3.4 incl. CRLF and ISO-8859-1; no options, no autocorrect",
};

const MSG: &str = "Do not `return` in `begin..end` blocks in assignment contexts.";

pub struct NoReturnInBeginEndBlocks;

pub struct Cfg;

impl super::NativeCop for NoReturnInBeginEndBlocks {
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
        let mut w = Walker {
            stack: vec![],
            in_asgn: false,
            armed: false,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    /// `(in_asgn, armed)` saved by each `visit_branch_node_enter`.
    stack: Vec<(bool, bool)>,
    in_asgn: bool,
    armed: bool,
    offenses: Vec<Offense>,
}

/// The nodes upstream's callbacks fire on (see the module docs).
fn assignment(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::ConstantPathTargetNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
    )
}

/// `any_def_type?`, or a lambda block (`->` or `lambda { }`).
fn inner_scope(node: &Node<'_>) -> bool {
    if node.as_def_node().is_some() || node.as_lambda_node().is_some() {
        return true;
    }
    node.as_call_node().is_some_and(|c| {
        c.name().as_slice() == b"lambda" && c.block().is_some_and(|b| b.as_block_node().is_some())
    })
}

impl Walker {
    fn on_return(&mut self, node: &Node<'_>) {
        if !self.armed {
            return;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if !self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push((self.in_asgn, self.armed));
        if assignment(&node) {
            self.in_asgn = true;
        } else if inner_scope(&node) {
            self.armed = false;
        } else if let Some(b) = node.as_begin_node() {
            if b.begin_keyword_loc().is_some() && self.in_asgn {
                self.armed = true;
            }
        } else if node.as_return_node().is_some() {
            self.on_return(&node);
        }
    }

    fn visit_branch_node_leave(&mut self) {
        if let Some((in_asgn, armed)) = self.stack.pop() {
            self.in_asgn = in_asgn;
            self.armed = armed;
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if node.as_return_node().is_some() {
            self.on_return(&node);
        }
    }

    fn visit_constant_path_and_write_node(&mut self, node: &ConstantPathAndWriteNode<'pr>) {
        // Parser's `(and_asgn (casgn scope :C) v)`: the `casgn` fires.
        let saved = self.in_asgn;
        self.in_asgn = true;
        self.visit(&node.target().as_node());
        self.in_asgn = saved;
        self.visit(&node.value());
    }
}
