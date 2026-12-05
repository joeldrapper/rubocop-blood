//! `Style/MethodCalledOnDoEndBlock`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3): `on_block`/`on_numblock`/`on_itblock` ignore
//! the block's send node, and `on_send`/`on_csend` report every other send
//! whose receiver is a block (`any_block_type?`) opened with `do`
//! (`BlockNode#keywords?`), from the receiver's `loc.end` to the end of the
//! send. No options, no autocorrect.
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser block receiver is a `CallNode`, `SuperNode` or
//!   `ForwardingSuperNode` holding a `BlockNode`, or a `LambdaNode`
//!   (`-> do ... end`); numbered and `it` parameters are the same nodes.
//! * Parser `send`/`csend` nodes are `CallNode`s (minus those holding a
//!   `BlockNode`: they are a block's send node, which `on_block` ignores),
//!   the receiver part of the `Call*WriteNode`/`Index*WriteNode` operator
//!   assignments (ending at the selector / `]`), and the
//!   `CallTargetNode`/`IndexTargetNode` multiple-assignment, `rescue =>` and
//!   `for` targets.

use super::util::send_range;
use crate::offense::{Offense, Severity};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, CallTargetNode,
    IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, IndexTargetNode, Location, Node,
    Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/MethodCalledOnDoEndBlock";

const MSG: &str = "Avoid chaining a method call on a do...end block.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MethodCalledOnDoEndBlock),
    notes: "no options; zero diffs: spec corpus, real-world corpus (default and own \
            configs) and edge cases (op-assign, masgn targets, lambdas, super, &.)",
};

pub struct MethodCalledOnDoEndBlock;

struct Configured;

impl super::NativeCop for MethodCalledOnDoEndBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: &file.source.raw,
            seen: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    /// `current_offense_locations`: `add_offense` drops a repeated range.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `on_send`: a send with `receiver` ending at `send_end`.
    fn on_send(&mut self, receiver: Option<Node<'_>>, send_end: usize) {
        let Some(receiver) = receiver else {
            return;
        };
        // `receiver.any_block_type? && receiver.keywords?`
        let Some(closing) = do_block_end(self.src, &receiver) else {
            return;
        };
        // `range_between(receiver.loc.end.begin_pos, node.source_range.end_pos)`
        if !self.seen.insert((closing, send_end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: closing,
            end: send_end,
            ..Default::default()
        });
    }
}

/// `loc.end.begin_pos` of a Parser `block`/`numblock`/`itblock` node opened
/// with `do` (`BlockNode#keywords?`), or `None` for anything else.
fn do_block_end(src: &[u8], node: &Node<'_>) -> Option<usize> {
    let (opening, closing): (Location<'_>, Location<'_>) = if let Some(c) = node.as_call_node() {
        let b = c.block()?.as_block_node()?;
        (b.opening_loc(), b.closing_loc())
    } else if let Some(s) = node.as_super_node() {
        let b = s.block()?.as_block_node()?;
        (b.opening_loc(), b.closing_loc())
    } else if let Some(s) = node.as_forwarding_super_node() {
        let b = s.block()?;
        (b.opening_loc(), b.closing_loc())
    } else {
        let l = node.as_lambda_node()?;
        (l.opening_loc(), l.closing_loc())
    };
    let o = opening.start() as usize..opening.end() as usize;
    (&src[o] == b"do").then_some(closing.start() as usize)
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // `on_block` ignores a block's send node (`ignore_node(node.send_node)`).
        if !node.block().is_some_and(|b| b.as_block_node().is_some()) {
            self.on_send(node.receiver(), send_range(node).1);
        }
        ruby_prism::visit_call_node(self, node);
    }

    // `(op_asgn (send recv :meth) ...)`: the send ends at the selector.
    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        if let Some(m) = node.message_loc() {
            self.on_send(node.receiver(), m.end() as usize);
        }
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        if let Some(m) = node.message_loc() {
            self.on_send(node.receiver(), m.end() as usize);
        }
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        if let Some(m) = node.message_loc() {
            self.on_send(node.receiver(), m.end() as usize);
        }
        ruby_prism::visit_call_or_write_node(self, node);
    }

    // `(op_asgn (send recv :[] args) ...)`: the send ends at `]`.
    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        self.on_send(node.receiver(), node.closing_loc().end() as usize);
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        self.on_send(node.receiver(), node.closing_loc().end() as usize);
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        self.on_send(node.receiver(), node.closing_loc().end() as usize);
        ruby_prism::visit_index_or_write_node(self, node);
    }

    // `(send recv :meth=)` / `(send recv :[]= args)` assignment targets.
    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        self.on_send(Some(node.receiver()), node.message_loc().end() as usize);
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        self.on_send(Some(node.receiver()), node.closing_loc().end() as usize);
        ruby_prism::visit_index_target_node(self, node);
    }
}
