//! `Style/MultilineBlockChain`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), for every Parser `block`/`numblock`/`itblock`,
//! walks `send_node.each_node(:call)` (the send itself, then its whole
//! subtree in pre-order, arguments included) and reports the first `send`/
//! `csend` whose receiver is a multi-line block, from the receiver's
//! `loc.end` to the end of the block's send node, then stops. A block is
//! multi-line by `BlockNode#multiline?`: its `loc.begin` (`{`/`do`) and
//! `loc.end` are on different lines, wherever the send part starts.
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser block is a `CallNode`, `SuperNode` or `ForwardingSuperNode`
//!   holding a `BlockNode`, or a `LambdaNode`. The block's send node is the
//!   call without its `BlockNode` ([`send_range`]); a lambda's send node is
//!   the childless `(lambda)`, so a lambda never reports.
//! * Parser `send`/`csend` nodes are `CallNode`s, the receiver part of the
//!   `Call*WriteNode`/`Index*WriteNode` operator assignments and the
//!   `CallTargetNode`/`IndexTargetNode` multiple-assignment targets.
//! * Upstream quirk reproduced: the walk covers the send's arguments too,
//!   and stops at the first match, so a chain inside an argument is reported
//!   with a range ending at the outer send, and a second chain in the same
//!   send is not reported.

use super::nodes::Kind;
use super::util::send_range;
use crate::offense::{Offense, Severity};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, CallTargetNode,
    IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, IndexTargetNode, Node, SuperNode,
    Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/MultilineBlockChain";

const MSG: &str = "Avoid multi-line chains of blocks.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineBlockChain),
    notes: "no options; zero diffs: spec corpus and full real-world corpus (default and \
            own configs); reproduces the walk into the send's arguments",
};

pub struct MultilineBlockChain;

struct Configured;

impl super::NativeCop for MultilineBlockChain {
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
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::SuperNode]) {
            let node = nodes.node(id);
            match node.as_call_node() {
                Some(call) => v.at_call(&call),
                None => v.at_super(&node.as_super_node().unwrap()),
            }
        }
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `on_block` for a block whose send node ends at `send_end`; `walk`
    /// runs the `each_node(:call)` search over the send node.
    fn on_block(&mut self, send_end: usize, walk: impl FnOnce(&mut Finder<'_>)) {
        let mut finder = Finder {
            src: self.src,
            found: None,
        };
        walk(&mut finder);
        let Some(begin) = finder.found else {
            return;
        };
        if !self.seen.insert((begin, send_end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end: send_end,
            ..Default::default()
        });
    }
}

impl Checker<'_> {
    fn at_call(&mut self, node: &CallNode<'_>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            self.on_block(send_range(node).1, |f| {
                // The send itself, then its receiver and arguments (a call
                // with a literal block has no block-pass).
                if !f.check(node.receiver()) {
                    if let Some(r) = node.receiver() {
                        f.visit(&r);
                    }
                    if let Some(a) = node.arguments() {
                        f.visit_arguments_node(&a);
                    }
                }
            });
        }
    }

    fn at_super(&mut self, node: &SuperNode<'_>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            let mut end = node.keyword_loc().end() as usize;
            if let Some(a) = node.arguments() {
                end = end.max(a.location().end() as usize);
            }
            if let Some(r) = node.rparen_loc() {
                end = end.max(r.end() as usize);
            }
            self.on_block(end, |f| {
                if let Some(a) = node.arguments() {
                    f.visit_arguments_node(&a);
                }
            });
        }
    }
}

/// `send_node.each_node(:call)` looking for a multi-line block receiver.
struct Finder<'a> {
    src: &'a [u8],
    /// The receiver's `loc.end.begin_pos` once found.
    found: Option<usize>,
}

impl Finder<'_> {
    /// Checks one `send`/`csend` by its receiver; true once found.
    fn check(&mut self, receiver: Option<Node<'_>>) -> bool {
        if self.found.is_some() {
            return true;
        }
        let Some(recv) = receiver else {
            return false;
        };
        // `BlockNode#multiline?`: `loc.begin` and `loc.end` on different lines.
        let Some((opening, closing)) = block_delimiters(&recv) else {
            return false;
        };
        if !self.src[opening..closing].contains(&b'\n') {
            return false;
        }
        self.found = Some(closing);
        true
    }
}

/// The start offsets of `loc.begin` and `loc.end` of a Parser `block`/
/// `numblock`/`itblock` node.
fn block_delimiters(node: &Node<'_>) -> Option<(usize, usize)> {
    let block = if let Some(c) = node.as_call_node() {
        c.block().and_then(|b| b.as_block_node())
    } else if let Some(s) = node.as_super_node() {
        s.block().and_then(|b| b.as_block_node())
    } else if let Some(s) = node.as_forwarding_super_node() {
        s.block()
    } else {
        let l = node.as_lambda_node()?;
        return Some((
            l.opening_loc().start() as usize,
            l.closing_loc().start() as usize,
        ));
    };
    block.map(|b| {
        (
            b.opening_loc().start() as usize,
            b.closing_loc().start() as usize,
        )
    })
}

impl<'pr> Visit<'pr> for Finder<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !self.check(node.receiver()) {
            ruby_prism::visit_call_node(self, node);
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        if !self.check(node.receiver()) {
            ruby_prism::visit_call_operator_write_node(self, node);
        }
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        if !self.check(node.receiver()) {
            ruby_prism::visit_call_and_write_node(self, node);
        }
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        if !self.check(node.receiver()) {
            ruby_prism::visit_call_or_write_node(self, node);
        }
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        if !self.check(node.receiver()) {
            ruby_prism::visit_index_operator_write_node(self, node);
        }
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        if !self.check(node.receiver()) {
            ruby_prism::visit_index_and_write_node(self, node);
        }
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        if !self.check(node.receiver()) {
            ruby_prism::visit_index_or_write_node(self, node);
        }
    }

    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        if !self.check(Some(node.receiver())) {
            ruby_prism::visit_call_target_node(self, node);
        }
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        if !self.check(Some(node.receiver())) {
            ruby_prism::visit_index_target_node(self, node);
        }
    }
}
