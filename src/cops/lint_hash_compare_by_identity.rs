//! `Lint/HashCompareByIdentity`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `send`/`csend` matching
//! `(call _ {:key? :has_key? :fetch :[] :[]=} (send _ :object_id) ...)`:
//! one of those methods whose first argument is a plain `object_id` call.
//! The offense covers the outer send; there is no autocorrection.
//! Parser-vs-Prism mapping:
//!
//! * The outer `send`/`csend` is a Prism CallNode, plus the sends Parser
//!   nests in assignments: `h[k] += v` / `||=` / `&&=` (Index*WriteNode,
//!   a `[]` send inside `op_asgn`/`or_asgn`/`and_asgn`) and the `[]=` send
//!   of a multiple-assignment, `for` or `rescue =>` target (IndexTargetNode).
//!   Their range is the receiver through `]`.
//! * The offense range of a CallNode is the Parser `send`, without a literal
//!   block (`util::send_range`).
//! * `(send _ :object_id)` is a CallNode named `object_id` without `&.`,
//!   arguments or block: with a literal block it is a Parser `block`, with
//!   `&blk` it has a `block_pass` argument, and a local variable named
//!   `object_id` is an `lvar` (Prism's LocalVariableReadNode). A
//!   parenthesized argument is a `begin` and does not match.

use super::nodes::Kind;
use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{ArgumentsNode, CallNode, Location, Node};

pub const COP_NAME: &str = "Lint/HashCompareByIdentity";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashCompareByIdentity),
    notes: "",
};

const MSG: &str = "Use `Hash#compare_by_identity` instead of using `object_id` for keys.";

const METHODS: &[&[u8]] = &[b"key?", b"has_key?", b"fetch", b"[]", b"[]="];

pub struct HashCompareByIdentity;

pub struct Cfg;

impl super::NativeCop for HashCompareByIdentity {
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
        let mut w = Walker { offenses: vec![] };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_call_node() {
                w.on_send(&n);
            } else if let Some(n) = node.as_index_operator_write_node() {
                w.on_index(n.location(), n.closing_loc(), n.arguments());
            } else if let Some(n) = node.as_index_or_write_node() {
                w.on_index(n.location(), n.closing_loc(), n.arguments());
            } else if let Some(n) = node.as_index_and_write_node() {
                w.on_index(n.location(), n.closing_loc(), n.arguments());
            } else if let Some(n) = node.as_index_target_node() {
                w.on_index(n.location(), n.closing_loc(), n.arguments());
            }
        }
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// `(send _ :object_id)`: no `&.`, arguments or block.
fn is_object_id_send(node: &Node<'_>) -> bool {
    node.as_call_node().is_some_and(|c| {
        c.name().as_slice() == b"object_id"
            && !c.is_safe_navigation()
            && c.arguments().is_none()
            && c.block().is_none()
    })
}

fn first_arg_is_object_id(args: Option<ArgumentsNode<'_>>) -> bool {
    args.and_then(|a| a.arguments().iter().next())
        .is_some_and(|n| is_object_id_send(&n))
}

impl Walker {
    fn add(&mut self, begin: usize, end: usize) {
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            None,
        ));
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if METHODS.contains(&call.name().as_slice()) && first_arg_is_object_id(call.arguments()) {
            let (b, e) = send_range(call);
            self.add(b, e);
        }
    }

    /// The `[]`/`[]=` send of an index assignment or target: receiver
    /// through `]`.
    fn on_index(
        &mut self,
        loc: Location<'_>,
        closing: Location<'_>,
        args: Option<ArgumentsNode<'_>>,
    ) {
        if first_arg_is_object_id(args) {
            self.add(loc.start() as usize, closing.end() as usize);
        }
    }
}
