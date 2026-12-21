//! `Security/CompoundHash`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs one callback for `send` (restricted to
//! `hash ^ + * |`), `csend` (same restriction) and every `op_asgn`, and adds,
//! in this order (a second offense at one range is dropped):
//!
//! 1. `Use `[...].hash` instead of combining hash values manually.` for an
//!    outermost `({send | op-asgn} _ {:^ | :+ | :* | :|} _)` (no ancestor
//!    matches the same pattern) that has an ancestor matching
//!    `({def | defs _} :hash (args) _)` or
//!    `(block (send _ {:define_method | :define_singleton_method} (sym :hash)) (args) _)`;
//! 2. `Delegate hash directly ...` for `(send (array _) :hash)`;
//! 3. `Calling .hash on elements ...` for a node `(_ _ :hash)` (a `send` or
//!    `csend` of `hash` without arguments) whose grandparent is
//!    `(send array ... :hash)`, i.e. a direct element of an array that is
//!    the receiver of an argument-less `.hash`.
//!
//! No configuration, no autocorrect; severity is the department's warning.
//!
//! Parser shapes over Prism:
//!
//! * A combinator `send` is a non-safe-navigation `CallNode` with exactly
//!   one Parser argument (Prism's arguments plus a `&blk`); an `op_asgn` is
//!   any `*OperatorWriteNode` (variables, constants, `a.b`, `a[i]`) with one
//!   of the operators. Offense ranges are Parser's: a call without its
//!   literal block, an op-assign whole.
//! * Ancestry is tracked with two counters during one pre-order walk: how
//!   many hash definitions and how many combinators enclose the node. A
//!   call's literal block is not under the Parser `send` (the `block` node
//!   wraps the send), so the combinator counter does not cover it; the
//!   `define_method` block does cover receiver, arguments and body. A `def`
//!   covers its receiver too (`def (a ^ b).hash`).
//! * `(args)` is "no parameters": `parameters()` is `None` on a `def`; on a
//!   block, none or `||` without block-locals. A block is Parser's `block`
//!   unless its parameters are numbered (`numblock` from Ruby 2.7) or `it`
//!   (`itblock` from Ruby 3.4); below those versions they are plain blocks
//!   with `(args)`.
//! * `(sym :hash)` is a `SymbolNode` whose value is `hash` (`:"hash"` too).
//! * `Call{Operator,Or,And}WriteNode`s hold a Parser `send` of `read_name`
//!   (`(op_asgn (send recv :hash) ...)`) that upstream's `on_send` sees: a
//!   non-safe-navigation `[x].hash += 1` reports `[x].hash`, and its array's
//!   elements can be redundant.
//! * A redundant element is a `CallNode` named `hash` with no arguments and
//!   no block: with a literal block its parent is Parser's `block`.

use super::util::{BlockKind, block_kind, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Location, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Security/CompoundHash";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CompoundHash),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), fixtures at TargetRubyVersion 2.6/2.7/3.3/3.4 for def/defs/endless/`def hash()`/parameterized defs, define_method/define_singleton_method blocks (`||`, block-locals, params, `_1`/`it` per version, csend receiver, `&->` arg), every op-assign kind (lvar/ivar/cvar/gvar/const/cbase const/call/index/csend), nested and block-wrapped combinators, `&blk`/splat/multi-arg operator calls, monuple/redundant shapes (splat, kwargs, %w, vcall `hash`, parens, csend, `||=`/`&&=`/`+=` on `[..].hash`), heredocs, disable directives, CRLF, ISO-8859-1 magic encoding; no autocorrect upstream",
};

const COMBINATOR_IN_HASH_MSG: &str = "Use `[...].hash` instead of combining hash values manually.";
const MONUPLE_HASH_MSG: &str =
    "Delegate hash directly without wrapping in an array when only using a single value.";
const REDUNDANT_HASH_MSG: &str = "Calling .hash on elements of a hashed array is redundant.";

const OPS: &[&[u8]] = &[b"^", b"+", b"*", b"|"];

pub struct CompoundHash;

struct Cfg {
    /// Parser makes `_1` blocks `numblock`s (target Ruby >= 2.7).
    numblock: bool,
    /// Parser makes `it` blocks `itblock`s (target Ruby >= 3.4).
    itblock: bool,
}

impl super::NativeCop for CompoundHash {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use super::nodes::Kind;
        let nodes = file.nodes();
        let mut w = Walker {
            cfg: self,
            nodes,
            redundant: HashSet::new(),
            seen: HashSet::new(),
            offenses: vec![],
        };
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::IndexOperatorWriteNode,
            Kind::LocalVariableOperatorWriteNode,
            Kind::InstanceVariableOperatorWriteNode,
            Kind::ClassVariableOperatorWriteNode,
            Kind::GlobalVariableOperatorWriteNode,
            Kind::ConstantOperatorWriteNode,
            Kind::ConstantPathOperatorWriteNode,
        ]) {
            w.on_node(id);
        }
        w.offenses
    }
}

struct Walker<'a, 'pr> {
    cfg: &'a Cfg,
    nodes: &'a super::nodes::NodeIndex<'pr>,
    /// Ranges of the elements of arrays hashed with `.hash`.
    redundant: HashSet<(usize, usize)>,
    /// Ranges already reported.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Parser's argument count of the `send`: Prism's plus a `&blk`.
fn parser_arg_count(call: &CallNode<'_>) -> usize {
    call.arguments().map_or(0, |a| a.arguments().iter().count())
        + usize::from(
            call.block()
                .is_some_and(|b| b.as_block_argument_node().is_some()),
        )
}

/// `(send _ {:^ :+ :* :|} _)`.
fn combinator_send(call: &CallNode<'_>) -> bool {
    !call.is_safe_navigation()
        && OPS.contains(&call.name().as_slice())
        && parser_arg_count(call) == 1
}

/// `(send recv :hash)` (no arguments), as a Parser `send`.
fn hash_send(call: &CallNode<'_>) -> bool {
    !call.is_safe_navigation() && call.name().as_slice() == b"hash" && parser_arg_count(call) == 0
}

impl Walker<'_, '_> {
    fn add(&mut self, (begin, end): (usize, usize), msg: &str) {
        if self.seen.insert((begin, end)) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                msg.to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    /// Check 1 for node `id`, a combinator (`is`) at `r`.
    fn combinator(&mut self, id: super::nodes::Id, is: bool, r: (usize, usize)) {
        if is && self.in_hash_def(id) && !self.under_combinator(id) {
            self.add(r, COMBINATOR_IN_HASH_MSG);
        }
    }

    /// Whether an ancestor of `id` is a hash method definition: a `def`
    /// (receiver included) or a `define_method` call (receiver, arguments
    /// and block).
    fn in_hash_def(&self, id: super::nodes::Id) -> bool {
        self.nodes.ancestors(id).any(|a| {
            let n = self.nodes.node(a);
            if let Some(d) = n.as_def_node() {
                d.name().as_slice() == b"hash" && d.parameters().is_none()
            } else if let Some(c) = n.as_call_node() {
                self.dynamic_hash_def(&c)
            } else {
                false
            }
        })
    }

    /// Whether a combinator is a Parser ancestor of `id`: an op-assign, or a
    /// combinator call from anywhere but its literal block.
    fn under_combinator(&self, id: super::nodes::Id) -> bool {
        let nodes = self.nodes;
        let mut child = id;
        for a in nodes.ancestors(id) {
            let n = nodes.node(a);
            let is = if let Some(c) = n.as_call_node() {
                combinator_send(&c) && nodes.kind(child) != super::nodes::Kind::BlockNode
            } else {
                op_write_operator(n).is_some_and(|op| OPS.contains(&op))
            };
            if is {
                return true;
            }
            child = a;
        }
        false
    }

    /// Checks 2 and 3 for the Parser `send` of `.hash` on `recv` (range
    /// `r`): a one-element array is reported, and every element of an array
    /// becomes a redundant candidate.
    fn hash_on(&mut self, recv: Option<Node<'_>>, r: (usize, usize)) {
        let Some(arr) = recv.and_then(|n| n.as_array_node()) else {
            return;
        };
        let elements: Vec<Node<'_>> = arr.elements().iter().collect();
        if elements.len() == 1 {
            self.add(r, MONUPLE_HASH_MSG);
        }
        for e in &elements {
            self.redundant.insert(range(&e.location()));
        }
    }

    /// Check 3 for a `send`/`csend` of `hash` without arguments or block.
    fn redundant_element(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() == b"hash" && call.arguments().is_none() && call.block().is_none()
        {
            let r = range(&call.location());
            if self.redundant.contains(&r) {
                self.add(r, REDUNDANT_HASH_MSG);
            }
        }
    }

    /// `(args)` for a block, with Parser's block flavour.
    fn plain_block_without_args(&self, block: &BlockNode<'_>) -> bool {
        match block_kind(block) {
            BlockKind::Block => match block.parameters() {
                None => true,
                Some(p) => p.as_block_parameters_node().is_some_and(|bp| {
                    bp.parameters().is_none() && bp.locals().iter().next().is_none()
                }),
            },
            BlockKind::Numblock => !self.cfg.numblock,
            BlockKind::Itblock => !self.cfg.itblock,
        }
    }

    /// `(block (send _ {:define_method :define_singleton_method} (sym :hash)) (args) _)`.
    fn dynamic_hash_def(&self, call: &CallNode<'_>) -> bool {
        if call.is_safe_navigation()
            || !matches!(
                call.name().as_slice(),
                b"define_method" | b"define_singleton_method"
            )
        {
            return false;
        }
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return false;
        };
        let Some(args) = call.arguments() else {
            return false;
        };
        let args: Vec<Node<'_>> = args.arguments().iter().collect();
        args.len() == 1
            && args[0]
                .as_symbol_node()
                .is_some_and(|s| s.unescaped() == b"hash")
            && self.plain_block_without_args(&block)
    }

    fn on_node(&mut self, id: super::nodes::Id) {
        let node = self.nodes.node(id);
        if let Some(call) = node.as_call_node() {
            let r = send_range(&call);
            self.combinator(id, combinator_send(&call), r);
            if hash_send(&call) {
                self.hash_on(call.receiver(), r);
            }
            self.redundant_element(&call);
            return;
        }
        if let Some(op) = op_write_operator(node) {
            self.combinator(id, OPS.contains(&op), range(&node.location()));
        }
        // `(op_asgn (send recv :hash) ...)` and the `||=`/`&&=` forms.
        let read = if let Some(n) = node.as_call_operator_write_node() {
            Some((
                n.is_safe_navigation(),
                n.read_name(),
                n.receiver(),
                n.message_loc(),
            ))
        } else if let Some(n) = node.as_call_or_write_node() {
            Some((
                n.is_safe_navigation(),
                n.read_name(),
                n.receiver(),
                n.message_loc(),
            ))
        } else if let Some(n) = node.as_call_and_write_node() {
            Some((
                n.is_safe_navigation(),
                n.read_name(),
                n.receiver(),
                n.message_loc(),
            ))
        } else {
            None
        };
        if let Some((safe, name, recv, msg)) = read
            && !safe
            && name.as_slice() == b"hash"
        {
            let start = node.location().start() as usize;
            let end = msg.map_or(start, |m| m.end() as usize);
            self.hash_on(recv, (start, end));
        }
    }
}

/// The operator of an `op_asgn` (a `*OperatorWriteNode`).
fn op_write_operator<'pr>(node: &Node<'pr>) -> Option<&'pr [u8]> {
    let op = if let Some(n) = node.as_call_operator_write_node() {
        n.binary_operator()
    } else if let Some(n) = node.as_index_operator_write_node() {
        n.binary_operator()
    } else if let Some(n) = node.as_local_variable_operator_write_node() {
        n.binary_operator()
    } else if let Some(n) = node.as_instance_variable_operator_write_node() {
        n.binary_operator()
    } else if let Some(n) = node.as_class_variable_operator_write_node() {
        n.binary_operator()
    } else if let Some(n) = node.as_global_variable_operator_write_node() {
        n.binary_operator()
    } else if let Some(n) = node.as_constant_operator_write_node() {
        n.binary_operator()
    } else if let Some(n) = node.as_constant_path_operator_write_node() {
        n.binary_operator()
    } else {
        return None;
    };
    Some(op.as_slice())
}
