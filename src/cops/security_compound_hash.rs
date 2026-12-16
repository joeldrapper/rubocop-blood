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
use ruby_prism::{
    BlockNode, CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode,
    ClassVariableOperatorWriteNode, ConstantOperatorWriteNode, ConstantPathOperatorWriteNode,
    DefNode, GlobalVariableOperatorWriteNode, IndexOperatorWriteNode,
    InstanceVariableOperatorWriteNode, LocalVariableOperatorWriteNode, Location, Node, Visit,
};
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
        let mut w = Walker {
            cfg: self,
            in_hash_def: 0,
            combinators: 0,
            redundant: HashSet::new(),
            seen: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    /// Enclosing hash method definitions.
    in_hash_def: usize,
    /// Enclosing combinators (Parser ancestors).
    combinators: usize,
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

impl Walker<'_> {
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

    /// Check 1 for a combinator at `r`; returns whether it is one.
    fn combinator(&mut self, is: bool, r: (usize, usize)) -> bool {
        if is && self.in_hash_def > 0 && self.combinators == 0 {
            self.add(r, COMBINATOR_IN_HASH_MSG);
        }
        is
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

    fn op_write<'pr>(&mut self, op: &[u8], loc: Location<'pr>, visit: impl FnOnce(&mut Self)) {
        let is = self.combinator(OPS.contains(&op), range(&loc));
        self.combinators += usize::from(is);
        visit(self);
        self.combinators -= usize::from(is);
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let r = send_range(node);
        let is = self.combinator(combinator_send(node), r);
        if hash_send(node) {
            self.hash_on(node.receiver(), r);
        }
        self.redundant_element(node);

        let hash_def = self.dynamic_hash_def(node);
        self.in_hash_def += usize::from(hash_def);
        self.combinators += usize::from(is);
        if let Some(recv) = node.receiver() {
            self.visit(&recv);
        }
        if let Some(args) = node.arguments() {
            self.visit_arguments_node(&args);
        }
        let block = node.block();
        if let Some(b) = block
            .as_ref()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            self.visit(b);
        }
        self.combinators -= usize::from(is);
        if let Some(b) = block
            .as_ref()
            .filter(|b| b.as_block_argument_node().is_none())
        {
            self.visit(b);
        }
        self.in_hash_def -= usize::from(hash_def);
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        let hash_def = node.name().as_slice() == b"hash" && node.parameters().is_none();
        self.in_hash_def += usize::from(hash_def);
        ruby_prism::visit_def_node(self, node);
        self.in_hash_def -= usize::from(hash_def);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        let op = node.binary_operator();
        self.op_write(op.as_slice(), node.location(), |w| {
            if !node.is_safe_navigation() && node.read_name().as_slice() == b"hash" {
                let start = node.location().start() as usize;
                let end = node.message_loc().map_or(start, |m| m.end() as usize);
                w.hash_on(node.receiver(), (start, end));
            }
            ruby_prism::visit_call_operator_write_node(w, node);
        });
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        if !node.is_safe_navigation() && node.read_name().as_slice() == b"hash" {
            let start = node.location().start() as usize;
            let end = node.message_loc().map_or(start, |m| m.end() as usize);
            self.hash_on(node.receiver(), (start, end));
        }
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        if !node.is_safe_navigation() && node.read_name().as_slice() == b"hash" {
            let start = node.location().start() as usize;
            let end = node.message_loc().map_or(start, |m| m.end() as usize);
            self.hash_on(node.receiver(), (start, end));
        }
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        let op = node.binary_operator();
        self.op_write(op.as_slice(), node.location(), |w| {
            ruby_prism::visit_index_operator_write_node(w, node)
        });
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.op_write(op.as_slice(), node.location(), |w| {
            ruby_prism::visit_local_variable_operator_write_node(w, node)
        });
    }

    fn visit_instance_variable_operator_write_node(
        &mut self,
        node: &InstanceVariableOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.op_write(op.as_slice(), node.location(), |w| {
            ruby_prism::visit_instance_variable_operator_write_node(w, node)
        });
    }

    fn visit_class_variable_operator_write_node(
        &mut self,
        node: &ClassVariableOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.op_write(op.as_slice(), node.location(), |w| {
            ruby_prism::visit_class_variable_operator_write_node(w, node)
        });
    }

    fn visit_global_variable_operator_write_node(
        &mut self,
        node: &GlobalVariableOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.op_write(op.as_slice(), node.location(), |w| {
            ruby_prism::visit_global_variable_operator_write_node(w, node)
        });
    }

    fn visit_constant_operator_write_node(&mut self, node: &ConstantOperatorWriteNode<'pr>) {
        let op = node.binary_operator();
        self.op_write(op.as_slice(), node.location(), |w| {
            ruby_prism::visit_constant_operator_write_node(w, node)
        });
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.op_write(op.as_slice(), node.location(), |w| {
            ruby_prism::visit_constant_path_operator_write_node(w, node)
        });
    }
}
