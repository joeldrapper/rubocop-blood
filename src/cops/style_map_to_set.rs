//! `Style/MapToSet`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send`/`csend` named
//! `to_set` and matches `map_to_set?`:
//!
//! ```text
//! {
//!   $(call (any_block $(call _ {:map :collect}) ...) :to_set)
//!   $(call $(call _ {:map :collect} (block_pass sym)) :to_set)
//! }
//! ```
//!
//! skipping a `to_set` that has a literal block itself (`block_literal?`).
//! The offense is the `map`/`collect` selector; the correction removes
//! `.to_set` (from the dot through the selector, with the spaces and
//! newlines on its left) and renames the selector to `to_set`.
//! Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode (`&.` only changes the flag).
//! * `(any_block (call _ :map) ...)`: in Prism the literal block (`{ }`,
//!   `do end`, numbered or `it` parameters) hangs off the `map` CallNode,
//!   so `to_set`'s receiver is that CallNode with a BlockNode; `map` itself
//!   must have no arguments.
//! * `(call _ :map (block_pass sym))`: `map(&:sym)`, a BlockArgumentNode
//!   whose expression is a SymbolNode (`&:"a#{b}"` is a `dsym`), and no
//!   other arguments.
//! * `to_set` takes no arguments in either branch (a `&blk` is one), and a
//!   literal block on it is `block_literal?`.
//! * `recv.map { }.to_set += 1` / `||=` / `&&=` is
//!   `(op_asgn (send (block ...) :to_set) ...)` in Parser, and that send is
//!   visited by `on_send` too: Prism's `Call{Operator,Or,And}WriteNode`
//!   with `read_name` `to_set`.
//! * Attribute writes (`x.map { }.to_set = y`, multiple-assignment and
//!   `rescue =>` targets) are sends of `to_set=`, outside
//!   `RESTRICT_ON_SEND`.

use super::nodes::Kind;
use super::util::{has_parser_args, literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node};

pub const COP_NAME: &str = "Style/MapToSet";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MapToSet),
    notes: "0 diffs: spec corpus, real repos (default and enabled config), edge cases (&., numbered/it blocks, block-pass, op-assign, multiline, CRLF, comments); -a/-A autocorrect. No options.",
};

pub struct MapToSet;

pub struct Cfg;

impl super::NativeCop for MapToSet {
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                w.on_send(&node);
            } else if let Some(node) = node.as_call_operator_write_node() {
                w.on_op_asgn(
                    node.read_name().as_slice(),
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            } else if let Some(node) = node.as_call_or_write_node() {
                w.on_op_asgn(
                    node.read_name().as_slice(),
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            } else if let Some(node) = node.as_call_and_write_node() {
                w.on_op_asgn(
                    node.read_name().as_slice(),
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            }
        }
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

/// `map_to_set?`'s inner `(call _ {:map :collect} ...)`: a `map`/`collect`
/// call with either a literal block and no arguments, or exactly a
/// `&:sym` block-pass.
fn map_node<'pr>(receiver: Option<Node<'pr>>) -> Option<CallNode<'pr>> {
    let map = receiver?.as_call_node()?;
    if !matches!(map.name().as_slice(), b"map" | b"collect") || map.arguments().is_some() {
        return None;
    }
    let block = map.block()?;
    let matches = block.as_block_node().is_some()
        || block
            .as_block_argument_node()
            .and_then(|b| b.expression())
            .is_some_and(|e| e.as_symbol_node().is_some());
    matches.then_some(map)
}

/// `RangeHelp#range_with_surrounding_space(side: :left)` begin from `pos`:
/// spaces and tabs, then newlines (Parser's buffer reads `\r\n` as `\n`).
fn left_space_begin(src: &[u8], mut pos: usize) -> usize {
    while pos > 0 && matches!(src[pos - 1], b' ' | b'\t') {
        pos -= 1;
    }
    while pos > 0 && src[pos - 1] == b'\n' {
        pos -= 1;
        if pos > 0 && src[pos - 1] == b'\r' {
            pos -= 1;
        }
    }
    pos
}

impl Walker<'_, '_> {
    /// `on_send` for a `to_set` send whose receiver is `receiver`, with
    /// its dot and selector.
    fn check(
        &mut self,
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Location<'_>,
    ) {
        let Some(map) = map_node(receiver) else {
            return;
        };
        let (Some(map_selector), Some(dot)) = (map.message_loc(), dot) else {
            return;
        };
        let (begin, end) = (map_selector.start() as usize, map_selector.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let message = format!(
            "Pass a block to `to_set` instead of calling `{}.to_set`.",
            self.file.source.text(begin, end)
        );
        // `autocorrect`: remove `.to_set` with the space on its left and
        // replace the `map` selector with `to_set`.
        let removal_begin = left_space_begin(&self.file.source.raw, dot.start() as usize);
        // Edits in source order, as upstream's corrector reports them (the
        // `map` selector always precedes `.to_set`).
        let edits = vec![
            Edit {
                begin,
                end,
                replacement: b"to_set".to_vec(),
                replacement_json: None,
            },
            Edit {
                begin: removal_begin,
                end: selector.end() as usize,
                replacement: vec![],
                replacement_json: None,
            },
        ];
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(edits),
        ));
    }

    /// `on_send`/`on_csend`: an argument-less `to_set` without a literal
    /// block of its own (`block_literal?`).
    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"to_set" || has_parser_args(call) {
            return;
        }
        if literal_block(call).is_some() {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        self.check(call.receiver(), call.call_operator_loc(), selector);
    }

    /// The `send` inside an `op_asgn`/`or_asgn`/`and_asgn` of an attribute.
    fn on_op_asgn(
        &mut self,
        name: &[u8],
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
    ) {
        if name != b"to_set" {
            return;
        }
        if let Some(selector) = selector {
            self.check(receiver, dot, selector);
        }
    }
}
