//! `Style/Strip`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send`/`csend` named
//! `lstrip` or `rstrip` and matches
//! `{(call $(call _ :rstrip) :lstrip) (call $(call _ :lstrip) :rstrip)}`:
//! the call has no arguments and its receiver is a `send`/`csend` of the
//! other method, also without arguments (its own receiver is anything,
//! including none). The offense runs from the inner call's selector to the
//! end of the outer send, the message quotes that source, and the
//! correction replaces it with `strip`. Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode (`&.` only changes the flag).
//! * Parser's arguments include a block-pass: a `&blk` (Prism's
//!   BlockArgumentNode in `block`) means the call has an argument, so it does
//!   not match (`util::has_parser_args`).
//! * A literal block wraps the send in Parser: on the outer call the send
//!   still matches, and its range ends before the block
//!   (`util::send_range`); on the inner call the receiver is then a `block`
//!   node, not a `call`, so nothing matches.
//! * `recv.rstrip.lstrip += 1` / `||=` / `&&=` is
//!   `(op_asgn (send (send recv :rstrip) :lstrip) ...)` in Parser, and that
//!   send is visited by `on_send` too: Prism's
//!   `Call{Operator,Or,And}WriteNode` with `read_name` `lstrip`, whose send
//!   ends at the `message_loc` (an upstream quirk reproduced: the
//!   correction gives `recv.strip += 1`).
//! * Attribute writes (`recv.rstrip.lstrip = x`, multiple-assignment and
//!   `rescue =>` targets) are sends of `lstrip=`, outside
//!   `RESTRICT_ON_SEND`.
//! * The message is `Range#source`: CRLF reads as LF (`SourceFile::text`).

use super::nodes::Kind;
use super::util::{has_parser_args, literal_block, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Style/Strip";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Strip),
    notes: "0 diffs: spec corpus, real repos (own and default config), edge cases (op-assign sends, blocks, block-pass, CRLF); -a/-A autocorrect. No options.",
};

pub struct Strip;

pub struct Cfg;

impl super::NativeCop for Strip {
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
                    node.message_loc().map(|m| m.end() as usize),
                );
            } else if let Some(node) = node.as_call_or_write_node() {
                w.on_op_asgn(
                    node.read_name().as_slice(),
                    node.receiver(),
                    node.message_loc().map(|m| m.end() as usize),
                );
            } else if let Some(node) = node.as_call_and_write_node() {
                w.on_op_asgn(
                    node.read_name().as_slice(),
                    node.receiver(),
                    node.message_loc().map(|m| m.end() as usize),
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

/// The other method of the pair, for an outer send named `name`.
fn counterpart(name: &[u8]) -> Option<&'static [u8]> {
    match name {
        b"lstrip" => Some(b"rstrip"),
        b"rstrip" => Some(b"lstrip"),
        _ => None,
    }
}

impl Walker<'_, '_> {
    /// `lstrip_rstrip` on an argument-less send named `name` with receiver
    /// `receiver`, whose Parser source range ends at `end`.
    fn check(&mut self, name: &[u8], receiver: Option<Node<'_>>, end: usize) {
        let Some(inner_name) = counterpart(name) else {
            return;
        };
        let Some(inner) = receiver.as_ref().and_then(|r| r.as_call_node()) else {
            return;
        };
        if inner.name().as_slice() != inner_name
            || has_parser_args(&inner)
            || literal_block(&inner).is_some()
        {
            return;
        }
        let Some(selector) = inner.message_loc() else {
            return;
        };
        let begin = selector.start() as usize;
        let message = format!(
            "Use `strip` instead of `{}`.",
            self.file.source.text(begin, end)
        );
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: b"strip".to_vec(),
                replacement_json: None,
            }]),
        ));
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if has_parser_args(call) {
            return;
        }
        let (_, end) = send_range(call);
        self.check(call.name().as_slice(), call.receiver(), end);
    }

    /// The `send` inside an `op_asgn`/`or_asgn`/`and_asgn` of an attribute.
    fn on_op_asgn(&mut self, name: &[u8], receiver: Option<Node<'_>>, message_end: Option<usize>) {
        if let Some(end) = message_end {
            self.check(name, receiver, end);
        }
    }
}
