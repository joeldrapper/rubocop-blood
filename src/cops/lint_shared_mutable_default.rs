//! `Lint/SharedMutableDefault`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a Parser `send` (not `csend`) of `new`
//! on `Hash`/`::Hash` whose arguments are either exactly one mutable
//! default that is not a lone `capacity:` hash, or a mutable default
//! followed by exactly a `capacity:` hash. A mutable default is an `array`,
//! a `hash`, or an argument-less `Array.new`/`Hash.new` send. There is no
//! autocorrect. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode whose `call_operator` is not `&.` (`.` and
//!   `::` both make a `send`).
//! * `(const {nil? cbase} :Hash)` = a ConstantReadNode `Hash`, or a
//!   ConstantPathNode `::Hash` (no parent).
//! * Parser's arguments include a block-pass, so `Hash.new([], &b)` has two
//!   arguments and never matches; a literal block is not an argument (the
//!   offense covers the send only: `util::send_range`).
//! * `array` = ArrayNode; `hash` = HashNode or KeywordHashNode (Parser's
//!   braceless keyword arguments are a `hash` too, so `Hash.new(foo: 1)` is
//!   flagged). A parenthesized argument is a `begin` (ParenthesesNode) and
//!   does not match.
//! * `(send (const {nil? cbase} {:Array :Hash}) :new)` = a non-`&.`
//!   CallNode `new` on `Array`/`Hash` with no arguments and no block at all
//!   (a literal block makes Parser's argument a `block` node; a block-pass
//!   is an argument).
//! * `(hash (pair (sym :capacity) _))` = a HashNode/KeywordHashNode with
//!   exactly one element, an AssocNode whose key is a SymbolNode with value
//!   `capacity` (`capacity:`, `:capacity =>`, `"capacity":`); a `kwsplat`
//!   (AssocSplatNode) or an interpolated symbol does not match.

use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/SharedMutableDefault";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SharedMutableDefault),
    notes: "0 diffs: spec corpus (8), 5 repos own + default config (4+4), edge-case probe (31); no config options, no autocorrect",
};

const MSG: &str = "Do not create a Hash with a mutable default value \
                   as the default value can accidentally be changed.";

pub struct SharedMutableDefault;

pub struct Cfg;

impl super::NativeCop for SharedMutableDefault {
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
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// `(const {nil? cbase} :<name>)`.
fn top_const(node: &Node<'_>, names: &[&[u8]]) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return names.contains(&c.name().as_slice());
    }
    if let Some(c) = node.as_constant_path_node() {
        return c.parent().is_none() && c.name().is_some_and(|n| names.contains(&n.as_slice()));
    }
    false
}

/// A Parser `send` (not `csend`) of `new` on a top-level constant in `names`.
fn new_on(call: &CallNode<'_>, names: &[&[u8]]) -> bool {
    call.name().as_slice() == b"new"
        && call
            .call_operator_loc()
            .is_none_or(|op| op.as_slice() != b"&.")
        && call.receiver().is_some_and(|r| top_const(&r, names))
}

fn is_hash(node: &Node<'_>) -> bool {
    node.as_hash_node().is_some() || node.as_keyword_hash_node().is_some()
}

/// `{array hash (send (const {nil? cbase} {:Array :Hash}) :new)}`.
fn mutable_default(node: &Node<'_>) -> bool {
    if node.as_array_node().is_some() || is_hash(node) {
        return true;
    }
    node.as_call_node().is_some_and(|c| {
        new_on(&c, &[b"Array", b"Hash"]) && c.arguments().is_none() && c.block().is_none()
    })
}

/// `(hash (pair (sym :capacity) _))`.
fn capacity_keyword_argument(node: &Node<'_>) -> bool {
    let elements = if let Some(h) = node.as_hash_node() {
        h.elements()
    } else if let Some(h) = node.as_keyword_hash_node() {
        h.elements()
    } else {
        return false;
    };
    if elements.len() != 1 {
        return false;
    }
    elements.iter().next().is_some_and(|e| {
        e.as_assoc_node().is_some_and(|pair| {
            pair.key()
                .as_symbol_node()
                .is_some_and(|s| s.unescaped() == b"capacity")
        })
    })
}

impl Walker {
    fn on_send(&mut self, call: &CallNode<'_>) {
        if !new_on(call, &[b"Hash"]) {
            return;
        }
        let mut args: Vec<Node<'_>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            args.push(b);
        }
        let matched = match args.as_slice() {
            [a] => mutable_default(a) && !capacity_keyword_argument(a),
            [a, b] => mutable_default(a) && capacity_keyword_argument(b),
            _ => false,
        };
        if matched {
            let (begin, end) = send_range(call);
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
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
