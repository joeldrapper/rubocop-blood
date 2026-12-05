//! `Metrics/CollectionLiteralLength`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports, when its entry count is
//! `>= cop_config.fetch('Max', Float::INFINITY)`:
//!
//! * `on_array` / `on_hash`: every Parser `array` and `hash` node, counting
//!   its children. Parser's `array` is Prism's `ArrayNode` (literals,
//!   `%w`/`%i`, the implicit arrays of `a = 1, 2`, `a, b = *c`, `x.y = 1, 2`)
//!   plus the exception list of a `rescue` clause (`rescue A, B`, `rescue *E`;
//!   Prism's `RescueNode#exceptions`, ranging from the first exception to
//!   the last). Parser's `hash` is `HashNode` and `KeywordHashNode` (keyword
//!   arguments, `foo(**h)`); patterns are `array_pattern`/`hash_pattern`.
//! * `on_send` of `[]` whose receiver is `(const {cbase nil?} :Set)`,
//!   counting its arguments (a block pass included), not `csend`. Besides
//!   `CallNode`, Parser has that `send` inside `op_asgn`/`or_asgn`/`and_asgn`
//!   (`Set[1] += 2`, Prism's `Index*WriteNode`, and `Set.[] ||= 1`, a
//!   `Call*WriteNode` reading `[]`). The range is the send's, without a
//!   literal block.
//!
//! `Max` that is not a number makes upstream's comparison raise: such
//! configurations go to the bridge. `LengthThreshold` is obsolete (a
//! warning) and ignored, as upstream ignores it.

use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{ArgumentsNode, BlockArgumentNode, Location, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Metrics/CollectionLiteralLength";
const MSG: &str = "Avoid hard coding large quantities of data in code. Prefer reading the data from an external source.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CollectionLiteralLength),
    notes: "0 diffs vs 1.92.3: spec corpus (6) and full spec-suite difftest --only (8); 5 repos own+default \
            config (8); default repos + edge files at Max 0/1/2 x Ruby 2.7/3.4, Max 0 parser_prism, \
            Max 0/1/2/3/250/1.5/-1/.inf/nil/\"3\" (bridged), LengthThreshold 1 and 0+Max 2 (ignored); \
            edge shapes: rescue lists, implicit/splat arrays, keyword hashes, anonymous forwarding, \
            patterns, Set[]/::Set[] incl. op-assign, csend/[]= and Hash[]/Array[] not counted",
};

pub struct CollectionLiteralLength;

pub struct Cfg {
    /// `Max`; `None` when absent (`Float::INFINITY`).
    max: Option<f64>,
}

impl super::NativeCop for CollectionLiteralLength {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let max = match cop_config.get("Max") {
            None => None,
            Some(Value::Int(i)) => Some(*i as f64),
            Some(Value::Float(f)) => Some(*f),
            Some(other) => return Err(format!("unsupported Max {other:?}")),
        };
        Ok(Box::new(Cfg { max }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let Some(max) = self.max else {
            return vec![];
        };
        let mut c = Checker {
            max,
            seen: HashSet::new(),
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

struct Checker {
    max: f64,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker {
    fn check(&mut self, count: usize, begin: usize, end: usize) {
        // Ruby's `Integer >= Float` (NaN compares false here too).
        if (count as f64) >= self.max && self.seen.insert((begin, end)) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Refactor,
                MSG.into(),
                begin,
                end,
                None,
            ));
        }
    }

    fn check_loc(&mut self, count: usize, loc: Location<'_>) {
        self.check(count, loc.start() as usize, loc.end() as usize);
    }

    /// `on_send` of `[]` on `Set`/`::Set`: `begin` is the receiver's start,
    /// `end` the send's end (Parser's range excludes a literal block).
    fn check_set_index(
        &mut self,
        receiver: Option<Node<'_>>,
        safe_navigation: bool,
        arguments: Option<ArgumentsNode<'_>>,
        block_arg: Option<BlockArgumentNode<'_>>,
        end: usize,
    ) {
        if safe_navigation {
            return;
        }
        let Some(receiver) = receiver else {
            return;
        };
        if !is_set_const(&receiver) {
            return;
        }
        let count = arguments.map_or(0, |a| a.arguments().len()) + usize::from(block_arg.is_some());
        self.check(count, receiver.location().start() as usize, end);
    }
}

/// `(const {cbase nil?} :Set)`.
fn is_set_const(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return c.name().as_slice() == b"Set";
    }
    if let Some(p) = node.as_constant_path_node() {
        return p.parent().is_none() && p.name().is_some_and(|n| n.as_slice() == b"Set");
    }
    false
}

/// The end of a call without its literal block: the latest of its closing
/// bracket/parenthesis, last argument, block pass and selector.
fn call_end(node: &ruby_prism::CallNode<'_>) -> usize {
    let mut end = node
        .receiver()
        .map_or(node.location().start() as usize, |r| {
            r.location().end() as usize
        });
    if let Some(m) = node.message_loc() {
        end = end.max(m.end() as usize);
    }
    if let Some(a) = node.arguments() {
        end = end.max(a.location().end() as usize);
    }
    if let Some(b) = node.block()
        && b.as_block_argument_node().is_some()
    {
        end = end.max(b.location().end() as usize);
    }
    if let Some(c) = node.closing_loc() {
        end = end.max(c.end() as usize);
    }
    end
}

macro_rules! call_write {
    ($visit:ident, $walk:ident, $ty:ident) => {
        fn $visit(&mut self, node: &ruby_prism::$ty<'pr>) {
            if node.read_name().as_slice() == b"[]"
                && let Some(m) = node.message_loc()
            {
                self.check_set_index(
                    node.receiver(),
                    node.is_safe_navigation(),
                    None,
                    None,
                    m.end() as usize,
                );
            }
            ruby_prism::$walk(self, node);
        }
    };
}

macro_rules! index_write {
    ($visit:ident, $walk:ident, $ty:ident) => {
        fn $visit(&mut self, node: &ruby_prism::$ty<'pr>) {
            self.check_set_index(
                node.receiver(),
                node.is_safe_navigation(),
                node.arguments(),
                node.block(),
                node.closing_loc().end() as usize,
            );
            ruby_prism::$walk(self, node);
        }
    };
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        self.check_loc(node.elements().len(), node.location());
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
        self.check_loc(node.elements().len(), node.location());
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.check_loc(node.elements().len(), node.location());
        ruby_prism::visit_keyword_hash_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let exceptions = node.exceptions();
        let mut iter = exceptions.iter();
        if let Some(first) = iter.next() {
            let begin = first.location().start() as usize;
            let end = iter.last().unwrap_or(first).location().end() as usize;
            self.check(exceptions.len(), begin, end);
        }
        ruby_prism::visit_rescue_node(self, node);
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        if node.name().as_slice() == b"[]" {
            let block_arg = node.block().and_then(|b| b.as_block_argument_node());
            self.check_set_index(
                node.receiver(),
                node.is_safe_navigation(),
                node.arguments(),
                block_arg,
                call_end(node),
            );
        }
        ruby_prism::visit_call_node(self, node);
    }

    index_write!(
        visit_index_operator_write_node,
        visit_index_operator_write_node,
        IndexOperatorWriteNode
    );
    index_write!(
        visit_index_or_write_node,
        visit_index_or_write_node,
        IndexOrWriteNode
    );
    index_write!(
        visit_index_and_write_node,
        visit_index_and_write_node,
        IndexAndWriteNode
    );
    call_write!(
        visit_call_operator_write_node,
        visit_call_operator_write_node,
        CallOperatorWriteNode
    );
    call_write!(
        visit_call_or_write_node,
        visit_call_or_write_node,
        CallOrWriteNode
    );
    call_write!(
        visit_call_and_write_node,
        visit_call_and_write_node,
        CallAndWriteNode
    );
}
