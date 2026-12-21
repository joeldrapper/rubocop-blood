//! `Style/NumberedParametersLimit`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `numblock` (`on_numblock`):
//! it counts the distinct `lvar` descendants whose source is `_1`..`_9`
//! (`numbered_parameter_nodes(node).uniq.count`; `AST::Node` equality is
//! structural, so equal names count once) and reports the whole `numblock`
//! when that count exceeds `Max` (capped at 9).
//!
//! How that maps onto Prism:
//!
//! * A `numblock` is a `BlockNode` whose parameters are a
//!   `NumberedParametersNode`, owned by a `CallNode` (`send`/`csend`), a
//!   `SuperNode` (`super`) or a `ForwardingSuperNode` (`zsuper`), or a
//!   `LambdaNode` with such parameters (`(numblock (lambda) ...)`). The
//!   `numblock`'s range is the owner's location (the owner's location
//!   encloses its block in Prism, as the `numblock` encloses its `send` in
//!   Parser); a lambda's is the `LambdaNode`'s.
//! * Its descendants include the `send`'s receiver and arguments, so the
//!   whole owner is walked. The `lvar`s are `LocalVariableReadNode`s (also
//!   below a `PinnedVariableNode`, Parser's `(pin (lvar ...))`).
//!
//! The corrector block (`self.max = param_count`) leaves the corrector
//! empty, so the offense is not correctable; it only feeds `exclude_limit
//! 'Max'` for `--auto-gen-config`, which the runner does not support
//! natively.

use super::nodes::{Id, Kind, NodeIndex};
use crate::config::value::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, Node};

pub const COP_NAME: &str = "Style/NumberedParametersLimit";

/// `DEFAULT_MAX_VALUE`.
const DEFAULT_MAX_VALUE: i64 = 1;

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NumberedParametersLimit),
    notes: "zero diffs: spec corpus, real-world corpus (default config and Max 0/2/9), \
            edge cases (lambdas, super/zsuper, &., pins, nesting, CRLF, BOM, multibyte) \
            with Max -1/0/2/3/9/20, parser_whitequark, TargetRubyVersion 2.6/2.7/3.4; \
            non-Integer Max goes to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NumberedParametersLimit;

struct Configured {
    /// `max_count`: `[cop_config.fetch('Max', DEFAULT_MAX_VALUE), 9].min`.
    max_count: i64,
}

impl super::NativeCop for NumberedParametersLimit {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `max_count`. Anything but an Integer (nil, a Float, a String)
        // compares or formats differently upstream (or raises); leave it to
        // the bridge.
        let max = match cop_config.get("Max") {
            None => DEFAULT_MAX_VALUE,
            Some(Value::Int(i)) => *i,
            Some(other) => return Err(format!("unsupported Max {}", other.inspect())),
        };
        Ok(Box::new(Configured {
            // Ruby does not allow more than 9 numbered parameters.
            max_count: max.min(9),
        }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            max_count: self.max_count,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::SuperNode,
            Kind::ForwardingSuperNode,
            Kind::LambdaNode,
        ]) {
            let node = nodes.node(id);
            let numblock = if let Some(n) = node.as_call_node() {
                is_numblock(n.block())
            } else if let Some(n) = node.as_super_node() {
                is_numblock(n.block())
            } else if let Some(n) = node.as_forwarding_super_node() {
                is_numblock(n.block().map(|b| b.as_node()))
            } else if let Some(n) = node.as_lambda_node() {
                n.parameters()
                    .is_some_and(|p| p.as_numbered_parameters_node().is_some())
            } else {
                false
            };
            if numblock {
                v.on_numblock(node, numbered_parameter_names(nodes, id));
            }
        }
        v.offenses
    }
}

struct Checker {
    max_count: i64,
    offenses: Vec<Offense>,
}

/// Whether a block is a Parser `numblock`.
fn is_numblock(block: Option<Node<'_>>) -> bool {
    block
        .as_ref()
        .and_then(Node::as_block_node)
        .is_some_and(|b: BlockNode<'_>| {
            b.parameters()
                .is_some_and(|p| p.as_numbered_parameters_node().is_some())
        })
}

impl Checker {
    /// `on_numblock`, for the `numblock` spanning `node`.
    /// `names`: [`numbered_parameter_names`] of `node`.
    fn on_numblock(&mut self, node: &Node<'_>, names: u16) {
        // `numbered_parameter_nodes(node).uniq.count`.
        let param_count = i64::from(names.count_ones());
        if param_count <= self.max_count {
            return;
        }

        let parameter = if self.max_count > 1 {
            "parameters"
        } else {
            "parameter"
        };
        let message = format!(
            "Avoid using more than {} numbered {parameter}; {param_count} detected.",
            self.max_count
        );
        let loc = node.location();
        // Each `numblock` has its own range, so `add_offense` never drops one.
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }
}

/// `numbered_parameter_nodes`: the `lvar` descendants whose source matches
/// `NUMBERED_PARAMETER_PATTERN` (`/\A_[1-9]\z/`), as a bit set of their
/// digits (`uniq`).
fn numbered_parameter_names(nodes: &NodeIndex<'_>, id: Id) -> u16 {
    let range = nodes.subtree(id);
    let lvars = nodes.ids_of(Kind::LocalVariableReadNode);
    let from = lvars.partition_point(|&l| l < range.start);
    let mut names = 0u16;
    for &l in lvars[from..].iter().take_while(|&&l| l < range.end) {
        if let [b'_', d @ b'1'..=b'9'] = nodes.node(l).location().as_slice() {
            names |= 1 << (d - b'0');
        }
    }
    names
}
