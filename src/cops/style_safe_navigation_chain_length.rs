//! `Style/SafeNavigationChainLength`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), `on_csend`: collects the node's consecutive
//! `csend` ancestors (stopping at the first ancestor that is not a `csend`)
//! and, when there are at least `Max` of them, adds an offense on the last
//! (outermost) one. `Base#add_offense` drops repeats at one range, so this
//! is one offense per outermost `csend` of a "component" (csends linked by
//! direct Parser parent/child edges) whose height is at least `Max`.
//!
//! Parser `csend` nodes in Prism: a safe-navigation `CallNode` (its range
//! without a literal block, which Parser wraps around it in a `block` node),
//! and the safe-navigation targets of `CallOperatorWriteNode`,
//! `CallOrWriteNode`, `CallAndWriteNode` (`op_asgn`/`or_asgn`/`and_asgn`
//! targets) and `CallTargetNode` (`rescue => a&.b`, `for a&.b in x`), whose
//! range runs from the receiver to the method name. A `csend`'s Parser
//! children that can be `csend`s are its receiver and (for calls) its
//! positional arguments; a call with a literal block is a `block`, keyword
//! arguments are a `hash`, `*x`/`&x` are `splat`/`block_pass`, `(x)` is a
//! `begin`, so none of those continue a chain.
//!
//! `Max` is `cop_config['Max'] || 2`; a `Max` below 1 makes upstream call
//! `add_offense(nil)` (and a non-integer breaks `format('%d')`), so those
//! configurations go to the bridge.

use super::nodes::{Kind, NodeIndex};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/SafeNavigationChainLength";
pub const COP: super::Cop = super::Cop {
    native: Some(&SafeNavigationChainLength),
    status: super::Status::Verified,
    notes: "0 diffs (verified against 1.92.3): spec corpus (26 offenses), 5 repos src+default at default Max and at Max 1, \
            edge cases (op-asgn/rescue/for targets, attribute writes, args, blocks, numblock/itblock, block-pass, splat, parens) \
            at Max 1/2/3/nil/false under Ruby 2.7 and 3.4; Max 0, 2.5, '2' go to the bridge; no autocorrect upstream",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SafeNavigationChainLength;

impl super::NativeCop for SafeNavigationChainLength {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        let max = match cop_config.get("Max") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => 2,
            Some(Value::Int(i)) if *i >= 1 => *i,
            Some(v) => return Err(format!("unsupported Max: {v:?}")),
        };
        Ok(Box::new(Configured { max }))
    }
}

struct Configured {
    max: i64,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.nodes(), self.max)
    }
}

/// The offenses for a parsed file with the given `Max` (at least 1).
pub fn check(nodes: &NodeIndex<'_>, max: i64) -> Vec<Offense> {
    let mut checker = Checker {
        max,
        children: HashSet::new(),
        seen: HashSet::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        Kind::CallNode,
        Kind::CallOperatorWriteNode,
        Kind::CallOrWriteNode,
        Kind::CallAndWriteNode,
        Kind::CallTargetNode,
    ]) {
        checker.on_node(nodes.node(id));
    }
    checker.offenses
}

struct Checker {
    max: i64,
    /// Ranges of `csend`s whose Parser parent is a `csend`: not outermost.
    children: HashSet<(usize, usize)>,
    /// Offense ranges already reported.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A node that is a Parser `csend` as a child of another node: a
/// safe-navigation call without a literal block.
fn child_csend<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if !call.is_safe_navigation() || super::util::literal_block(&call).is_some() {
        return None;
    }
    Some(call)
}

fn key(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// The `csend` children of a call: receiver and positional arguments.
fn call_children<'pr>(call: &CallNode<'pr>) -> Vec<CallNode<'pr>> {
    let mut out = vec![];
    if let Some(c) = call.receiver().as_ref().and_then(child_csend) {
        out.push(c);
    }
    if let Some(args) = call.arguments() {
        for a in args.arguments().iter() {
            if let Some(c) = child_csend(&a) {
                out.push(c);
            }
        }
    }
    out
}

/// Number of `csend` levels below this call (0 for none).
fn call_height(call: &CallNode<'_>) -> i64 {
    call_children(call)
        .iter()
        .map(|c| 1 + call_height(c))
        .max()
        .unwrap_or(0)
}

impl Checker {
    /// An outermost `csend` (unless marked as a child) with Parser range
    /// `range` and `csend` children `kids`.
    fn top(&mut self, own: (usize, usize), range: (usize, usize), kids: Vec<CallNode<'_>>) {
        for k in &kids {
            self.children.insert(key(&k.as_node()));
        }
        if self.children.contains(&own) {
            return;
        }
        let height = kids.iter().map(|c| 1 + call_height(c)).max().unwrap_or(0);
        if height < self.max || !self.seen.insert(range) {
            return;
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            format!(
                "Avoid safe navigation chains longer than {} calls.",
                self.max
            ),
            range.0,
            range.1,
            None,
        ));
    }

    /// A write/target node's `csend`: receiver through method name.
    fn target(
        &mut self,
        node: Node<'_>,
        receiver: Option<Node<'_>>,
        message_end: Option<usize>,
        safe: bool,
    ) {
        if !safe {
            return;
        }
        let own = key(&node);
        let end = message_end.unwrap_or(own.1);
        let kids = receiver
            .as_ref()
            .and_then(child_csend)
            .into_iter()
            .collect();
        self.top(own, (own.0, end), kids);
    }
}

impl Checker {
    fn on_node(&mut self, n: &Node<'_>) {
        if let Some(node) = n.as_call_node() {
            if node.is_safe_navigation() {
                let own = key(&node.as_node());
                let range = super::util::send_range(&node);
                self.top(own, range, call_children(&node));
            }
        } else if let Some(node) = n.as_call_operator_write_node() {
            self.target(
                node.as_node(),
                node.receiver(),
                node.message_loc().map(|m| m.end() as usize),
                node.is_safe_navigation(),
            );
        } else if let Some(node) = n.as_call_or_write_node() {
            self.target(
                node.as_node(),
                node.receiver(),
                node.message_loc().map(|m| m.end() as usize),
                node.is_safe_navigation(),
            );
        } else if let Some(node) = n.as_call_and_write_node() {
            self.target(
                node.as_node(),
                node.receiver(),
                node.message_loc().map(|m| m.end() as usize),
                node.is_safe_navigation(),
            );
        } else if let Some(node) = n.as_call_target_node() {
            self.target(
                node.as_node(),
                Some(node.receiver()),
                Some(node.message_loc().end() as usize),
                node.is_safe_navigation(),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    fn offenses(src: &str, max: i64) -> Vec<(usize, usize)> {
        let parse = ruby_prism::parse(src.as_bytes());
        let nodes = super::NodeIndex::build(&parse.node());
        let mut v: Vec<_> = super::check(&nodes, max)
            .iter()
            .map(|o| (o.begin, o.end))
            .collect();
        v.sort();
        v
    }

    #[test]
    fn chains() {
        assert_eq!(offenses("x&.foo&.bar&.baz\n", 2), vec![(0, 16)]);
        assert_eq!(offenses("x&.foo&.bar\n", 2), vec![]);
        assert_eq!(offenses("x&.foo&.bar\n", 1), vec![(0, 11)]);
        assert_eq!(offenses("x.foo&.bar&.baz&.zoo.nil?\n", 2), vec![(0, 20)]);
        assert_eq!(offenses("x&.foo&.bar&.baz { }\n", 2), vec![(0, 16)]);
        assert_eq!(offenses("x&.foo { }&.bar&.baz\n", 2), vec![]);
        assert_eq!(offenses("a&.b(c&.d&.e)\n", 2), vec![(0, 13)]);
        assert_eq!(offenses("x&.y&.z += 1\n", 1), vec![(0, 7)]);
        assert_eq!(offenses("(x&.y)&.z\n", 1), vec![]);
    }
}
