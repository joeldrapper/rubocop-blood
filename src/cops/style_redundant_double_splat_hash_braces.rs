//! `Style/RedundantDoubleSplatHashBraces`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `hash` with pairs, none of
//! them `=>`, whose parent is a `call` or `kwsplat` that is `mergeable?`
//! (a call named `merge`/`merge!` whose parent is mergeable, or any
//! non-call), that has a `kwsplat` ancestor, is braced, and whose nearest
//! `kwsplat` does not hold a block or a call chain rooted at a non-hash.
//! The offense is the `kwsplat`. Parser-vs-Prism mapping:
//!
//! * The Parser parent of a node is found on a stack of Prism ancestors:
//!   an `ArgumentsNode` is skipped; a `CallNode` is a `send`/`csend`
//!   (except the `=~` call of a `MatchWriteNode`, which Parser folds into
//!   `match_with_lvasgn`); a call with a literal block has the `block` as
//!   its parent, a non-call. The receiver of `Call*WriteNode` hangs off a
//!   Parser `send` named `read_name` under the `op_asgn` (so it counts as
//!   a call, and `merge ||= ...` is a mergeable descendant); the receiver
//!   and arguments of `Index*WriteNode`, `CallTargetNode` and
//!   `IndexTargetNode` hang off a non-merge `send`.
//! * `Node#receiver` is `{(send $_ ...) (any_block (call $_ ...) ...)}`:
//!   a lambda (`(block (send nil :lambda) ...)`) or a `super` with a block
//!   has none, and every other node has none.
//! * `each_descendant(:call)` is Prism's pre-order; a merge's Parser
//!   arguments end with its block-pass, and its range excludes a literal
//!   block (`send_range`).
//! * A receiverless `merge` as the last mergeable descendant has no
//!   `loc.dot`: the corrector block raises `NoMethodError`, reproduced as a
//!   cop error (the offense is dropped but its location stays taken).

use super::nodes::Kind;
use super::util::{column, line0, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{AssocSplatNode, CallNode, HashNode, Node, Visit};
use std::borrow::Borrow;
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/RedundantDoubleSplatHashBraces";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantDoubleSplatHashBraces),
    notes: "0 diffs: spec corpus (15), 5 default repos + src (17), Enabled: true variant, \
            edge files (merge/merge! chains, &., heredocs, comments, CRLF/BOM/tabs, Ruby 2.7/3.4); \
            -a/-A 0 diffs incl. discourse; receiverless `merge` NoMethodError reproduced",
};

const MSG: &str = "Remove the redundant double splat and braces, use keyword arguments directly.";

pub struct RedundantDoubleSplatHashBraces;

pub struct Cfg;

impl super::NativeCop for RedundantDoubleSplatHashBraces {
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
        let nodes = file.nodes();
        let mut w = Walker {
            file,
            stack: vec![],
            seen: HashSet::new(),
            offenses: vec![],
        };
        for (id, node) in nodes.of(Kind::HashNode) {
            // The old walk's stack: the ancestors (and the node) that
            // ruby-prism's visitor entered through `visit_branch_node_enter`.
            w.stack.clear();
            w.stack.extend(
                nodes
                    .ancestors(id)
                    .filter(|&a| nodes.entered(a))
                    .map(|a| nodes.node(a)),
            );
            w.stack.reverse();
            if nodes.entered(id) {
                w.stack.push(node);
            }
            w.on_hash(&node.as_hash_node().expect("a HashNode"));
        }
        w.offenses
    }
}

fn is_merge(name: &[u8]) -> bool {
    name == b"merge" || name == b"merge!"
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start() && la.end() == lb.end()
}

/// The Parser parent of a node, as far as this cop looks at it.
enum Parent {
    /// A `send`/`csend`: the Prism `CallNode` at this stack index.
    Call(usize),
    /// A Parser `send` with no Prism node of its own (op-assign readers,
    /// index and target sends): whether it is named `merge`/`merge!`.
    Synth(bool),
    Kwsplat,
    Other,
}

/// The Parser parent of `stack[i]` (never a call with a literal block,
/// whose parent is the `block`).
fn parser_parent<'pr, N: Borrow<Node<'pr>>>(stack: &[N], i: usize) -> Parent {
    let child = stack[i].borrow();
    if i == 0 {
        return Parent::Other;
    }
    let mut j = i - 1;
    if stack[j].borrow().as_arguments_node().is_some() {
        if j == 0 {
            return Parent::Other;
        }
        j -= 1;
    }
    let p = stack[j].borrow();
    let is_recv = |r: Option<Node<'_>>| r.is_some_and(|r| same(&r, child));
    if p.as_call_node().is_some() {
        if j > 0 && stack[j - 1].borrow().as_match_write_node().is_some() {
            return Parent::Other;
        }
        return Parent::Call(j);
    }
    if p.as_assoc_splat_node().is_some() {
        return Parent::Kwsplat;
    }
    if let Some(n) = p.as_call_operator_write_node() {
        return if is_recv(n.receiver()) {
            Parent::Synth(is_merge(n.read_name().as_slice()))
        } else {
            Parent::Other
        };
    }
    if let Some(n) = p.as_call_or_write_node() {
        return if is_recv(n.receiver()) {
            Parent::Synth(is_merge(n.read_name().as_slice()))
        } else {
            Parent::Other
        };
    }
    if let Some(n) = p.as_call_and_write_node() {
        return if is_recv(n.receiver()) {
            Parent::Synth(is_merge(n.read_name().as_slice()))
        } else {
            Parent::Other
        };
    }
    let value = if let Some(n) = p.as_index_operator_write_node() {
        Some(n.value())
    } else if let Some(n) = p.as_index_or_write_node() {
        Some(n.value())
    } else if let Some(n) = p.as_index_and_write_node() {
        Some(n.value())
    } else if p.as_index_target_node().is_some() || p.as_call_target_node().is_some() {
        return Parent::Synth(false);
    } else {
        return Parent::Other;
    };
    if value.is_some_and(|v| same(&v, child)) {
        Parent::Other
    } else {
        Parent::Synth(false)
    }
}

fn has_literal_block(call: &CallNode<'_>) -> bool {
    call.block().is_some_and(|b| b.as_block_node().is_some())
}

/// `mergeable?` for the Parser `send` of the `CallNode` at `stack[i]`.
fn mergeable_call<'pr, N: Borrow<Node<'pr>>>(stack: &[N], i: usize) -> bool {
    let call = stack[i].borrow().as_call_node().expect("a call");
    if !is_merge(call.name().as_slice()) {
        return false;
    }
    if has_literal_block(&call) {
        return true;
    }
    match parser_parent(stack, i) {
        Parent::Call(j) => mergeable_call(stack, j),
        Parent::Synth(merge) => merge,
        Parent::Kwsplat | Parent::Other => true,
    }
}

/// A Parser node, for `Node#receiver`.
enum PNode<'pr> {
    Send(CallNode<'pr>),
    /// An `any_block`, with its call when that is a `send`/`csend`.
    Block(Option<CallNode<'pr>>),
    Other(Node<'pr>),
}

fn pnode(node: Node<'_>) -> PNode<'_> {
    if let Some(c) = node.as_call_node() {
        if has_literal_block(&c) {
            PNode::Block(Some(c))
        } else {
            PNode::Send(c)
        }
    } else if node.as_lambda_node().is_some() {
        // `(block (send nil :lambda) ...)`: the send has no receiver.
        PNode::Block(None)
    } else if node
        .as_super_node()
        .is_some_and(|s| s.block().is_some_and(|b| b.as_block_node().is_some()))
        || node
            .as_forwarding_super_node()
            .is_some_and(|s| s.block().is_some())
    {
        PNode::Block(None)
    } else {
        PNode::Other(node)
    }
}

fn receiver<'pr>(node: &PNode<'pr>) -> Option<PNode<'pr>> {
    match node {
        PNode::Send(c) | PNode::Block(Some(c)) => c.receiver().map(pnode),
        PNode::Block(None) | PNode::Other(_) => None,
    }
}

fn root_receiver<'pr>(node: &PNode<'pr>) -> Option<PNode<'pr>> {
    let r = receiver(node)?;
    if receiver(&r).is_some() {
        root_receiver(&r)
    } else {
        Some(r)
    }
}

/// `allowed_double_splat_receiver?`.
fn allowed_double_splat_receiver(kwsplat: &AssocSplatNode<'_>) -> bool {
    let Some(first) = kwsplat.value() else {
        return false;
    };
    match pnode(first) {
        PNode::Block(_) => true,
        call @ PNode::Send(_) => !matches!(
            root_receiver(&call),
            Some(PNode::Other(n)) if n.as_hash_node().is_some() || n.as_keyword_hash_node().is_some()
        ),
        PNode::Other(_) => false,
    }
}

/// A mergeable Parser `send` under the `kwsplat`.
struct Merge {
    /// `loc.dot.begin_pos`.
    dot: Option<usize>,
    /// `source_range.end_pos`.
    end: usize,
    /// `convert_to_new_arguments`.
    args: Vec<String>,
}

/// `kwsplat.each_descendant(:call).select { mergeable? }`, in order.
struct MergeCollector<'a, 'pr> {
    src: &'a crate::source::SourceFile,
    stack: Vec<Node<'pr>>,
    merges: Vec<Merge>,
}

impl MergeCollector<'_, '_> {
    fn text(&self, node: &Node<'_>) -> String {
        let l = node.location();
        self.src
            .text(l.start() as usize, l.end() as usize)
            .into_owned()
    }

    fn argument(&self, arg: &Node<'_>) -> String {
        if let Some(h) = arg.as_hash_node() {
            // `hash_argument_source`: the pairs only.
            h.elements()
                .iter()
                .filter(|e| e.as_assoc_node().is_some())
                .map(|e| self.text(&e))
                .collect::<Vec<_>>()
                .join(", ")
        } else if arg.as_keyword_hash_node().is_some() {
            self.text(arg)
        } else {
            format!("**{}", self.text(arg))
        }
    }

    fn synth(&mut self, name: &[u8], dot: Option<ruby_prism::Location<'_>>, end: usize) {
        if is_merge(name) {
            self.merges.push(Merge {
                dot: dot.map(|d| d.start() as usize),
                end,
                args: vec![],
            });
        }
    }
}

impl<'pr> Visit<'pr> for MergeCollector<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let top = self.stack.len() - 1;
        if self.stack.len() > 1 && mergeable_call(&self.stack, top) {
            let mut args: Vec<String> = node
                .arguments()
                .map(|a| a.arguments().iter().map(|x| self.argument(&x)).collect())
                .unwrap_or_default();
            if let Some(b) = node
                .block()
                .filter(|b| b.as_block_argument_node().is_some())
            {
                args.push(self.argument(&b));
            }
            self.merges.push(Merge {
                dot: node.call_operator_loc().map(|d| d.start() as usize),
                end: send_range(node).1,
                args,
            });
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        let end = node.message_loc().map_or(0, |m| m.end() as usize);
        self.synth(node.read_name().as_slice(), node.call_operator_loc(), end);
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        let end = node.message_loc().map_or(0, |m| m.end() as usize);
        self.synth(node.read_name().as_slice(), node.call_operator_loc(), end);
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        let end = node.message_loc().map_or(0, |m| m.end() as usize);
        self.synth(node.read_name().as_slice(), node.call_operator_loc(), end);
        ruby_prism::visit_call_and_write_node(self, node);
    }
}

struct Walker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    stack: Vec<&'a Node<'pr>>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn on_hash(&mut self, hash: &HashNode<'pr>) {
        let elements: Vec<Node<'pr>> = hash.elements().iter().collect();
        let pairs: Vec<_> = elements.iter().filter_map(|e| e.as_assoc_node()).collect();
        if pairs.is_empty() || pairs.iter().any(|p| p.operator_loc().is_some()) {
            return;
        }
        let top = self.stack.len() - 1;
        let ok = match parser_parent(&self.stack, top) {
            Parent::Call(j) => mergeable_call(&self.stack, j),
            Parent::Synth(merge) => merge,
            Parent::Kwsplat => true,
            Parent::Other => false,
        };
        if !ok {
            return;
        }
        let Some(kwsplat) = self.stack[..top]
            .iter()
            .rev()
            .find_map(|n| n.as_assoc_splat_node())
        else {
            return;
        };
        if allowed_double_splat_receiver(&kwsplat) {
            return;
        }
        let loc = kwsplat.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let corrector = if self.file.enabled_lines(COP_NAME, begin, end) {
            match self.autocorrect(hash, &elements, &kwsplat) {
                Ok(c) => Some(c),
                Err(()) => return,
            }
        } else {
            None
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector,
            ..Default::default()
        });
    }

    /// The corrector block; `Err` when it raises (recorded as a cop error).
    fn autocorrect(
        &self,
        hash: &HashNode<'pr>,
        elements: &[Node<'pr>],
        kwsplat: &AssocSplatNode<'pr>,
    ) -> Result<Corrector, ()> {
        let src = self.file.source;
        let mut c = Corrector::new(src.raw.len());
        let op = kwsplat.operator_loc();
        let open = hash.opening_loc().start() as usize;
        let close = hash.closing_loc().end() as usize;
        let first = elements[0].location().start() as usize;
        let last = elements[elements.len() - 1].location().end() as usize;
        let mut res = c.remove(op.start() as usize, op.end() as usize);
        res = res.and_then(|_| c.remove(open, first));
        res = res.and_then(|_| c.remove(last, close));

        let mut collector = MergeCollector {
            src,
            stack: vec![],
            merges: vec![],
        };
        collector.visit(&kwsplat.as_node());
        let merges = collector.merges;
        if let (Some(first_m), Some(last_m)) = (merges.first(), merges.last()) {
            let Some(dot) = last_m.dot else {
                let hb = hash.location().start() as usize;
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line0(src, hb) as u64 + 1),
                    column: Some(column(src, hb) as u64),
                    class: "NoMethodError".into(),
                    message: "undefined method `begin' for nil".into(),
                });
                return Err(());
            };
            let mut new_source = String::new();
            for m in merges.iter().rev() {
                new_source.push_str(", ");
                new_source.push_str(&m.args.join(", "));
            }
            let (b, e) = (dot.min(first_m.end), dot.max(first_m.end));
            res = res.and_then(|_| c.replace(b, e, new_source));
        }
        if res.is_err() {
            let hb = hash.location().start() as usize;
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line0(src, hb) as u64 + 1),
                column: Some(column(src, hb) as u64),
                class: "Parser::ClobberingError".into(),
                message: "Parser::Source::TreeRewriter detected clobbering".into(),
            });
            return Err(());
        }
        Ok(c)
    }
}
