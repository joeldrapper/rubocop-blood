//! `Lint/Debugger`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send` (not `csend`): its
//! chained name (`chained_method_name`) must be one of `DebuggerMethods`, or
//! it is `require` with one `str` argument listed in `DebuggerRequires`.
//! Both options are an array (used as is) or a hash of groups (values
//! flattened; a `nil` group drops out); only strings can match. Any other
//! shape raises upstream, so `configure` returns `Err` and the bridge runs it.
//!
//! Parser shapes over Prism:
//!
//! * `send` nodes: non-safe-navigation `CallNode`s, except Parser's
//!   `match_with_lvasgn` (a `MatchWriteNode`'s call, and any binary `=~`
//!   whose receiver is a static regexp: `Builder#static_regexp_node`, below
//!   Ruby 3.3 also `/#{"a"}/`) and, under the Parser gem, a sign folded
//!   into a numeric literal (`- 1` is an `int`); plus the sends Parser
//!   builds for `a.b op= v` / `a[i] op= v` (`Call*WriteNode`,
//!   `Index*WriteNode`: `b`, `[]`) and for multiple-assignment targets
//!   (`CallTargetNode` `b=`, `IndexTargetNode` `[]=`), and the
//!   `(send nil :lambda)` every engine builds for `->` (RuboCop leaves
//!   `emit_lambda` off): `(block (send nil :lambda) args body)`, the send's
//!   range being the `->`.
//! * The chain walks receivers: a `send` gives its method name, a `const` its
//!   `const_name` and stops, a block (`CallNode` with a literal block) or a
//!   `csend` gives an empty name and goes on with the call's receiver,
//!   anything else gives an empty name and stops. `not()` is
//!   `(send (begin) :!)`: its empty `begin` receiver adds an empty segment.
//! * `assumed_usage_context?` needs the Parser parent and ancestors: a call
//!   is an ancestor of its receiver and arguments but not of its literal
//!   block's body, and a literal block is an ancestor of the call's receiver
//!   and arguments too (Parser's `block` wraps the `send`). `any_block` is a
//!   `BlockNode` or `LambdaNode`, `kwbegin` a `BeginNode` with `begin`
//!   (the `lambda_or_proc?` alternative is covered by `any_block`). Literal
//!   parents are arrays (including a rescue's exception list, which Parser
//!   wraps in one) and ranges; `pair` is an `AssocNode` (its `ImplicitNode`
//!   value is transparent; the implicit call's range ends before the `:`).
//!   Parentheses and interpolation are Parser `begin`s, not the call.

use super::util::{has_parser_args, literal_block, offense, send_range, signed_numeric};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use ruby_prism::{CallNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/Debugger";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Debugger),
    notes: "0 diffs: spec corpus, 10 real-world runs, 6 option variants on default repos (DebuggerMethods custom hash group + scalar group, array incl. non-strings/operators, `=~`/`!`/`lambda`/`-@`; DebuggerRequires custom group and array; every default group disabled with nil), edge cases (Ruby 2.7, 3.3 parser_whitequark, 3.4 parser_prism and prism engines); no autocorrect",
};

pub struct Debugger;

pub struct Cfg {
    methods: HashSet<Vec<u8>>,
    /// The last `.` segment of each method: a cheap filter on the name.
    last_names: HashSet<Vec<u8>>,
    requires: HashSet<Vec<u8>>,
    /// The Parser gem: `- 1` is an `int`.
    whitequark: bool,
    /// Below Ruby 3.3, `static_regexp_node` also takes a `begin` holding
    /// only static strings (`/#{"a"}/`).
    static_begin: bool,
}

/// `cop_config.fetch(key, [])`, then the array, or the hash's values
/// flattened; the strings in it.
fn entries(cop_config: &CopConfig, key: &str) -> Result<HashSet<Vec<u8>>, String> {
    fn flatten(v: &Value, out: &mut HashSet<Vec<u8>>) {
        match v {
            Value::Str(s) => {
                out.insert(s.as_bytes().to_vec());
            }
            Value::Array(items) => items.iter().for_each(|i| flatten(i, out)),
            _ => {}
        }
    }
    let mut out = HashSet::new();
    match cop_config.get(key) {
        None => {}
        Some(Value::Array(items)) => {
            // Not flattened: only top-level strings match.
            for i in items.iter() {
                if let Value::Str(s) = i {
                    out.insert(s.as_bytes().to_vec());
                }
            }
        }
        Some(Value::Hash(h)) => h.values().for_each(|v| flatten(v, &mut out)),
        // `nil.values` / `"x".values` raise upstream.
        Some(v) => {
            return Err(format!(
                "{key} is neither an array nor a hash: {}",
                v.to_s()
            ));
        }
    }
    Ok(out)
}

impl super::NativeCop for Debugger {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let methods = entries(cop_config, "DebuggerMethods")?;
        let last_names = methods
            .iter()
            .map(|m| match m.iter().rposition(|&b| b == b'.') {
                Some(i) => m[i + 1..].to_vec(),
                None => m.clone(),
            })
            .collect();
        Ok(Box::new(Cfg {
            methods,
            last_names,
            requires: entries(cop_config, "DebuggerRequires")?,
            whitequark: config.parser_engine() == "parser_whitequark",
            static_begin: config.target_ruby_version() < 3.3,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if !self.may_offend(file.nodes()) {
            return vec![];
        }
        let mut w = Walker {
            src: file.source,
            cfg: self,
            parent: Parent::Other,
            cur_parent: Parent::Other,
            implicit: false,
            calls: 0,
            blocks: 0,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

impl Cfg {
    /// Whether any node the walk below builds a Parser `send` for has a
    /// name [`Walker::check`] can flag: the last segment of a
    /// `DebuggerMethods` entry, or `require` with one string argument in
    /// `DebuggerRequires`. When none has, the walk finds nothing (it reports
    /// nothing else), so the file's index is enough to skip it.
    fn may_offend(&self, nodes: &super::nodes::NodeIndex<'_>) -> bool {
        use super::nodes::Kind;
        let name = |n: &[u8]| self.last_names.contains(n);
        nodes.calls().any(|(_, c)| {
            let n = c.name().as_slice();
            name(n)
                || n == b"require" && {
                    let block_arg = c.block().filter(|b| b.as_block_argument_node().is_some());
                    let args = call_args(c.arguments(), block_arg);
                    args.len() == 1
                        && args[0]
                            .as_string_node()
                            .is_some_and(|s| self.requires.contains(s.unescaped()))
                }
        }) || (!nodes.ids_of(Kind::LambdaNode).is_empty() && name(b"lambda"))
            || nodes.of(Kind::CallOperatorWriteNode).any(|(_, n)| {
                name(
                    n.as_call_operator_write_node()
                        .unwrap()
                        .read_name()
                        .as_slice(),
                )
            })
            || nodes
                .of(Kind::CallOrWriteNode)
                .any(|(_, n)| name(n.as_call_or_write_node().unwrap().read_name().as_slice()))
            || nodes
                .of(Kind::CallAndWriteNode)
                .any(|(_, n)| name(n.as_call_and_write_node().unwrap().read_name().as_slice()))
            || nodes
                .of(Kind::CallTargetNode)
                .any(|(_, n)| name(n.as_call_target_node().unwrap().name().as_slice()))
            || (name(b"[]")
                && !nodes
                    .ids_of_any(&[
                        Kind::IndexOperatorWriteNode,
                        Kind::IndexOrWriteNode,
                        Kind::IndexAndWriteNode,
                    ])
                    .is_empty())
            || (name(b"[]=") && !nodes.ids_of(Kind::IndexTargetNode).is_empty())
    }
}

/// The Parser parent of a node, as far as `assumed_argument?` cares.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Parent {
    Call,
    Literal,
    Pair,
    Other,
}

/// A Parser `send` node.
struct Send<'a, 'pr> {
    name: &'a [u8],
    receiver: Option<Node<'pr>>,
    args: Vec<Node<'pr>>,
    range: (usize, usize),
}

struct Walker<'a> {
    src: &'a crate::source::SourceFile,
    cfg: &'a Cfg,
    /// The Parser parent of the next node visited.
    parent: Parent,
    /// The Parser parent of the node being entered.
    cur_parent: Parent,
    /// The next call is an `ImplicitNode`'s value (`{pry:}`).
    implicit: bool,
    /// Parser `call` ancestors.
    calls: usize,
    /// Parser `any_block` and `kwbegin` ancestors.
    blocks: usize,
    offenses: Vec<Offense>,
}

/// `const_name`.
fn const_name(node: &Node<'_>) -> Option<Vec<u8>> {
    if let Some(c) = node.as_constant_read_node() {
        return Some(c.name().as_slice().to_vec());
    }
    let p = node.as_constant_path_node()?;
    let short = p.name().map(|n| n.as_slice().to_vec()).unwrap_or_default();
    let mut out = match p.parent() {
        Some(parent) => {
            let mut ns = const_name(&parent).unwrap_or_default();
            ns.extend_from_slice(b"::");
            ns
        }
        None => vec![],
    };
    out.extend(short);
    Some(out)
}

/// A Parser `send`'s receiver.
enum Recv<'pr> {
    Node(Node<'pr>),
    /// The empty `begin` of `not()`.
    EmptyBegin,
}

/// The Parser receiver of a call named `name`.
fn parser_receiver<'pr>(name: &[u8], receiver: Option<Node<'pr>>) -> Option<Recv<'pr>> {
    match receiver {
        Some(r) => Some(Recv::Node(r)),
        None if name == b"!" => Some(Recv::EmptyBegin),
        None => None,
    }
}

/// One receiver's part of `chained_method_name`, and the next receiver.
fn segment<'pr>(r: &Node<'pr>, whitequark: bool) -> (Vec<u8>, Option<Recv<'pr>>) {
    match r.as_call_node() {
        Some(c) if whitequark && signed_numeric(&c).is_some() => (vec![], None),
        Some(c) if literal_block(&c).is_some() || c.is_safe_navigation() => {
            (vec![], c.receiver().map(Recv::Node))
        }
        Some(c) => (
            c.name().as_slice().to_vec(),
            parser_receiver(c.name().as_slice(), c.receiver()),
        ),
        None => (const_name(r).unwrap_or_default(), None),
    }
}

/// `chained_method_name`.
fn chained_name(name: &[u8], receiver: Option<&Node<'_>>, whitequark: bool) -> Vec<u8> {
    let mut chain = name.to_vec();
    let mut next = match receiver {
        Some(r) => Some(segment(r, whitequark)),
        None if name == b"!" => Some((vec![], None)),
        None => None,
    };
    while let Some((mut seg, n)) = next {
        seg.push(b'.');
        seg.extend_from_slice(&chain);
        chain = seg;
        next = n.map(|r| match r {
            Recv::Node(r) => segment(&r, whitequark),
            Recv::EmptyBegin => (vec![], None),
        });
    }
    chain
}

/// `Builder#static_regexp_node`: whether `recv =~ arg` is a
/// `match_with_lvasgn`.
fn static_regexp(node: &Node<'_>, src: &[u8], static_begin: bool) -> bool {
    if node.as_regular_expression_node().is_some() {
        return true;
    }
    let Some(r) = node.as_interpolated_regular_expression_node() else {
        return false;
    };
    r.parts().iter().all(|p| {
        p.as_string_node().is_some()
            || p.as_embedded_statements_node()
                .is_some_and(|e| static_begin && static_body(e.statements(), src))
    })
}

/// `Builder#static_string` on a `begin`'s children.
fn static_body(body: Option<ruby_prism::StatementsNode<'_>>, src: &[u8]) -> bool {
    body.is_none_or(|b| b.body().iter().all(|n| static_string(&n, src)))
}

fn static_string(node: &Node<'_>, src: &[u8]) -> bool {
    if let Some(s) = node.as_string_node() {
        // A string spanning lines is a `dstr` in Parser.
        let l = s.location();
        return !src[l.start() as usize..l.end() as usize].contains(&b'\n');
    }
    if let Some(p) = node.as_parentheses_node() {
        return match p.body() {
            None => true,
            Some(b) => match b.as_statements_node() {
                Some(s) => static_body(Some(s), src),
                None => static_string(&b, src),
            },
        };
    }
    false
}

fn call_args<'pr>(
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block_arg: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut out: Vec<Node<'pr>> = args
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    out.extend(block_arg);
    out
}

impl Walker<'_> {
    fn check(&mut self, send: &Send<'_, '_>, parent: Parent) {
        let method = self.cfg.last_names.contains(send.name)
            && self.cfg.methods.contains(&chained_name(
                send.name,
                send.receiver.as_ref(),
                self.cfg.whitequark,
            ));
        let require = send.name == b"require"
            && send.args.len() == 1
            && send.args[0]
                .as_string_node()
                .is_some_and(|s| self.cfg.requires.contains(s.unescaped()));
        if !method && !require {
            return;
        }
        // `assumed_usage_context?`
        if send.args.is_empty() && self.calls > 0 && (parent != Parent::Other || self.blocks == 0) {
            return;
        }
        let (begin, end) = send.range;
        let source = self.src.quote(begin, end);
        let msg = format!("Remove debugger entry point `{}`.", source.text);
        self.offenses.push(
            offense(COP_NAME, Severity::Warning, msg, begin, end, None)
                .with_message_state(source.state(State::FORMATTED_BINARY)),
        );
    }

    fn visit_as(&mut self, node: &Node<'_>, parent: Parent) {
        self.parent = parent;
        self.visit(node);
    }

    /// Visits a Parser `send`'s receiver and arguments.
    fn visit_send_children(&mut self, send: &Send<'_, '_>) {
        self.calls += 1;
        if let Some(r) = &send.receiver {
            self.visit_as(r, Parent::Call);
        }
        for a in &send.args {
            self.visit_as(a, Parent::Call);
        }
        self.calls -= 1;
    }

    /// The `send` inside an `op-asgn`/`or-asgn`/`and-asgn` or `mlhs`.
    fn emulated(&mut self, send: Send<'_, '_>, safe_nav: bool, value: Option<Node<'_>>) {
        if !safe_nav {
            self.check(&send, Parent::Other);
        }
        self.visit_send_children(&send);
        if let Some(v) = value {
            self.visit_as(&v, Parent::Other);
        }
    }
}

fn start_of(receiver: &Option<Node<'_>>, fallback: usize) -> usize {
    receiver
        .as_ref()
        .map_or(fallback, |r| r.location().start() as usize)
}

fn is_safe(loc: Option<ruby_prism::Location<'_>>) -> bool {
    loc.is_some_and(|l| l.as_slice() == b"&.")
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.cur_parent = self.parent;
        if node.as_implicit_node().is_none() {
            self.parent = Parent::Other;
        }
    }

    fn visit_branch_node_leave(&mut self) {
        self.parent = Parent::Other;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let parent = self.cur_parent;
        let implicit = std::mem::take(&mut self.implicit);
        if self.cfg.whitequark && signed_numeric(node).is_some() {
            // An `int`/`float`/...: nothing below it is a `send`.
            return;
        }
        if node.name().as_slice() == b"=~"
            && node.call_operator_loc().is_none()
            && node.block().is_none()
            && node.arguments().is_some()
            && node
                .receiver()
                .is_some_and(|r| static_regexp(&r, &self.src.raw, self.cfg.static_begin))
        {
            // `match_with_lvasgn`: its operands' parent, not a `send`.
            if let Some(r) = node.receiver() {
                self.visit_as(&r, Parent::Other);
            }
            for a in call_args(node.arguments(), None) {
                self.visit_as(&a, Parent::Other);
            }
            return;
        }
        let mut range = send_range(node);
        if implicit && let Some(m) = node.message_loc() {
            range.1 = m.end() as usize;
        }
        let block_arg = node
            .block()
            .filter(|b| b.as_block_argument_node().is_some());
        let send = Send {
            name: node.name().as_slice(),
            receiver: node.receiver(),
            args: call_args(node.arguments(), block_arg),
            range,
        };
        debug_assert_eq!(send.args.is_empty(), !has_parser_args(node));
        let block = literal_block(node);
        if block.is_some() {
            // The `send`'s parent is its `block`.
            self.blocks += 1;
        }
        if !node.is_safe_navigation() {
            let parent = if block.is_some() {
                Parent::Other
            } else {
                parent
            };
            self.check(&send, parent);
        }
        self.visit_send_children(&send);
        if let Some(b) = block {
            self.parent = Parent::Other;
            self.visit_block_node(&b);
            self.blocks -= 1;
        }
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.blocks += 1;
        ruby_prism::visit_block_node(self, node);
        self.blocks -= 1;
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.blocks += 1;
        // `(block (send nil :lambda) ...)`: the send's parent is the block.
        let op = node.operator_loc();
        let send = Send {
            name: b"lambda",
            receiver: None,
            args: vec![],
            range: (op.start() as usize, op.end() as usize),
        };
        self.check(&send, Parent::Other);
        ruby_prism::visit_lambda_node(self, node);
        self.blocks -= 1;
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        // `(block (super ...) ...)`: the block wraps the arguments too.
        let block = node.block().is_some_and(|b| b.as_block_node().is_some());
        self.blocks += usize::from(block);
        ruby_prism::visit_super_node(self, node);
        self.blocks -= usize::from(block);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        let kw = usize::from(node.begin_keyword_loc().is_some());
        self.blocks += kw;
        ruby_prism::visit_begin_node(self, node);
        self.blocks -= kw;
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `match_with_lvasgn`: its operands' parent, not a `send`.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit_as(&r, Parent::Other);
        }
        for a in call_args(call.arguments(), None) {
            self.visit_as(&a, Parent::Other);
        }
    }

    fn visit_implicit_node(&mut self, node: &ruby_prism::ImplicitNode<'pr>) {
        let value = node.value();
        self.implicit = value.as_call_node().is_some();
        self.parent = self.cur_parent;
        self.visit(&value);
        self.implicit = false;
    }

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        for e in node.elements().iter() {
            self.visit_as(&e, Parent::Literal);
        }
    }

    fn visit_range_node(&mut self, node: &ruby_prism::RangeNode<'pr>) {
        if let Some(l) = node.left() {
            self.visit_as(&l, Parent::Literal);
        }
        if let Some(r) = node.right() {
            self.visit_as(&r, Parent::Literal);
        }
    }

    fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'pr>) {
        self.visit_as(&node.key(), Parent::Pair);
        self.visit_as(&node.value(), Parent::Pair);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        // `(resbody (array exceptions...) ...)`
        for e in node.exceptions().iter() {
            self.visit_as(&e, Parent::Literal);
        }
        self.parent = Parent::Other;
        if let Some(r) = node.reference() {
            self.visit(&r);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit_rescue_node(&s);
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        let receiver = node.receiver();
        let msg = node.message_loc();
        let end = msg.map_or(node.location().start() as usize, |m| m.end() as usize);
        let send = Send {
            name: node.read_name().as_slice(),
            range: (start_of(&receiver, end), end),
            receiver,
            args: vec![],
        };
        self.emulated(send, is_safe(node.call_operator_loc()), Some(node.value()));
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        let receiver = node.receiver();
        let end = node
            .message_loc()
            .map_or(node.location().start() as usize, |m| m.end() as usize);
        let send = Send {
            name: node.read_name().as_slice(),
            range: (start_of(&receiver, end), end),
            receiver,
            args: vec![],
        };
        self.emulated(send, is_safe(node.call_operator_loc()), Some(node.value()));
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        let receiver = node.receiver();
        let end = node
            .message_loc()
            .map_or(node.location().start() as usize, |m| m.end() as usize);
        let send = Send {
            name: node.read_name().as_slice(),
            range: (start_of(&receiver, end), end),
            receiver,
            args: vec![],
        };
        self.emulated(send, is_safe(node.call_operator_loc()), Some(node.value()));
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        let receiver = Some(node.receiver());
        let end = node.message_loc().end() as usize;
        let send = Send {
            name: node.name().as_slice(),
            range: (start_of(&receiver, end), end),
            receiver,
            args: vec![],
        };
        self.emulated(send, is_safe(Some(node.call_operator_loc())), None);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        let receiver = node.receiver();
        let end = node.closing_loc().end() as usize;
        let send = Send {
            name: b"[]",
            range: (
                start_of(&receiver, node.opening_loc().start() as usize),
                end,
            ),
            receiver,
            args: call_args(node.arguments(), node.block().map(|b| b.as_node())),
        };
        self.emulated(send, is_safe(node.call_operator_loc()), Some(node.value()));
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        let receiver = node.receiver();
        let end = node.closing_loc().end() as usize;
        let send = Send {
            name: b"[]",
            range: (
                start_of(&receiver, node.opening_loc().start() as usize),
                end,
            ),
            receiver,
            args: call_args(node.arguments(), node.block().map(|b| b.as_node())),
        };
        self.emulated(send, is_safe(node.call_operator_loc()), Some(node.value()));
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        let receiver = node.receiver();
        let end = node.closing_loc().end() as usize;
        let send = Send {
            name: b"[]",
            range: (
                start_of(&receiver, node.opening_loc().start() as usize),
                end,
            ),
            receiver,
            args: call_args(node.arguments(), node.block().map(|b| b.as_node())),
        };
        self.emulated(send, is_safe(node.call_operator_loc()), Some(node.value()));
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        let receiver = Some(node.receiver());
        let end = node.closing_loc().end() as usize;
        let send = Send {
            name: b"[]=",
            range: (start_of(&receiver, end), end),
            receiver,
            args: call_args(node.arguments(), node.block().map(|b| b.as_node())),
        };
        self.emulated(send, false, None);
    }
}
