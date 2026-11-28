//! `MultilineExpressionIndentation` (rubocop 1.92.3), shared by
//! `Layout/MultilineMethodCallIndentation` and
//! `Layout/MultilineOperationIndentation`, on a Parser-shaped view of
//! Prism's AST.
//!
//! Upstream's mixin walks Parser nodes and their ancestors, so [`build`]
//! first makes a small tree that has the Parser shape for everything the
//! two cops look at:
//!
//! * a call with a literal block is a `block` node whose first child is the
//!   `send`/`csend` (whose range then ends before the block); `-> {}` is a
//!   `block` around `(send nil :lambda)`; `_1` / `it` blocks are
//!   `numblock` / `itblock` when the target Ruby has them;
//! * `(...)` and `#{...}` are `begin` nodes with a `loc.begin`; several
//!   statements in a block body are a `begin` without one; `begin ... end`
//!   is `kwbegin`; other statement lists, `else` and `ImplicitNode` wrappers
//!   are transparent;
//! * keyword arguments are a `hash`, `a.b += 1` is an `op_asgn` around
//!   `(send a :b)` (likewise `||=`, `&&=` and index forms), `a.b, c = ...`
//!   targets are sends;
//! * `&&`/`and` and `||`/`or` are `and`/`or` nodes, `def`/`defs` are `def`;
//! * the regexp match of `/(?<x>.)/ =~ y` is not a send
//!   (`match_with_lvasgn`), and the guard of `in pat if cond` is no `if`
//!   (`if_guard`).
//!
//! Every other Prism node is an opaque node with Prism's range. Nodes are
//! created in Parser's pre-order, the order upstream's callbacks run in.
//!
//! [`Expr`] holds the tree with the file and answers the mixin's questions
//! (upstream's method names); a cop wraps it and adds its own.

#![allow(dead_code)] // not every cop uses every part

use crate::source::LineIndex;
use ruby_prism::{
    BeginNode, CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode,
    ForwardingSuperNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, Location,
    Node, RescueNode, StatementsNode, Visit,
};
use std::collections::HashMap;

// ---------------------------------------------------------------------------
// The Parser-shaped tree.

/// A node of the tree: an index into [`Tree::nodes`].
pub type Id = usize;
/// No node (the root's parent).
pub const NONE: Id = usize::MAX;
/// A byte range into the raw source.
pub type Rg = (usize, usize);

/// The Parser node types the mixin and its cops tell apart.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum K {
    Send,
    Csend,
    Block,
    Numblock,
    Itblock,
    Begin,
    Kwbegin,
    Pair,
    Hash,
    Array,
    If,
    While,
    Until,
    For,
    Return,
    Splat,
    Kwsplat,
    /// Every assignment type (`lvasgn` ... `masgn`, `op_asgn`, `or_asgn`,
    /// `and_asgn`): its right-hand side is its last child.
    Asgn,
    And,
    Or,
    /// `def` / `defs`.
    Def,
    Other,
}

pub fn is_call(k: K) -> bool {
    matches!(k, K::Send | K::Csend)
}

pub fn is_any_block(k: K) -> bool {
    matches!(k, K::Block | K::Numblock | K::Itblock)
}

/// One Parser-shaped node.
#[derive(Debug, Clone)]
pub struct PNode<'pr> {
    pub kind: K,
    pub start: usize,
    pub end: usize,
    pub parent: Id,
    pub children: Vec<Id>,
    // send / csend
    pub name: &'pr [u8],
    pub has_recv: bool,
    pub dot: Option<Rg>,
    pub selector: Option<Rg>,
    /// `loc.begin` / `loc.end` when they are parentheses.
    pub lparen: Option<Rg>,
    pub rparen: Option<Rg>,
    /// `setter_method?` (`loc.operator`).
    pub setter: bool,
    // any_block
    pub bopen: Rg,
    pub bclose: Rg,
    pub body: Option<Rg>,
    // begin
    pub paren: bool,
    // if / while / until / for / return
    pub ternary: bool,
    pub keyword: Option<Rg>,
    pub has_end: bool,
}

impl<'pr> PNode<'pr> {
    fn new(kind: K, start: usize, end: usize, parent: Id) -> Self {
        PNode {
            kind,
            start,
            end,
            parent,
            children: Vec::new(),
            name: b"",
            has_recv: false,
            dot: None,
            selector: None,
            lparen: None,
            rparen: None,
            setter: false,
            bopen: (0, 0),
            bclose: (0, 0),
            body: None,
            paren: false,
            ternary: false,
            keyword: None,
            has_end: false,
        }
    }
}

fn lr(l: Location<'_>) -> Rg {
    (l.start() as usize, l.end() as usize)
}

pub fn join(a: Rg, b: Rg) -> Rg {
    (a.0.min(b.0), a.1.max(b.1))
}

fn stmts_range(st: &StatementsNode<'_>) -> Option<Rg> {
    let body = st.body();
    let first = body.iter().next()?;
    let last = body.iter().last()?;
    Some((
        first.location().start() as usize,
        last.location().end() as usize,
    ))
}

/// Parser's `resbody` expression (`rescue_body_map`).
fn resbody_range(r: &RescueNode<'_>) -> Rg {
    let kw = lr(r.keyword_loc());
    let end = r
        .statements()
        .and_then(|s| stmts_range(&s))
        .map(|x| x.1)
        .or_else(|| r.then_keyword_loc().map(|l| l.end() as usize))
        .or_else(|| r.reference().map(|n| n.location().end() as usize))
        .or_else(|| {
            r.exceptions()
                .iter()
                .last()
                .map(|n| n.location().end() as usize)
        })
        .unwrap_or(kw.1);
    (kw.0, end)
}

/// The expression of the `rescue` / `ensure` node Parser makes of a body
/// without `begin` (`eh_keyword_map`).
fn implicit_begin_range(bn: &BeginNode<'_>) -> Option<Rg> {
    let mut compound = bn.statements().and_then(|s| stmts_range(&s));
    if let Some(resc) = bn.rescue_clause() {
        let mut first = None;
        let mut last = None;
        let mut cur = Some(resc);
        while let Some(r) = cur {
            let rr = resbody_range(&r);
            first.get_or_insert(rr);
            last = Some(rr);
            cur = r.subsequent();
        }
        let (first, last) = (first?, last?);
        let begin = compound.map_or(first.0, |c| c.0);
        let end = match bn.else_clause() {
            Some(el) => el
                .statements()
                .and_then(|s| stmts_range(&s))
                .map_or(el.else_keyword_loc().end() as usize, |r| r.1),
            None => last.1,
        };
        compound = Some((begin, end));
    } else if let Some(el) = bn.else_clause() {
        let e = el
            .statements()
            .and_then(|s| stmts_range(&s))
            .unwrap_or(lr(el.else_keyword_loc()));
        compound = Some(compound.map_or(e, |c| join(c, e)));
    }
    if let Some(en) = bn.ensure_clause() {
        let kw = lr(en.ensure_keyword_loc());
        let begin = compound.map_or(kw.0, |c| c.0);
        let end = en
            .statements()
            .and_then(|s| stmts_range(&s))
            .map_or(kw.1, |r| r.1);
        compound = Some((begin, end));
    }
    compound
}

/// A block's `body` range.
fn body_range(body: Option<Node<'_>>) -> Option<Rg> {
    let b = body?;
    if let Some(st) = b.as_statements_node() {
        return stmts_range(&st);
    }
    if let Some(bn) = b.as_begin_node()
        && bn.begin_keyword_loc().is_none()
    {
        return implicit_begin_range(&bn);
    }
    Some(lr(b.location()))
}

/// Where a call's `send` ends when Prism's range includes its block.
fn call_end_without_block(c: &CallNode<'_>) -> usize {
    let mut end = c.location().start() as usize;
    for r in [c.closing_loc(), c.message_loc(), c.call_operator_loc()]
        .into_iter()
        .flatten()
    {
        end = end.max(r.end() as usize);
    }
    if let Some(a) = c.arguments() {
        end = end.max(a.location().end() as usize);
    }
    if let Some(r) = c.receiver() {
        end = end.max(r.location().end() as usize);
    }
    end
}

struct Builder<'pr> {
    src: &'pr [u8],
    nodes: Vec<PNode<'pr>>,
    stack: Vec<Id>,
    /// `BlockNode` start offset => the `block` node made for its call.
    pending: HashMap<usize, Id>,
    /// String interiors and heredoc bodies (`AlignmentCorrector`'s taboo
    /// ranges).
    strings: Vec<Rg>,
    /// The call of a `MatchWriteNode`, which is no send in Parser.
    match_call: Option<Rg>,
    /// Starts of the `IfNode`/`UnlessNode`s Prism makes of `in pat if
    /// cond` guards, which are `if_guard`/`unless_guard` in Parser.
    guards: Vec<usize>,
    numblock: bool,
    itblock: bool,
}

impl<'pr> Builder<'pr> {
    fn top(&self) -> Id {
        *self.stack.last().unwrap_or(&NONE)
    }

    fn add(&mut self, kind: K, start: usize, end: usize) -> Id {
        let parent = self.top();
        let id = self.nodes.len();
        self.nodes.push(PNode::new(kind, start, end, parent));
        if parent != NONE {
            self.nodes[parent].children.push(id);
        }
        id
    }

    fn block_kind(&self, params: Option<Node<'_>>) -> K {
        match params {
            Some(Node::NumberedParametersNode { .. }) if self.numblock => K::Numblock,
            Some(Node::ItParametersNode { .. }) if self.itblock => K::Itblock,
            _ => K::Block,
        }
    }

    fn add_block(
        &mut self,
        kind: K,
        range: Rg,
        open: Location<'_>,
        close: Location<'_>,
        body: Option<Node<'_>>,
    ) -> Id {
        let b = self.add(kind, range.0, range.1);
        let n = &mut self.nodes[b];
        n.bopen = lr(open);
        n.bclose = lr(close);
        n.body = body_range(body);
        b
    }

    fn line_start(&self, pos: usize) -> usize {
        self.src[..pos]
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |i| i + 1)
    }

    /// Records a string literal's taboo range.
    fn string(
        &mut self,
        open: Option<Location<'_>>,
        close: Option<Location<'_>>,
        body_start: impl FnOnce(&Self) -> usize,
    ) {
        let (Some(open), Some(close)) = (open, close) else {
            return;
        };
        if open.as_slice().starts_with(b"<<") {
            // heredoc_body.join(heredoc_end): the body through the end of
            // the terminator (without its line break).
            let mut end = close.end() as usize;
            while end > close.start() as usize && matches!(self.src[end - 1], b'\n' | b'\r') {
                end -= 1;
            }
            let begin = body_start(self);
            self.strings.push((begin, end));
        } else {
            self.strings
                .push((open.end() as usize, close.start() as usize));
        }
    }

    fn enter_call(&mut self, c: CallNode<'pr>, s: usize, e: usize) -> Id {
        if self.match_call == Some((s, e)) {
            self.match_call = None;
            return self.top();
        }
        let mut send_end = e;
        let mut block = None;
        if let Some(bn) = c.block().and_then(|b| b.as_block_node()) {
            let kind = self.block_kind(bn.parameters());
            let b = self.add_block(kind, (s, e), bn.opening_loc(), bn.closing_loc(), bn.body());
            self.pending.insert(bn.location().start() as usize, b);
            send_end = call_end_without_block(&c);
            self.stack.push(b);
            block = Some(b);
        }
        let kind = if c.is_safe_navigation() {
            K::Csend
        } else {
            K::Send
        };
        let id = self.add(kind, s, send_end);
        if block.is_some() {
            self.stack.pop();
        }
        let n = &mut self.nodes[id];
        n.has_recv = c.receiver().is_some();
        n.name = c.name().as_slice();
        n.dot = c.call_operator_loc().map(lr);
        n.selector = c.message_loc().map(lr);
        if let (Some(o), Some(cl)) = (c.opening_loc(), c.closing_loc())
            && o.as_slice() == b"("
        {
            n.lparen = Some(lr(o));
            n.rparen = Some(lr(cl));
        }
        n.setter = c.equal_loc().is_some();
        id
    }

    /// A node with a literal block that is not a `CallNode` (`super`).
    fn enter_with_block(
        &mut self,
        s: usize,
        e: usize,
        block: Option<Node<'pr>>,
        own_end: usize,
    ) -> Id {
        match block.and_then(|b| b.as_block_node()) {
            Some(bn) => {
                let kind = self.block_kind(bn.parameters());
                let b = self.add_block(kind, (s, e), bn.opening_loc(), bn.closing_loc(), bn.body());
                self.pending.insert(bn.location().start() as usize, b);
                self.stack.push(b);
                let x = self.add(K::Other, s, own_end);
                self.stack.pop();
                x
            }
            None => self.add(K::Other, s, e),
        }
    }

    fn keyword(&mut self, kind: K, s: usize, e: usize, kw: Option<Location<'_>>) -> Id {
        let id = self.add(kind, s, e);
        self.nodes[id].keyword = kw.map(lr);
        id
    }

    fn enter(&mut self, node: Node<'pr>) {
        let (s, e) = lr(node.location());
        let id = match node {
            Node::ProgramNode { .. }
            | Node::ElseNode { .. }
            | Node::ImplicitNode { .. }
            | Node::ShareableConstantNode { .. }
            | Node::ArgumentsNode { .. } => self.top(),
            Node::StatementsNode { .. } => {
                let st = node.as_statements_node().unwrap();
                let top = self.top();
                if st.body().iter().nth(1).is_some()
                    && top != NONE
                    && is_any_block(self.nodes[top].kind)
                {
                    let r = stmts_range(&st).unwrap_or((s, e));
                    self.add(K::Begin, r.0, r.1)
                } else {
                    top
                }
            }
            Node::CallNode { .. } => self.enter_call(node.as_call_node().unwrap(), s, e),
            Node::BlockNode { .. } => match self.pending.remove(&s) {
                Some(b) => b,
                None => self.add(K::Other, s, e),
            },
            Node::LambdaNode { .. } => {
                let l = node.as_lambda_node().unwrap();
                let kind = self.block_kind(l.parameters());
                let b = self.add_block(kind, (s, e), l.opening_loc(), l.closing_loc(), l.body());
                self.stack.push(b);
                let op = lr(l.operator_loc());
                let snd = self.add(K::Send, op.0, op.1);
                self.stack.pop();
                let n = &mut self.nodes[snd];
                n.name = b"lambda";
                n.selector = Some(op);
                b
            }
            Node::SuperNode { .. } => {
                let sn = node.as_super_node().unwrap();
                let own_end = [
                    sn.rparen_loc().map(|l| l.end() as usize),
                    sn.arguments().map(|a| a.location().end() as usize),
                ]
                .into_iter()
                .flatten()
                .max()
                .unwrap_or(sn.keyword_loc().end() as usize);
                self.enter_with_block(s, e, sn.block(), own_end)
            }
            Node::ForwardingSuperNode { .. } => {
                let sn = node.as_forwarding_super_node().unwrap();
                let own_end = sn.keyword_loc().end() as usize;
                self.enter_with_block(s, e, sn.block().map(|b| b.as_node()), own_end)
            }
            Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. } => {
                let id = self.add(K::Begin, s, e);
                self.nodes[id].paren = true;
                id
            }
            Node::BeginNode { .. } => {
                let b = node.as_begin_node().unwrap();
                let top = self.top();
                if b.begin_keyword_loc().is_some() {
                    self.add(K::Kwbegin, s, e)
                } else if top != NONE && is_any_block(self.nodes[top].kind) {
                    let r = implicit_begin_range(&b).unwrap_or((s, e));
                    self.add(K::Other, r.0, r.1)
                } else {
                    top
                }
            }
            Node::InNode { .. } => {
                let n = node.as_in_node().unwrap();
                let p = n.pattern();
                if matches!(p, Node::IfNode { .. } | Node::UnlessNode { .. }) {
                    self.guards.push(p.location().start() as usize);
                }
                self.add(K::Other, s, e)
            }
            Node::IfNode { .. } | Node::UnlessNode { .. } if self.guards.contains(&s) => {
                self.add(K::Other, s, e)
            }
            Node::IfNode { .. } => {
                let n = node.as_if_node().unwrap();
                let id = self.keyword(K::If, s, e, n.if_keyword_loc());
                self.nodes[id].ternary = n.if_keyword_loc().is_none();
                self.nodes[id].has_end = n.end_keyword_loc().is_some();
                id
            }
            Node::UnlessNode { .. } => {
                let n = node.as_unless_node().unwrap();
                let id = self.keyword(K::If, s, e, Some(n.unless_keyword_loc()));
                self.nodes[id].has_end = n.end_keyword_loc().is_some();
                id
            }
            Node::WhileNode { .. } => {
                let n = node.as_while_node().unwrap();
                if n.is_begin_modifier() {
                    self.add(K::Other, s, e)
                } else {
                    self.keyword(K::While, s, e, Some(n.while_keyword_loc()))
                }
            }
            Node::UntilNode { .. } => {
                let n = node.as_until_node().unwrap();
                if n.is_begin_modifier() {
                    self.add(K::Other, s, e)
                } else {
                    self.keyword(K::Until, s, e, Some(n.until_keyword_loc()))
                }
            }
            Node::ForNode { .. } => {
                let n = node.as_for_node().unwrap();
                self.keyword(K::For, s, e, Some(n.for_keyword_loc()))
            }
            Node::ReturnNode { .. } => {
                let n = node.as_return_node().unwrap();
                self.keyword(K::Return, s, e, Some(n.keyword_loc()))
            }
            Node::HashNode { .. } | Node::KeywordHashNode { .. } => self.add(K::Hash, s, e),
            Node::AssocNode { .. } => self.add(K::Pair, s, e),
            Node::AssocSplatNode { .. } => self.add(K::Kwsplat, s, e),
            Node::SplatNode { .. } => self.add(K::Splat, s, e),
            Node::ArrayNode { .. } => self.add(K::Array, s, e),
            Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. } => self.add(K::Asgn, s, e),
            Node::CallTargetNode { .. } => {
                let c = node.as_call_target_node().unwrap();
                let kind = if c.is_safe_navigation() {
                    K::Csend
                } else {
                    K::Send
                };
                let id = self.add(kind, s, e);
                let n = &mut self.nodes[id];
                n.has_recv = true;
                n.name = c.name().as_slice();
                n.dot = Some(lr(c.call_operator_loc()));
                n.selector = Some(lr(c.message_loc()));
                id
            }
            Node::IndexTargetNode { .. } => {
                let c = node.as_index_target_node().unwrap();
                let id = self.add(K::Send, s, e);
                let n = &mut self.nodes[id];
                n.has_recv = true;
                n.name = b"[]=";
                n.selector = Some((
                    c.opening_loc().start() as usize,
                    c.closing_loc().end() as usize,
                ));
                id
            }
            Node::MatchWriteNode { .. } => {
                let m = node.as_match_write_node().unwrap();
                self.match_call = Some(lr(m.call().location()));
                self.add(K::Other, s, e)
            }
            Node::StringNode { .. } => {
                let n = node.as_string_node().unwrap();
                let content = n.content_loc().start() as usize;
                self.string(n.opening_loc(), n.closing_loc(), |_| content);
                self.add(K::Other, s, e)
            }
            Node::XStringNode { .. } => {
                let n = node.as_x_string_node().unwrap();
                let content = n.content_loc().start() as usize;
                self.string(Some(n.opening_loc()), Some(n.closing_loc()), |_| content);
                self.add(K::Other, s, e)
            }
            Node::InterpolatedStringNode { .. } => {
                let n = node.as_interpolated_string_node().unwrap();
                let first = n
                    .parts()
                    .iter()
                    .next()
                    .map(|p| p.location().start() as usize);
                let cstart = n.closing_loc().map_or(0, |c| c.start() as usize);
                self.string(n.opening_loc(), n.closing_loc(), |b| match first {
                    Some(p) => b.line_start(p),
                    None => cstart,
                });
                self.add(K::Other, s, e)
            }
            Node::InterpolatedXStringNode { .. } => {
                let n = node.as_interpolated_x_string_node().unwrap();
                let first = n
                    .parts()
                    .iter()
                    .next()
                    .map(|p| p.location().start() as usize);
                let close = n.closing_loc();
                let cstart = close.start() as usize;
                self.string(Some(n.opening_loc()), Some(close), |b| match first {
                    Some(p) => b.line_start(p),
                    None => cstart,
                });
                self.add(K::Other, s, e)
            }
            Node::AndNode { .. } => self.add(K::And, s, e),
            Node::OrNode { .. } => self.add(K::Or, s, e),
            Node::DefNode { .. } => self.add(K::Def, s, e),
            _ => self.add(K::Other, s, e),
        };
        self.stack.push(id);
    }

    /// The `send` of `recv.name op= value` (Parser: `(op_asgn (send recv
    /// :name) ...)`), under the assignment node on the stack.
    fn virtual_call(
        &mut self,
        receiver: Option<Node<'pr>>,
        dot: Option<Location<'pr>>,
        message: Option<Location<'pr>>,
        name: &'pr [u8],
        safe: bool,
    ) {
        let dot = dot.map(lr);
        let message = message.map(lr);
        let start = receiver
            .as_ref()
            .map(|r| r.location().start() as usize)
            .or(message.map(|m| m.0))
            .unwrap_or(0);
        let end = message.or(dot).map_or(start, |m| m.1);
        let id = self.add(if safe { K::Csend } else { K::Send }, start, end);
        let n = &mut self.nodes[id];
        n.has_recv = receiver.is_some();
        n.name = name;
        n.dot = dot;
        n.selector = message;
        self.stack.push(id);
        if let Some(r) = receiver {
            self.visit(&r);
        }
        self.stack.pop();
    }

    /// The `send` of `recv[args] op= value`.
    #[allow(clippy::too_many_arguments)]
    fn virtual_index(
        &mut self,
        receiver: Option<Node<'pr>>,
        dot: Option<Location<'pr>>,
        open: Location<'pr>,
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        close: Location<'pr>,
        block: Option<ruby_prism::BlockArgumentNode<'pr>>,
        safe: bool,
    ) {
        let start = receiver
            .as_ref()
            .map_or(open.start() as usize, |r| r.location().start() as usize);
        let end = close.end() as usize;
        let id = self.add(if safe { K::Csend } else { K::Send }, start, end);
        let n = &mut self.nodes[id];
        n.has_recv = receiver.is_some();
        n.name = b"[]";
        n.dot = dot.map(lr);
        n.selector = Some((open.start() as usize, end));
        self.stack.push(id);
        if let Some(r) = receiver {
            self.visit(&r);
        }
        if let Some(a) = args {
            for arg in &a.arguments() {
                self.visit(&arg);
            }
        }
        if let Some(b) = block {
            self.visit(&b.as_node());
        }
        self.stack.pop();
    }
}

impl<'pr> Visit<'pr> for Builder<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }
    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }
    fn visit_leaf_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            self.visit(&b.as_node());
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        self.virtual_call(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
        );
        self.visit(&node.value());
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        self.virtual_call(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
        );
        self.visit(&node.value());
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        self.virtual_call(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
        );
        self.visit(&node.value());
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        self.virtual_index(
            node.receiver(),
            node.call_operator_loc(),
            node.opening_loc(),
            node.arguments(),
            node.closing_loc(),
            node.block(),
            node.is_safe_navigation(),
        );
        self.visit(&node.value());
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        self.virtual_index(
            node.receiver(),
            node.call_operator_loc(),
            node.opening_loc(),
            node.arguments(),
            node.closing_loc(),
            node.block(),
            node.is_safe_navigation(),
        );
        self.visit(&node.value());
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        self.virtual_index(
            node.receiver(),
            node.call_operator_loc(),
            node.opening_loc(),
            node.arguments(),
            node.closing_loc(),
            node.block(),
            node.is_safe_navigation(),
        );
        self.visit(&node.value());
    }
}
/// The Parser-shaped tree of one file.
pub struct Tree<'pr> {
    /// In creation order (Parser's pre-order).
    pub nodes: Vec<PNode<'pr>>,
    /// String interiors and heredoc bodies (`AlignmentCorrector`'s taboo
    /// ranges).
    pub strings: Vec<Rg>,
}

/// Builds the tree of `root`; `numblock` / `itblock`: whether the target
/// Ruby parses `_1` / `it` blocks as `numblock` / `itblock`.
pub fn build<'pr>(src: &'pr [u8], root: &Node<'pr>, numblock: bool, itblock: bool) -> Tree<'pr> {
    let mut b = Builder {
        src,
        nodes: Vec::new(),
        stack: Vec::new(),
        pending: HashMap::new(),
        strings: Vec::new(),
        match_call: None,
        guards: Vec::new(),
        numblock,
        itblock,
    };
    b.visit(root);
    Tree {
        nodes: b.nodes,
        strings: b.strings,
    }
}

// ---------------------------------------------------------------------------
// Configuration.

fn int_param(v: Option<&crate::config::value::Value>) -> Result<Option<i64>, String> {
    use crate::config::value::Value;
    match v {
        None | Some(Value::Nil) => Ok(None),
        Some(Value::Int(i)) => Ok(Some(*i)),
        Some(other) => Err(format!("unsupported integer parameter {}", other.to_s())),
    }
}

/// `(configured_indentation_width, Layout/IndentationWidth Width)`, or
/// `Err` (the cop then runs in the bridge) for a value that is not an
/// integer or a missing `Width`.
pub fn indentation_widths(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<(i64, i64), String> {
    let own = int_param(cop_config.get("IndentationWidth"))?;
    let iw = config.for_cop("Layout/IndentationWidth");
    let base = int_param(iw.and_then(|c| c.get("Width")))?;
    let Some(base_width) = base else {
        return Err("Layout/IndentationWidth Width is not set".into());
    };
    Ok((own.unwrap_or(base_width), base_width))
}

// ---------------------------------------------------------------------------
// Shared helpers.

/// `begins_its_line?` for a range starting at `pos`.
pub fn begins_line(src: &[u8], pos: usize) -> bool {
    let mut i = pos;
    while i > 0 {
        match src[i - 1] {
            b'\n' => return true,
            b' ' | b'\t' | b'\r' | b'\x0b' | b'\x0c' => i -= 1,
            _ => return false,
        }
    }
    true
}

/// rubocop-ast's `OPERATOR_METHODS`.
pub const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// rubocop-ast's `COMPARISON_OPERATORS`.
pub const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

/// `within_node?(inner, outer)` on ranges.
pub fn within(inner: Rg, outer: Rg) -> bool {
    inner.0 >= outer.0 && inner.1 <= outer.1
}

/// `argument_in_method_call`'s `kind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArgKind {
    WithParentheses,
    WithOrWithoutParentheses,
}

/// The tree with its file, and the mixin's methods.
pub struct Expr<'a, 'pr> {
    pub t: &'a [PNode<'pr>],
    pub src: &'a [u8],
    pub idx: &'a LineIndex,
    /// `configured_indentation_width`.
    pub width: i64,
    /// `Layout/IndentationWidth` `Width` (the extra indentation after a
    /// prefix keyword).
    pub base_width: i64,
}

impl<'a, 'pr> Expr<'a, 'pr> {
    pub fn kind(&self, n: Id) -> K {
        self.t[n].kind
    }

    pub fn parent(&self, n: Id) -> Option<Id> {
        let p = self.t[n].parent;
        (p != NONE).then_some(p)
    }

    pub fn ancestors(&self, n: Id) -> impl Iterator<Item = Id> + '_ {
        std::iter::successors(self.parent(n), move |&p| self.parent(p))
    }

    pub fn range(&self, n: Id) -> Rg {
        (self.t[n].start, self.t[n].end)
    }

    pub fn line(&self, pos: usize) -> usize {
        self.idx.line_of(pos)
    }

    pub fn col(&self, pos: usize) -> i64 {
        self.idx.line_col(pos).1 as i64
    }

    pub fn first_line(&self, n: Id) -> usize {
        self.line(self.t[n].start)
    }

    pub fn last_line(&self, n: Id) -> usize {
        self.line(self.t[n].end)
    }

    pub fn text(&self, r: Rg) -> &'a [u8] {
        &self.src[r.0..r.1]
    }

    /// `Node#receiver` / `SendNode#receiver`.
    pub fn receiver(&self, n: Id) -> Option<Id> {
        let node = &self.t[n];
        match node.kind {
            K::Send | K::Csend => {
                (node.has_recv && !node.children.is_empty()).then(|| node.children[0])
            }
            K::Block | K::Numblock | K::Itblock => {
                let s = *node.children.first()?;
                if is_call(self.kind(s)) {
                    self.receiver(s)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn send_node(&self, b: Id) -> Option<Id> {
        self.t[b].children.first().copied()
    }

    pub fn block_node(&self, s: Id) -> Option<Id> {
        let p = self.parent(s)?;
        (is_any_block(self.kind(p)) && self.send_node(p) == Some(s)).then_some(p)
    }

    pub fn unwrap_block(&self, n: Option<Id>) -> Option<Id> {
        let n = n?;
        if is_any_block(self.kind(n)) {
            self.send_node(n)
        } else {
            Some(n)
        }
    }

    pub fn dot(&self, n: Id) -> Option<Rg> {
        if is_call(self.kind(n)) {
            self.t[n].dot
        } else {
            None
        }
    }

    pub fn selector(&self, n: Id) -> Option<Rg> {
        if is_call(self.kind(n)) {
            self.t[n].selector
        } else {
            None
        }
    }

    pub fn args(&self, n: Id) -> &'a [Id] {
        let node = &self.t[n];
        let skip = usize::from(node.has_recv).min(node.children.len());
        &node.children[skip..]
    }

    /// `setter_method?`.
    pub fn setter(&self, n: Id) -> bool {
        is_call(self.kind(n)) && self.t[n].setter
    }

    /// `assignment_method?`.
    pub fn assignment_method(&self, n: Id) -> bool {
        let name = self.t[n].name;
        !COMPARISON_OPERATORS.contains(&name) && name.ends_with(b"=")
    }

    pub fn block_multiline(&self, b: Id) -> bool {
        self.line(self.t[b].bopen.0) != self.line(self.t[b].bclose.0)
    }

    /// `grouped_expression?(node)`.
    pub fn grouped_expression(&self, n: Id) -> bool {
        self.kind(n) == K::Begin && self.t[n].paren
    }

    /// `inside_arg_list_parentheses?(node, ancestor)`.
    pub fn inside_arg_list_parentheses(&self, node: Id, a: Id) -> bool {
        if self.kind(a) != K::Send {
            return false;
        }
        let (Some(lp), Some(rp)) = (self.t[a].lparen, self.t[a].rparen) else {
            return false;
        };
        let r = self.range(node);
        r.0 > lp.0 && r.1 < rp.1
    }

    /// The receiver at the bottom of `n`'s receiver chain.
    pub fn find_base_receiver(&self, mut n: Id) -> Id {
        while let Some(r) = self.receiver(n) {
            n = r;
        }
        n
    }

    /// `left_hand_side(lhs)`: the top of the chain of dotted calls `lhs`
    /// starts (the base for the indentation of the lines that follow).
    pub fn left_hand_side(&self, mut lhs: Id) -> Id {
        while let Some(p) = self.parent(lhs) {
            if is_call(self.kind(p)) && self.t[p].dot.is_some() && !self.assignment_method(p) {
                lhs = p;
            } else {
                break;
            }
        }
        lhs
    }

    /// `begins_its_line?(range)`.
    pub fn begins_its_line(&self, r: Rg) -> bool {
        begins_line(self.src, r.0)
    }

    /// `indentation(node)`: the column of the first non-blank character of
    /// the node's first line.
    pub fn indentation(&self, n: Id) -> i64 {
        let start = self.t[n].start;
        let ls = self.idx.line_start(self.line(start));
        let mut i = ls;
        while i < self.src.len() && matches!(self.src[i], b' ' | b'\t' | b'\r' | b'\x0b' | b'\x0c')
        {
            i += 1;
        }
        self.col(i)
    }

    /// `correct_indentation(node)`: `IndentationWidth`, plus
    /// `Layout/IndentationWidth` after a prefix keyword (not a modifier).
    pub fn correct_indentation(&self, node: Id) -> i64 {
        match self.kw_node_with_special_indentation(node) {
            Some(kw) if !self.postfix_conditional(kw) => self.width + self.base_width,
            _ => self.width,
        }
    }

    /// `postfix_conditional?(node)`: a modifier `if` / `unless`.
    pub fn postfix_conditional(&self, n: Id) -> bool {
        if self.kind(n) != K::If || self.t[n].ternary || self.t[n].has_end {
            return false;
        }
        let kw = self.t[n].keyword.map(|k| self.text(k));
        matches!(kw, Some(b"if") | Some(b"unless"))
    }

    /// `indented_keyword_expression(node)`: a `for`'s collection, else the
    /// first child.
    pub fn indented_keyword_expression(&self, n: Id) -> Option<Id> {
        let c = &self.t[n].children;
        if self.kind(n) == K::For {
            c.get(1).copied()
        } else {
            c.first().copied()
        }
    }

    /// `kw_node_with_special_indentation(node)`: the nearest `for`/`if`
    /// (not ternary)/`while`/`until`/`return` whose keyword expression
    /// holds `node`.
    pub fn kw_node_with_special_indentation(&self, node: Id) -> Option<Id> {
        let r = self.range(node);
        self.ancestors(node).find(|&a| {
            let k = self.kind(a);
            if !matches!(k, K::For | K::If | K::While | K::Until | K::Return) {
                return false;
            }
            if k == K::If && self.t[a].ternary {
                return false;
            }
            self.indented_keyword_expression(a)
                .is_some_and(|e| within(r, self.range(e)))
        })
    }

    /// `part_of_assignment_rhs(node, candidate)`: the assignment (or setter
    /// call) whose right-hand side holds `cand`, stopping at
    /// `UNALIGNED_RHS_TYPES` and at a `block` whose body holds it.
    pub fn part_of_assignment_rhs(&self, node: Id, cand: Rg) -> Option<Id> {
        for a in self.ancestors(node) {
            let k = self.kind(a);
            if matches!(
                k,
                K::If | K::While | K::Until | K::For | K::Return | K::Array | K::Kwbegin
            ) || (k == K::Block && self.t[a].body.is_some_and(|b| within(cand, b)))
            {
                return None;
            }
            let valid = match k {
                K::Send | K::Csend => {
                    self.setter(a)
                        && self
                            .args(a)
                            .last()
                            .is_some_and(|&l| within(cand, self.range(l)))
                }
                K::Asgn => self.t[a]
                    .children
                    .last()
                    .is_some_and(|&l| within(cand, self.range(l))),
                _ => false,
            };
            if valid {
                return Some(a);
            }
        }
        None
    }

    /// `assignment_rhs(node)` (also `CheckAssignment.extract_rhs`): a
    /// call's last argument, an assignment's last child.
    pub fn assignment_rhs(&self, n: Id) -> Option<Id> {
        match self.kind(n) {
            K::Send | K::Csend => self.args(n).last().copied(),
            _ => self.t[n].children.last().copied(),
        }
    }

    /// `not_for_this_cop?(node)`: inside parentheses (grouping, or a
    /// call's argument list).
    pub fn not_for_this_cop(&self, node: Id) -> bool {
        self.ancestors(node)
            .any(|a| self.grouped_expression(a) || self.inside_arg_list_parentheses(node, a))
    }

    /// `argument_in_method_call(node, kind)`: the `send` ancestor (not a
    /// setter) one of whose arguments holds `node`, looking no further than
    /// the nearest `block`; `None` for upstream's `nil` and `false`.
    pub fn argument_in_method_call(&self, node: Id, kind: ArgKind) -> Option<Id> {
        let r = self.range(node);
        for a in self.ancestors(node) {
            match self.kind(a) {
                K::Block => return None,
                K::Send => {
                    if self.setter(a)
                        || (kind == ArgKind::WithParentheses && self.t[a].rparen.is_none())
                    {
                        continue;
                    }
                    if self.args(a).iter().any(|&arg| within(r, self.range(arg))) {
                        return Some(a);
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// `operation_description(node, rhs)` (with `keyword_message_tail`).
    pub fn operation_description(&self, node: Id, rhs: Rg) -> String {
        if let Some(kw) = self.kw_node_with_special_indentation(node) {
            let keyword: &[u8] = match self.kind(kw) {
                K::For => b"for",
                _ => self.t[kw].keyword.map_or(b"" as &[u8], |k| self.text(k)),
            };
            let kind = if keyword == b"for" {
                "collection"
            } else {
                "condition"
            };
            let article = if keyword.starts_with(b"i") || keyword.starts_with(b"u") {
                "an"
            } else {
                "a"
            };
            return format!(
                "a {kind} in {article} `{}` statement",
                String::from_utf8_lossy(keyword)
            );
        }
        if self.part_of_assignment_rhs(node, rhs).is_some() {
            return "an expression in an assignment".into();
        }
        "an expression".into()
    }

    /// `Buffer#line_range` of the 0-based line: the line without its break.
    pub fn line_range(&self, line: usize) -> Rg {
        let start = self.idx.line_start(line);
        let mut end = if line + 1 < self.idx.line_count() {
            self.idx.line_start(line + 1) - 1
        } else {
            self.src.len()
        };
        if end > start && self.src[end - 1] == b'\r' {
            end -= 1;
        }
        (start, end)
    }
}
