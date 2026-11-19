//! `Layout/MultilineMethodCallIndentation`, on a Parser-shaped view of
//! Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `MultilineExpressionIndentation`,
//! `Alignment`, `AlignmentCorrector`) walks Parser nodes and their
//! ancestors, so this file first builds a small tree that has the Parser
//! shape for everything the cop looks at:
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
//! * the regexp match of `/(?<x>.)/ =~ y` is not a send
//!   (`match_with_lvasgn`).
//!
//! Every other Prism node is an opaque node with Prism's range. Sends are
//! inspected in creation order, which is Parser's pre-order, because the
//! cop keeps state between sends of a file (`@hash_pair_base_column` is
//! never reset, so it changes later `indented` messages).
//!
//! Paths where upstream raises (`nil.loc` on odd shapes) skip the send.

use crate::offense::{Edit, Offense, Severity};
use crate::source::LineIndex;
use ruby_prism::{
    BeginNode, CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode,
    ForwardingSuperNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, Location,
    Node, RescueNode, StatementsNode, Visit,
};
use std::collections::HashMap;

pub const COP_NAME: &str = "Layout/MultilineMethodCallIndentation";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Aligned,
    Indented,
    IndentedRelativeToReceiver,
}

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    style: Style,
    /// `configured_indentation_width`.
    width: i64,
    /// `Layout/IndentationWidth` `Width` (the extra indentation after a
    /// prefix keyword).
    base_width: i64,
    /// `Layout/IndentationStyle: tabs`: `AlignmentCorrector` corrects
    /// nothing, so offenses are not correctable.
    tabs: bool,
    /// The target Ruby parses `_1` blocks as `numblock`.
    numblock: bool,
    /// The target Ruby parses `it` blocks as `itblock`.
    itblock: bool,
}

/// The native-cop hook ([`super::NativeCop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&MultilineMethodCallIndentation),
    notes: "0 diffs incl. edits: spec corpus (g01-g15, all styles) and all 10 corpus variants (4,310 offenses)",
};

pub struct MultilineMethodCallIndentation;

fn int_param(v: Option<&crate::config::value::Value>) -> Result<Option<i64>, String> {
    use crate::config::value::Value;
    match v {
        None | Some(Value::Nil) => Ok(None),
        Some(Value::Int(i)) => Ok(Some(*i)),
        Some(other) => Err(format!("unsupported integer parameter {}", other.to_s())),
    }
}

impl super::NativeCop for MultilineMethodCallIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::Aligned,
            Some(v) => match v.as_str() {
                Some("aligned") => Style::Aligned,
                Some("indented") => Style::Indented,
                Some("indented_relative_to_receiver") => Style::IndentedRelativeToReceiver,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        // `validate_config` raises a ValidationError: leave it to upstream.
        if style == Style::Aligned
            && cop_config
                .get("IndentationWidth")
                .is_some_and(|v| v.truthy())
        {
            return Err("IndentationWidth with EnforcedStyle aligned".into());
        }
        let own = int_param(cop_config.get("IndentationWidth"))?;
        let iw = config.for_cop("Layout/IndentationWidth");
        let base = int_param(iw.and_then(|c| c.get("Width")))?;
        let Some(base_width) = base else {
            return Err("Layout/IndentationWidth Width is not set".into());
        };
        let tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        let ruby = config.target_ruby_version();

        Ok(Box::new(Settings {
            style,
            width: own.unwrap_or(base_width),
            base_width,
            tabs,
            numblock: ruby >= 2.7,
            itblock: ruby >= 3.4,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(
            &file.source.raw,
            file.source.line_index(),
            &file.parse.node(),
            self,
        )
    }
}

// ---------------------------------------------------------------------------
// The Parser-shaped tree.

type Id = usize;
const NONE: Id = usize::MAX;
type Rg = (usize, usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum K {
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
    Other,
}

fn is_call(k: K) -> bool {
    matches!(k, K::Send | K::Csend)
}

fn is_any_block(k: K) -> bool {
    matches!(k, K::Block | K::Numblock | K::Itblock)
}

#[derive(Debug, Clone)]
struct PNode<'pr> {
    kind: K,
    start: usize,
    end: usize,
    parent: Id,
    children: Vec<Id>,
    // send / csend
    name: &'pr [u8],
    has_recv: bool,
    dot: Option<Rg>,
    selector: Option<Rg>,
    /// `loc.begin` / `loc.end` when they are parentheses.
    lparen: Option<Rg>,
    rparen: Option<Rg>,
    /// `setter_method?` (`loc.operator`).
    setter: bool,
    // any_block
    bopen: Rg,
    bclose: Rg,
    body: Option<Rg>,
    // begin
    paren: bool,
    // if / while / until / for / return
    ternary: bool,
    keyword: Option<Rg>,
    has_end: bool,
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

fn join(a: Rg, b: Rg) -> Rg {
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

// ---------------------------------------------------------------------------
// Quick check: is there any dotted call whose right-hand side begins a line?

struct Precheck<'a> {
    src: &'a [u8],
    found: bool,
}

/// `begins_its_line?` for a range starting at `pos`.
fn begins_line(src: &[u8], pos: usize) -> bool {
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

impl Precheck<'_> {
    fn call(&mut self, dot: Option<Location<'_>>, msg: Option<Location<'_>>) {
        if self.found {
            return;
        }
        let Some(d) = dot else { return };
        let ds = d.start() as usize;
        if begins_line(self.src, ds)
            || msg.is_some_and(|m| begins_line(self.src, m.start() as usize))
        {
            self.found = true;
        }
    }
}

impl<'pr> Visit<'pr> for Precheck<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.call(node.call_operator_loc(), node.message_loc());
        ruby_prism::visit_call_node(self, node);
    }
    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        self.call(node.call_operator_loc(), node.message_loc());
        ruby_prism::visit_call_operator_write_node(self, node);
    }
    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        self.call(node.call_operator_loc(), node.message_loc());
        ruby_prism::visit_call_or_write_node(self, node);
    }
    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        self.call(node.call_operator_loc(), node.message_loc());
        ruby_prism::visit_call_and_write_node(self, node);
    }
    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.call(Some(node.call_operator_loc()), Some(node.message_loc()));
        ruby_prism::visit_call_target_node(self, node);
    }
}

// ---------------------------------------------------------------------------
// The cop.

const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

struct Cop<'a, 'pr> {
    t: &'a [PNode<'pr>],
    src: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    strings: &'a [Rg],
    /// `@base`
    base: Option<Rg>,
    /// `@column_delta`
    column_delta: i64,
    /// `@hash_pair_base_column` (never reset within a file).
    hash_pair_base_column: Option<i64>,
}

fn within(inner: Rg, outer: Rg) -> bool {
    inner.0 >= outer.0 && inner.1 <= outer.1
}

impl<'a, 'pr> Cop<'a, 'pr> {
    fn kind(&self, n: Id) -> K {
        self.t[n].kind
    }

    fn parent(&self, n: Id) -> Option<Id> {
        let p = self.t[n].parent;
        (p != NONE).then_some(p)
    }

    fn ancestors(&self, n: Id) -> impl Iterator<Item = Id> + '_ {
        std::iter::successors(self.parent(n), move |&p| self.parent(p))
    }

    fn range(&self, n: Id) -> Rg {
        (self.t[n].start, self.t[n].end)
    }

    fn line(&self, pos: usize) -> usize {
        self.idx.line_of(pos)
    }

    fn col(&self, pos: usize) -> i64 {
        self.idx.line_col(pos).1 as i64
    }

    fn first_line(&self, n: Id) -> usize {
        self.line(self.t[n].start)
    }

    fn last_line(&self, n: Id) -> usize {
        self.line(self.t[n].end)
    }

    fn text(&self, r: Rg) -> &'a [u8] {
        &self.src[r.0..r.1]
    }

    /// `Node#receiver` / `SendNode#receiver`.
    fn receiver(&self, n: Id) -> Option<Id> {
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

    fn send_node(&self, b: Id) -> Option<Id> {
        self.t[b].children.first().copied()
    }

    fn block_node(&self, s: Id) -> Option<Id> {
        let p = self.parent(s)?;
        (is_any_block(self.kind(p)) && self.send_node(p) == Some(s)).then_some(p)
    }

    fn unwrap_block(&self, n: Option<Id>) -> Option<Id> {
        let n = n?;
        if is_any_block(self.kind(n)) {
            self.send_node(n)
        } else {
            Some(n)
        }
    }

    fn dot(&self, n: Id) -> Option<Rg> {
        if is_call(self.kind(n)) {
            self.t[n].dot
        } else {
            None
        }
    }

    fn selector(&self, n: Id) -> Option<Rg> {
        if is_call(self.kind(n)) {
            self.t[n].selector
        } else {
            None
        }
    }

    fn args(&self, n: Id) -> &'a [Id] {
        let node = &self.t[n];
        let skip = usize::from(node.has_recv).min(node.children.len());
        &node.children[skip..]
    }

    fn setter(&self, n: Id) -> bool {
        is_call(self.kind(n)) && self.t[n].setter
    }

    fn assignment_method(&self, n: Id) -> bool {
        let name = self.t[n].name;
        !COMPARISON_OPERATORS.contains(&name) && name.ends_with(b"=")
    }

    fn block_multiline(&self, b: Id) -> bool {
        self.line(self.t[b].bopen.0) != self.line(self.t[b].bclose.0)
    }

    fn grouped_expression(&self, n: Id) -> bool {
        self.kind(n) == K::Begin && self.t[n].paren
    }

    fn inside_arg_list_parentheses(&self, node: Id, a: Id) -> bool {
        if self.kind(a) != K::Send {
            return false;
        }
        let (Some(lp), Some(rp)) = (self.t[a].lparen, self.t[a].rparen) else {
            return false;
        };
        let r = self.range(node);
        r.0 > lp.0 && r.1 < rp.1
    }

    fn inside_body(&self, a: Id, child: Id) -> bool {
        match self.kind(a) {
            K::Block | K::Numblock | K::Itblock => self.send_node(a) != Some(child),
            K::If => !self.t[a].ternary,
            K::Kwbegin | K::While | K::Until | K::For => true,
            _ => false,
        }
    }

    fn find_pair_ancestor(&self, node: Id) -> Option<Id> {
        let mut child = node;
        for a in self.ancestors(node) {
            if self.kind(a) == K::Pair {
                return Some(a);
            }
            if self.grouped_expression(a) || self.inside_arg_list_parentheses(node, a) {
                break;
            }
            if self.inside_body(a, child) {
                break;
            }
            child = a;
        }
        None
    }

    fn find_base_receiver(&self, mut n: Id) -> Id {
        while let Some(r) = self.receiver(n) {
            n = r;
        }
        n
    }

    fn left_hand_side(&self, mut lhs: Id) -> Id {
        while let Some(p) = self.parent(lhs) {
            if is_call(self.kind(p)) && self.t[p].dot.is_some() && !self.assignment_method(p) {
                lhs = p;
            } else {
                break;
            }
        }
        lhs
    }

    fn right_hand_side(&self, n: Id) -> Option<Rg> {
        let dot = self.t[n].dot?;
        let sel = self.t[n].selector;
        let d = self.text(dot);
        if let Some(sel) = sel {
            if (d == b"." || d == b"&.") && self.line(dot.0) == self.line(sel.0) {
                return Some(join(dot, sel));
            }
            return Some(sel);
        }
        if self.t[n].name == b"call" {
            // `dot.join(loc.begin)`; upstream raises without a begin.
            return self.t[n].lparen.map(|b| join(dot, b));
        }
        None
    }

    fn begins_its_line(&self, r: Rg) -> bool {
        begins_line(self.src, r.0)
    }

    /// `indentation(node)`: the column of the first non-blank character of
    /// the node's first line.
    fn indentation(&self, n: Id) -> i64 {
        let start = self.t[n].start;
        let ls = self.idx.line_start(self.line(start));
        let mut i = ls;
        while i < self.src.len() && matches!(self.src[i], b' ' | b'\t' | b'\r' | b'\x0b' | b'\x0c')
        {
            i += 1;
        }
        self.col(i)
    }

    fn calc(&mut self, rhs: Rg, correct: i64) -> Option<Rg> {
        self.column_delta = correct - self.col(rhs.0);
        (self.column_delta != 0).then_some(rhs)
    }

    fn offending_range(&mut self, node: Id, lhs: Id, rhs: Rg) -> Option<Rg> {
        if !self.begins_its_line(rhs) {
            return None;
        }
        let pair = self.find_pair_ancestor(node);
        if let Some(p) = pair {
            if self.cfg.style == Style::Aligned {
                return self.check_hash_pair_indentation(node, lhs, rhs);
            }
            if self.cfg.style == Style::Indented
                && self.kind(self.find_base_receiver(node)) == K::Hash
            {
                return self.check_hash_pair_indented_style(rhs, p);
            }
            if self.inside_multiline_chain_arg(node)? {
                return None;
            }
        } else if self.not_for_this_cop(node) {
            return None;
        }
        self.check_regular_indentation(node, lhs, rhs)
    }

    fn check_hash_pair_indented_style(&mut self, rhs: Rg, pair: Id) -> Option<Rg> {
        let key = *self.t[pair].children.first()?;
        let key_col = self.col(self.t[key].start);
        let w = self.cfg.width;
        self.hash_pair_base_column = Some(key_col + w);
        self.calc(rhs, key_col + 2 * w)
    }

    fn check_hash_pair_indentation(&mut self, node: Id, lhs: Id, rhs: Rg) -> Option<Rg> {
        self.base = self.find_hash_pair_alignment_base(node)?;
        if self.base.is_none() && self.inside_multiline_chain_arg(node)? {
            return None;
        }
        if self.base.is_none() {
            self.base = Some(
                self.first_dot_alignment_base(node, rhs)?
                    .unwrap_or_else(|| self.range(lhs)),
            );
        }
        if self.aligned_with_first_line_dot(node, rhs)? {
            return None;
        }
        let base_col = self.col(self.base?.0);
        self.calc(rhs, base_col)
    }

    /// `Some(None)` is upstream's `nil`; `None` is a path where upstream
    /// raises.
    fn find_hash_pair_alignment_base(&self, node: Id) -> Option<Option<Rg>> {
        let br = self.find_base_receiver(self.receiver(node)?);
        if self.kind(br) != K::Hash {
            return Some(None);
        }
        let fc = self.first_call_has_a_dot(node)?;
        Some(Some(self.dot_with_method_name(fc)?))
    }

    fn starts_with_dot(&self, rhs: Rg) -> bool {
        let s = self.text(rhs);
        s.starts_with(b".") || s.starts_with(b"&.")
    }

    fn first_dot_alignment_base(&self, node: Id, rhs: Rg) -> Option<Option<Rg>> {
        if !self.starts_with_dot(rhs) {
            return Some(None);
        }
        let fc = self.first_call_has_a_dot(node)?;
        let Some(dot) = self.dot(fc) else {
            return Some(None);
        };
        if fc == node {
            return Some(None);
        }
        if let Some(b) = self.after_multiline_block_base(fc, node)? {
            return Some(Some(b));
        }
        let recv = self.receiver(fc)?;
        if self.line(dot.0) != self.line(self.t[recv].start) {
            return Some(None);
        }
        Some(Some(self.dot_with_method_name(fc)?))
    }

    fn after_multiline_block_base(&self, fc: Id, node: Id) -> Option<Option<Rg>> {
        let Some(bn) = self.block_node(fc) else {
            return Some(None);
        };
        if !self.block_multiline(bn) {
            return Some(None);
        }
        let Some(after) = self.parent(bn) else {
            return Some(None);
        };
        if !(is_call(self.kind(after)) && self.t[after].dot.is_some() && after != node) {
            return Some(None);
        }
        Some(Some(self.dot_with_method_name(after)?))
    }

    /// `None` when upstream raises.
    fn inside_multiline_chain_arg(&self, node: Id) -> Option<bool> {
        let Some(ec) = self.find_enclosing_chain_call(node)? else {
            return Some(false);
        };
        let Some(sel) = self.selector(ec) else {
            return Some(true);
        };
        let recv = self.receiver(ec)?;
        Some(self.line(sel.0) != self.line(self.t[recv].start))
    }

    fn find_enclosing_chain_call(&self, node: Id) -> Option<Option<Id>> {
        let pair = self.find_pair_ancestor(node)?;
        let hash = self.parent(pair)?;
        let Some(call) = self.parent(hash) else {
            return Some(None);
        };
        let ok = is_call(self.kind(call))
            && self.receiver(call) != Some(hash)
            && self.t[call].dot.is_some();
        Some(ok.then_some(call))
    }

    fn aligned_with_first_line_dot(&self, node: Id, rhs: Rg) -> Option<bool> {
        if !self.starts_with_dot(rhs) {
            return Some(false);
        }
        let fc = self.first_call_has_a_dot(node)?;
        if Some(fc) == self.receiver(node) {
            return Some(false);
        }
        let dot = self.dot(fc)?;
        Some(self.line(dot.0) == self.first_line(node) && self.col(dot.0) == self.col(rhs.0))
    }

    fn check_regular_indentation(&mut self, node: Id, lhs: Id, rhs: Rg) -> Option<Rg> {
        self.base = self.alignment_base(node, rhs)?;
        let correct = match self.base {
            Some(b) => {
                let mut parent = self.parent(node);
                if let Some(p) = parent
                    && is_any_block(self.kind(p))
                {
                    parent = self.parent(p);
                }
                self.col(b.0) + self.extra_indentation(parent)
            }
            None => self.indentation(lhs) + self.correct_indentation(node),
        };
        self.calc(rhs, correct)
    }

    fn extra_indentation(&self, parent: Option<Id>) -> i64 {
        if self.cfg.style != Style::IndentedRelativeToReceiver {
            return 0;
        }
        match parent.map(|p| self.kind(p)) {
            Some(K::Splat) => self.cfg.width - 1,
            Some(K::Kwsplat) => self.cfg.width - 2,
            _ => self.cfg.width,
        }
    }

    fn correct_indentation(&self, node: Id) -> i64 {
        match self.kw_node_with_special_indentation(node) {
            Some(kw) if !self.postfix_conditional(kw) => self.cfg.width + self.cfg.base_width,
            _ => self.cfg.width,
        }
    }

    fn postfix_conditional(&self, n: Id) -> bool {
        if self.kind(n) != K::If || self.t[n].ternary || self.t[n].has_end {
            return false;
        }
        let kw = self.t[n].keyword.map(|k| self.text(k));
        matches!(kw, Some(b"if") | Some(b"unless"))
    }

    fn indented_keyword_expression(&self, n: Id) -> Option<Id> {
        let c = &self.t[n].children;
        if self.kind(n) == K::For {
            c.get(1).copied()
        } else {
            c.first().copied()
        }
    }

    fn kw_node_with_special_indentation(&self, node: Id) -> Option<Id> {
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

    fn part_of_assignment_rhs(&self, node: Id, cand: Rg) -> Option<Id> {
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

    fn assignment_rhs(&self, n: Id) -> Option<Id> {
        match self.kind(n) {
            K::Send | K::Csend => self.args(n).last().copied(),
            _ => self.t[n].children.last().copied(),
        }
    }

    fn not_for_this_cop(&self, node: Id) -> bool {
        self.ancestors(node)
            .any(|a| self.grouped_expression(a) || self.inside_arg_list_parentheses(node, a))
    }

    /// `Some(None)` is upstream's `nil`; `None` is a path where upstream
    /// raises.
    fn alignment_base(&self, node: Id, rhs: Rg) -> Option<Option<Rg>> {
        match self.cfg.style {
            Style::Aligned => {
                if let Some(b) = self.semantic_alignment_base(node, rhs)? {
                    return Some(Some(b));
                }
                Some(self.syntactic_alignment_base(node, rhs))
            }
            Style::IndentedRelativeToReceiver => Some(Some(self.receiver_alignment_base(node)?)),
            Style::Indented => Some(None),
        }
    }

    fn syntactic_alignment_base(&self, node: Id, rhs: Rg) -> Option<Rg> {
        if let Some(kw) = self.kw_node_with_special_indentation(node) {
            return self.indented_keyword_expression(kw).map(|e| self.range(e));
        }
        if let Some(a) = self.part_of_assignment_rhs(node, rhs) {
            return self.assignment_rhs(a).map(|e| self.range(e));
        }
        self.operation_rhs(node)
    }

    fn operation_rhs(&self, node: Id) -> Option<Rg> {
        let recv = self.receiver(node)?;
        let rr = self.range(recv);
        let op = self.ancestors(recv).find(|&a| {
            self.kind(a) == K::Send
                && OPERATOR_METHODS.contains(&self.t[a].name)
                && self
                    .args(a)
                    .first()
                    .is_some_and(|&f| within(rr, self.range(f)))
        })?;
        Some(self.range(self.args(op)[0]))
    }

    fn semantic_alignment_base(&self, node: Id, rhs: Rg) -> Option<Option<Rg>> {
        if !self.starts_with_dot(rhs) {
            return Some(None);
        }
        let Some(n) = self.semantic_alignment_node(node)? else {
            return Some(None);
        };
        match (self.selector(n), self.dot(n)) {
            (Some(sel), Some(dot)) => Some(Some(join(dot, sel))),
            _ => Some(None),
        }
    }

    fn receiver_alignment_base(&self, node: Id) -> Option<Rg> {
        if let Some(b) = self.find_hash_method_base_in_receiver_chain(node)? {
            return Some(b);
        }
        let fc = self.first_call_has_a_dot(node)?;
        Some(self.range(self.receiver(fc)?))
    }

    fn find_hash_method_base_in_receiver_chain(&self, node: Id) -> Option<Option<Rg>> {
        let mut rc = self.unwrap_block(self.receiver(node));
        while let Some(c) = rc {
            if !is_call(self.kind(c)) {
                break;
            }
            let br = self.unwrap_block(self.receiver(c));
            let hash = br.is_some_and(|b| self.kind(b) == K::Hash);
            if hash || self.method_on_receiver_last_line(c, br, K::Begin) {
                return Some(Some(self.dot_with_method_name(c)?));
            }
            rc = br;
        }
        Some(None)
    }

    fn dot_with_method_name(&self, n: Id) -> Option<Rg> {
        let dot = self.dot(n)?;
        let other = self.t[n].selector.or(self.t[n].lparen)?;
        Some(join(dot, other))
    }

    fn method_on_receiver_last_line(&self, n: Id, br: Option<Id>, kind: K) -> bool {
        let Some(br) = br else { return false };
        let Some(dot) = self.dot(n) else { return false };
        self.line(dot.0) == self.line(self.t[br].end) && self.kind(br) == kind
    }

    fn argument_in_method_call(&self, node: Id) -> bool {
        let r = self.range(node);
        for a in self.ancestors(node) {
            match self.kind(a) {
                K::Block => return false,
                K::Send => {
                    if self.setter(a) || self.t[a].rparen.is_none() {
                        continue;
                    }
                    if self.args(a).iter().any(|&arg| within(r, self.range(arg))) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn semantic_alignment_node(&self, node: Id) -> Option<Option<Id>> {
        if self.argument_in_method_call(node) {
            return Some(None);
        }
        if let Some(a) = self.get_dot_right_above(node) {
            return Some(Some(a));
        }
        if let Some(a) = self.find_multiline_block_chain_node(node)? {
            return Some(Some(a));
        }
        self.first_call_alignment_node(node)
    }

    fn first_call_alignment_node(&self, node: Id) -> Option<Option<Id>> {
        let n = self.first_call_has_a_dot(node)?;
        let br = self.find_base_receiver(n);
        if self.method_on_receiver_last_line(n, Some(br), K::Array) {
            return Some(Some(n));
        }
        let dot = self.dot(n)?;
        if self.line(dot.0) != self.first_line(n) {
            return Some(None);
        }
        if self.method_on_receiver_last_line(n, Some(br), K::Begin) {
            return Some(None);
        }
        Some(Some(n))
    }

    fn get_dot_right_above(&self, node: Id) -> Option<Id> {
        let nd = self.t[node].dot?;
        let (line, col) = (self.line(nd.0), self.col(nd.0));
        self.ancestors(node).find(|&a| {
            self.dot(a)
                .is_some_and(|d| self.line(d.0) + 1 == line && self.col(d.0) == col)
        })
    }

    fn find_multiline_block_chain_node(&self, node: Id) -> Option<Option<Id>> {
        if self.block_node(node).is_some() {
            self.find_continuation_node(node)
        } else {
            self.handle_descendant_block(node)
        }
    }

    fn single_line_block_receiver(&self, r: Id) -> bool {
        is_any_block(self.kind(r)) && !self.block_multiline(r)
    }

    fn find_continuation_node(&self, node: Id) -> Option<Option<Id>> {
        let r = self.receiver(node)?;
        if self.single_line_block_receiver(r) {
            return Some(Some(self.leftmost_call_on_same_line(r)?));
        }
        let Some(dot) = self.dot(r) else {
            return Some(None);
        };
        let rr = self.receiver(r)?;
        if self.kind(rr) == K::Begin && !self.block_multiline(self.block_node(node)?) {
            return Some(Some(r));
        }
        if self.line(dot.0) <= self.last_line(rr) {
            return Some(None);
        }
        Some(Some(r))
    }

    fn leftmost_call_on_same_line(&self, n: Id) -> Option<Id> {
        let mut cur = self.unwrap_block(Some(n))?;
        while let Some(r) = self.unwrap_block(self.receiver(cur)) {
            let Some(rd) = self.dot(r) else { break };
            let cd = self.t[cur].dot?;
            if self.line(rd.0) != self.line(cd.0) {
                break;
            }
            cur = r;
        }
        Some(cur)
    }

    fn first_descendant_block(&self, n: Id) -> Option<Id> {
        let mut stack: Vec<Id> = self.t[n].children.iter().rev().copied().collect();
        while let Some(c) = stack.pop() {
            if is_any_block(self.kind(c)) {
                return Some(c);
            }
            stack.extend(self.t[c].children.iter().rev().copied());
        }
        None
    }

    fn handle_descendant_block(&self, node: Id) -> Option<Option<Id>> {
        let r = self.receiver(node)?;
        if self.single_line_block_receiver(r) {
            return Some(Some(self.leftmost_call_on_same_line(r)?));
        }
        let Some(bn) = self.first_descendant_block(node) else {
            return Some(None);
        };
        if !self.block_multiline(bn) {
            return Some(None);
        }
        if is_call(self.kind(r)) {
            Some(Some(r))
        } else {
            Some(self.parent(bn))
        }
    }

    fn first_call_has_a_dot(&self, node: Id) -> Option<Id> {
        let base = self.find_base_receiver(node);
        let mut n = self.parent(base)?;
        while self.dot(n).is_none() {
            n = self.parent(n)?;
        }
        Some(n)
    }

    // -- messages

    fn message(&self, node: Id, lhs: Id, rhs: Rg) -> String {
        let rhs_src = String::from_utf8_lossy(self.text(rhs));
        if let Some(base) = self.base {
            let src = self.text(base);
            // `@base.source[/[^\n]*/]`, in the CRLF-normalised buffer.
            let first = match src.iter().position(|&b| b == b'\n') {
                Some(i) => src[..i].strip_suffix(b"\r").unwrap_or(&src[..i]),
                None => src,
            };
            let base_src = String::from_utf8_lossy(first);
            let line = self.line(base.0) + 1;
            match self.cfg.style {
                Style::IndentedRelativeToReceiver => {
                    return format!(
                        "Indent `{rhs_src}` {} spaces more than `{base_src}` on line {line}.",
                        self.cfg.width
                    );
                }
                Style::Aligned => {
                    return format!("Align `{rhs_src}` with `{base_src}` on line {line}.");
                }
                Style::Indented => {}
            }
        }
        let (used, expected) = match self.hash_pair_base_column {
            Some(c) => (self.col(rhs.0) - c, self.cfg.width),
            None => (
                self.col(rhs.0) - self.indentation(lhs),
                self.correct_indentation(node),
            ),
        };
        let what = self.operation_description(node, rhs);
        format!("Use {expected} (not {used}) spaces for indenting {what} spanning multiple lines.")
    }

    fn operation_description(&self, node: Id, rhs: Rg) -> String {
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

    // -- autocorrect

    fn autocorrect(&self, node: Id, rhs: Rg) -> Vec<Edit> {
        let mut edits = vec![];
        if self.cfg.tabs {
            return edits;
        }
        let delta = self.column_delta;
        match self.block_node(node) {
            Some(bn) => {
                let selector_line = self.line(rhs.0);
                self.correct_range(self.line_range(selector_line), delta, &mut edits);
                let mut lines: Vec<usize> = match self.t[bn].body {
                    Some(b) => (self.line(b.0)..=self.line(b.1)).collect(),
                    None => vec![],
                };
                let end_line = self.line(self.t[bn].bclose.0);
                if !lines.contains(&end_line) {
                    lines.push(end_line);
                }
                for l in lines {
                    if l != selector_line {
                        self.correct_range(self.line_range(l), delta, &mut edits);
                    }
                }
            }
            None => self.correct_range(rhs, delta, &mut edits),
        }
        edits.sort_by_key(|e| (e.begin, e.end));
        edits
    }

    /// `Buffer#line_range` of the 0-based line: the line without its break.
    fn line_range(&self, line: usize) -> Rg {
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

    /// `AlignmentCorrector.correct` for a range on one line.
    fn correct_range(&self, expr: Rg, delta: i64, edits: &mut Vec<Edit>) {
        if expr.0 >= expr.1 {
            return; // `"".each_line` yields nothing
        }
        let lb = expr.0;
        let abs = delta.unsigned_abs() as usize;
        let range = if delta > 0 {
            (lb, lb)
        } else if self.src.get(lb) == Some(&b' ') {
            (lb, (lb + abs).min(self.src.len()))
        } else {
            (lb.saturating_sub(abs), lb)
        };
        if self.strings.iter().any(|&t| within(range, t)) {
            return;
        }
        if delta > 0 {
            if self.src.get(lb) != Some(&b'\n') {
                edits.push(Edit {
                    begin: lb,
                    end: lb,
                    replacement: vec![b' '; abs],
                    replacement_json: None,
                });
            }
        } else if range.0 < range.1
            && self.src[range.0..range.1]
                .iter()
                .all(|&b| b == b' ' || b == b'\t')
        {
            edits.push(Edit {
                begin: range.0,
                end: range.1,
                replacement: vec![],
                replacement_json: None,
            });
        }
    }
}

/// Runs the cop over one parsed file.
pub fn check(src: &[u8], idx: &LineIndex, root: &Node<'_>, cfg: &Settings) -> Vec<Offense> {
    let mut pre = Precheck { src, found: false };
    pre.visit(root);
    if !pre.found {
        return vec![];
    }
    let mut b = Builder {
        src,
        nodes: Vec::new(),
        stack: Vec::new(),
        pending: HashMap::new(),
        strings: Vec::new(),
        match_call: None,
        numblock: cfg.numblock,
        itblock: cfg.itblock,
    };
    b.visit(root);
    let mut cop = Cop {
        t: &b.nodes,
        src,
        idx,
        cfg,
        strings: &b.strings,
        base: None,
        column_delta: 0,
        hash_pair_base_column: None,
    };
    let mut offenses = vec![];
    for n in 0..cop.t.len() {
        let node = &cop.t[n];
        if !is_call(node.kind) || !node.has_recv || node.name == b"[]" || node.dot.is_none() {
            continue;
        }
        let Some(recv) = cop.receiver(n) else {
            continue;
        };
        let lhs = cop.left_hand_side(recv);
        let Some(rhs) = cop.right_hand_side(n) else {
            continue;
        };
        let Some(range) = cop.offending_range(n, lhs, rhs) else {
            continue;
        };
        let message = cop.message(n, lhs, rhs);
        let edits = cop.autocorrect(n, range);
        offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: range.0,
            end: range.1,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
    }
    offenses
}

#[cfg(test)]
mod tests {
    use super::*;

    fn settings(style: Style) -> Settings {
        Settings {
            style,
            width: 2,
            base_width: 2,
            tabs: false,
            numblock: true,
            itblock: false,
        }
    }

    fn run(src: &str, style: Style) -> Vec<(String, usize, usize, Vec<Edit>)> {
        let idx = LineIndex::new(src.as_bytes());
        let result = ruby_prism::parse(src.as_bytes());
        check(src.as_bytes(), &idx, &result.node(), &settings(style))
            .into_iter()
            .map(|o| (o.message, o.begin, o.end, o.edits))
            .collect()
    }

    #[test]
    fn aligned_chain() {
        let offs = run("a.b\n.c\n", Style::Aligned);
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].0, "Align `.c` with `.b` on line 1.");
        assert_eq!((offs[0].1, offs[0].2), (4, 6));
        assert_eq!(offs[0].3.len(), 1);
        assert_eq!((offs[0].3[0].begin, offs[0].3[0].end), (4, 4));
        assert_eq!(offs[0].3[0].replacement, b" ");
        assert!(run("a.b\n .c\n", Style::Aligned).is_empty());
    }

    #[test]
    fn indented_chain() {
        let offs = run("x = a\n      .b\n", Style::Indented);
        assert_eq!(offs.len(), 1);
        assert_eq!(
            offs[0].0,
            "Use 2 (not 6) spaces for indenting an expression in an assignment spanning multiple lines."
        );
        assert!(run("x = a\n  .b\n", Style::Indented).is_empty());
    }

    #[test]
    fn parenthesized_is_skipped() {
        assert!(run("(a.\n b)\n", Style::Aligned).is_empty());
    }
}
