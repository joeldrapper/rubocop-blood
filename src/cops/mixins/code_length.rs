//! The `CodeLength` mixin and `Metrics::Utils::CodeLengthCalculator`
//! shared by `Metrics/MethodLength`, `Metrics/BlockLength`,
//! `Metrics/ClassLength` and `Metrics/ModuleLength`
//! (`lib/rubocop/cop/mixin/code_length.rb` and
//! `lib/rubocop/cop/metrics/utils/code_length_calculator.rb` in rubocop
//! 1.92.3).
//!
//! Upstream counts lines of source text, but which text depends on the
//! Parser gem's AST: the range of a node's `body`, the descendants a
//! heredoc search and `CountAsOne` folding visit, and the last line of
//! those descendants. [`PN`] is a view of Prism's tree as the Parser nodes
//! those computations look at. Quirks reproduced:
//!
//! * A body's lines are `body.source.lines`: from the body's first column,
//!   so a heredoc body after the body's last line is not counted. When the
//!   body has a heredoc descendant they are whole lines from the body's
//!   first line to the last line of any descendant (a heredoc's
//!   terminator): the body's own last line is not one of them, so the `end`
//!   of a body that is a single `if`, or the `]` of an array, drop out.
//! * `class`/`module` bodies are counted by line number, reading
//!   `processed_source[line]` with 1-based numbers: every line read is the
//!   one after the line meant (the class's `end` line included, its first
//!   body line never), while inner classes and modules are excluded by
//!   their real line numbers. A module whose body is a single class or
//!   module counts 0.
//! * Folding (`CountAsOne`) starts at the node's own children, so arrays,
//!   hashes and calls in a method's parameters, a block's send and a
//!   class's superclass are folded too (subtracting lines never counted).
//!   Any `str`/`dstr` stops the search when heredocs fold, any send when
//!   calls fold, and `rescue A, B` has an exception `array`.
//! * `ClassLength` checks `sclass` only outside every `class`, but also any
//!   `Class.new`/`Struct.new` block, `class` or `sclass` assigned to a
//!   constant (`A = ...`, `A ||= ...`, `A, B = ...`); `ModuleLength` only
//!   `A = Module.new do ... end` (no scope, no arguments), reported at the
//!   constant's name.
//! * An `xstr` heredoc is `heredoc?`: in a body with a `str` heredoc it
//!   reaches its terminator's line even when empty.
//! * `MethodLength` on `define_method(nil)` (or `true`, `false`) raises
//!   `NoMethodError` (`value`), and on a number when there are
//!   `AllowedPatterns` raises `TypeError` (`Regexp#match?`): reproduced as
//!   cop errors, with no offense.

use super::allowed_methods::AllowedMethods;
use super::method_complexity::{opening_interpolates, splits_lines};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::cops::util as shapes;
use crate::offense::{Offense, Severity};
use crate::source::LineIndex;
use ruby_prism::*;
use std::collections::HashSet;

/// Which of the four cops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Method,
    Block,
    Class,
    Module,
}

impl Kind {
    fn label(self) -> &'static str {
        match self {
            Kind::Method => "Method",
            Kind::Block => "Block",
            Kind::Class => "Class",
            Kind::Module => "Module",
        }
    }
}

/// `CountAsOne`, normalized.
#[derive(Clone, Copy, Default, Debug)]
struct Fold {
    array: bool,
    hash: bool,
    heredoc: bool,
    call: bool,
}

impl Fold {
    fn any(self) -> bool {
        self.array || self.hash || self.heredoc || self.call
    }
}

pub struct Configured {
    kind: Kind,
    name: &'static str,
    max: i64,
    count_comments: bool,
    fold: Fold,
    allowed: AllowedMethods,
}

pub fn configure(
    kind: Kind,
    name: &'static str,
    cop_config: &CopConfig,
    _config: &Config,
) -> Result<Box<dyn crate::cops::ConfiguredCop>, String> {
    let max = match cop_config.get("Max") {
        Some(Value::Int(i)) => *i,
        other => return Err(format!("unsupported Max {other:?}")),
    };
    let count_comments = cop_config.get("CountComments").is_some_and(Value::truthy);
    let mut fold = Fold::default();
    for v in cop_config
        .get("CountAsOne")
        .map(Value::to_array)
        .unwrap_or_default()
    {
        // `Array(cop_config['CountAsOne']).map(&:to_sym)`; anything else
        // makes the calculator raise, which the bridge reproduces.
        let s = match &v {
            Value::Str(s) | Value::Sym(s) => s.as_str(),
            other => return Err(format!("unsupported CountAsOne entry {}", other.inspect())),
        };
        match s {
            "array" => fold.array = true,
            "hash" => fold.hash = true,
            "heredoc" => fold.heredoc = true,
            "method_call" => fold.call = true,
            other => return Err(format!("unknown foldable type {other}")),
        }
    }
    let allowed = match kind {
        Kind::Method | Kind::Block => AllowedMethods::from_config(cop_config)?,
        Kind::Class | Kind::Module => AllowedMethods::default(),
    };
    // `define_method(1)` compares `1.to_s` with `AllowedMethods`; an entry
    // that could be a number's `to_s` is left to the bridge.
    if kind == Kind::Method
        && allowed
            .methods()
            .iter()
            .any(|m| m.starts_with(|c: char| c.is_ascii_digit() || c == '-'))
    {
        return Err("AllowedMethods entry that looks like a number".into());
    }
    Ok(Box::new(Configured {
        kind,
        name,
        max,
        count_comments,
        fold,
        allowed,
    }))
}

impl crate::cops::ConfiguredCop for Configured {
    fn investigate(&self, file: &crate::cops::FileContext<'_>) -> Vec<Offense> {
        let calc = Calc {
            src: &file.source.raw,
            idx: file.source.line_index(),
            count_comments: self.count_comments,
            fold: self.fold,
            prism: file.config.parser_engine() == "parser_prism",
            legacy_static_regexp: file.config.parser_engine() == "parser_whitequark"
                && file.config.target_ruby_version() < 3.3,
        };
        let mut finder = Finder {
            cop: self,
            file,
            calc: &calc,
            class_depth: 0,
            offenses: vec![],
            seen: HashSet::new(),
        };
        finder.visit(&file.parse.node());
        finder.offenses
    }
}

// The Parser view.

/// A Parser node, as a view of the Prism nodes it is made of.
enum PN<'pr> {
    /// A Prism node with the same range and (flattening statements,
    /// arguments and `else` clauses) the same children.
    Node(Node<'pr>),
    /// Two or more statements: an implicit `begin`.
    Stmts(StatementsNode<'pr>),
    /// The `rescue` node of a `begin` (clauses and `else`, no `ensure`).
    Rescue(BeginNode<'pr>),
    /// The `ensure` node of a `begin`.
    Ensure(BeginNode<'pr>),
    /// One `rescue` clause.
    Resbody(RescueNode<'pr>),
    /// The exception list of a `rescue` clause: an `array`.
    ExcList(RescueNode<'pr>),
    /// The `send` of a call with a literal block.
    SendPart(CallNode<'pr>),
    /// The `super`/`zsuper` of a `super` with a literal block.
    SuperPart(Node<'pr>),
    /// The `lambda` of `-> {}`.
    LambdaOp(LambdaNode<'pr>),
    /// The `send` target of a shorthand or multiple assignment to an
    /// attribute or index (`a.b += 1`, `a[i] ||= 1`, `a.b, c = ...`).
    VSend(Node<'pr>),
    /// An `elsif` branch: an `if` without an `end`.
    Elsif(IfNode<'pr>),
    When(WhenNode<'pr>),
    In(InNode<'pr>),
}

fn loc_range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn node_range(n: &Node<'_>) -> (usize, usize) {
    loc_range(&n.location())
}

/// `None`, a statement, or an implicit `begin`.
fn stmts_pn(s: Option<StatementsNode<'_>>) -> Option<PN<'_>> {
    let s = s?;
    let body = s.body();
    match body.len() {
        0 => None,
        1 => body.iter().next().map(PN::Node),
        _ => Some(PN::Stmts(s)),
    }
}

/// The Parser body of a `def`, block, `class`, `module` or `sclass`.
fn body_pn(body: Option<Node<'_>>) -> Option<PN<'_>> {
    let body = body?;
    if let Some(s) = body.as_statements_node() {
        return stmts_pn(Some(s));
    }
    if let Some(b) = body.as_begin_node()
        && b.begin_keyword_loc().is_none()
    {
        if b.ensure_clause().is_some() {
            return Some(PN::Ensure(b));
        }
        if b.rescue_clause().is_some() {
            return Some(PN::Rescue(b));
        }
        return stmts_pn(b.statements());
    }
    Some(PN::Node(body))
}

/// Maps a Prism child to the Parser node it stands for.
fn map_child(c: Node<'_>) -> Option<PN<'_>> {
    match &c {
        Node::BeginNode { .. } if c.as_begin_node().unwrap().begin_keyword_loc().is_none() => {
            body_pn(Some(c))
        }
        Node::IfNode { .. } if is_elsif(&c.as_if_node().unwrap()) => {
            Some(PN::Elsif(c.as_if_node().unwrap()))
        }
        Node::WhenNode { .. } => Some(PN::When(c.as_when_node().unwrap())),
        Node::InNode { .. } => Some(PN::In(c.as_in_node().unwrap())),
        Node::RescueNode { .. } => Some(PN::Resbody(c.as_rescue_node().unwrap())),
        Node::CallTargetNode { .. } | Node::IndexTargetNode { .. } => Some(PN::VSend(c)),
        _ => Some(PN::Node(c)),
    }
}

fn is_elsif(n: &IfNode<'_>) -> bool {
    n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif")
}

fn stmts_end(s: &Option<StatementsNode<'_>>) -> Option<usize> {
    let s = s.as_ref()?;
    s.body().iter().last().map(|n| n.location().end() as usize)
}

fn stmts_start(s: &Option<StatementsNode<'_>>) -> Option<usize> {
    let s = s.as_ref()?;
    s.body()
        .iter()
        .next()
        .map(|n| n.location().start() as usize)
}

/// The rescue clauses of a `begin`, in order.
fn resbodies<'pr>(b: &BeginNode<'pr>) -> Vec<RescueNode<'pr>> {
    let mut out = vec![];
    let mut r = b.rescue_clause();
    while let Some(x) = r {
        r = x.subsequent();
        out.push(x);
    }
    out
}

/// `rescue_body_map`'s end.
fn resbody_end(r: &RescueNode<'_>) -> usize {
    if let Some(e) = stmts_end(&r.statements()) {
        return e;
    }
    if let Some(t) = r.then_keyword_loc() {
        return t.end() as usize;
    }
    if let Some(v) = r.reference() {
        return v.location().end() as usize;
    }
    if let Some(e) = r.exceptions().iter().last() {
        return e.location().end() as usize;
    }
    r.keyword_loc().end() as usize
}

/// `condition_map`'s end for an `elsif` (which has no `end` token).
fn elsif_end(n: &IfNode<'_>) -> usize {
    match n.subsequent() {
        Some(s) => {
            if let Some(e) = s.as_else_node() {
                stmts_end(&e.statements()).unwrap_or(e.else_keyword_loc().end() as usize)
            } else if let Some(i) = s.as_if_node() {
                elsif_end(&i)
            } else {
                s.location().end() as usize
            }
        }
        None => stmts_end(&n.statements())
            .or_else(|| n.then_keyword_loc().map(|t| t.end() as usize))
            .unwrap_or(n.predicate().location().end() as usize),
    }
}

/// `(start, end)` of the receiver/message part of a `VSend`.
fn vsend_range(n: &Node<'_>) -> (usize, usize) {
    let start = n.location().start() as usize;
    let end = match n {
        Node::CallOperatorWriteNode { .. } => {
            let w = n.as_call_operator_write_node().unwrap();
            w.message_loc()
                .map(|m| m.end())
                .unwrap_or(w.location().start())
        }
        Node::CallOrWriteNode { .. } => {
            let w = n.as_call_or_write_node().unwrap();
            w.message_loc()
                .map(|m| m.end())
                .unwrap_or(w.location().start())
        }
        Node::CallAndWriteNode { .. } => {
            let w = n.as_call_and_write_node().unwrap();
            w.message_loc()
                .map(|m| m.end())
                .unwrap_or(w.location().start())
        }
        Node::IndexOperatorWriteNode { .. } => n
            .as_index_operator_write_node()
            .unwrap()
            .closing_loc()
            .end(),
        Node::IndexOrWriteNode { .. } => n.as_index_or_write_node().unwrap().closing_loc().end(),
        Node::IndexAndWriteNode { .. } => n.as_index_and_write_node().unwrap().closing_loc().end(),
        Node::CallTargetNode { .. } => n.as_call_target_node().unwrap().message_loc().end(),
        Node::IndexTargetNode { .. } => n.as_index_target_node().unwrap().closing_loc().end(),
        _ => n.location().end(),
    } as usize;
    (start, end)
}

/// The receiver, arguments and block argument of a `VSend`.
fn vsend_parts<'pr>(n: &Node<'pr>, out: &mut Vec<Node<'pr>>) {
    fn args<'pr>(a: Option<ArgumentsNode<'pr>>, out: &mut Vec<Node<'pr>>) {
        if let Some(a) = a {
            out.extend(a.arguments().iter());
        }
    }
    match n {
        Node::CallOperatorWriteNode { .. } => {
            out.extend(n.as_call_operator_write_node().unwrap().receiver());
        }
        Node::CallOrWriteNode { .. } => out.extend(n.as_call_or_write_node().unwrap().receiver()),
        Node::CallAndWriteNode { .. } => {
            out.extend(n.as_call_and_write_node().unwrap().receiver());
        }
        Node::IndexOperatorWriteNode { .. } => {
            let w = n.as_index_operator_write_node().unwrap();
            out.extend(w.receiver());
            args(w.arguments(), out);
            out.extend(w.block().map(|b| b.as_node()));
        }
        Node::IndexOrWriteNode { .. } => {
            let w = n.as_index_or_write_node().unwrap();
            out.extend(w.receiver());
            args(w.arguments(), out);
            out.extend(w.block().map(|b| b.as_node()));
        }
        Node::IndexAndWriteNode { .. } => {
            let w = n.as_index_and_write_node().unwrap();
            out.extend(w.receiver());
            args(w.arguments(), out);
            out.extend(w.block().map(|b| b.as_node()));
        }
        Node::CallTargetNode { .. } => out.push(n.as_call_target_node().unwrap().receiver()),
        Node::IndexTargetNode { .. } => {
            let w = n.as_index_target_node().unwrap();
            out.push(w.receiver());
            args(w.arguments(), out);
            out.extend(w.block().map(|b| b.as_node()));
        }
        _ => {}
    }
}

/// The receiver, arguments and block argument of a call (its `send`).
fn send_parts<'pr>(c: &CallNode<'pr>, out: &mut Vec<Node<'pr>>) {
    out.extend(c.receiver());
    if let Some(a) = c.arguments() {
        out.extend(a.arguments().iter());
    }
    if let Some(b) = c.block()
        && b.as_block_argument_node().is_some()
    {
        out.push(b);
    }
}

fn super_block<'pr>(n: &Node<'pr>) -> Option<BlockNode<'pr>> {
    match n {
        Node::SuperNode { .. } => n
            .as_super_node()
            .unwrap()
            .block()
            .and_then(|b| b.as_block_node()),
        Node::ForwardingSuperNode { .. } => n.as_forwarding_super_node().unwrap().block(),
        _ => None,
    }
}

impl<'pr> PN<'pr> {
    /// The Parser node's source range.
    fn range(&self) -> (usize, usize) {
        match self {
            PN::Node(n) => node_range(n),
            PN::Stmts(s) => loc_range(&s.location()),
            PN::Rescue(b) => {
                let rs = resbodies(b);
                let start = stmts_start(&b.statements())
                    .unwrap_or_else(|| rs[0].keyword_loc().start() as usize);
                let end = match b.else_clause() {
                    Some(e) => {
                        stmts_end(&e.statements()).unwrap_or(e.else_keyword_loc().end() as usize)
                    }
                    None => resbody_end(rs.last().unwrap()),
                };
                (start, end)
            }
            PN::Ensure(b) => {
                let e = b.ensure_clause().unwrap();
                let start = if b.rescue_clause().is_some() {
                    PN::Rescue(b.as_node().as_begin_node().unwrap()).range().0
                } else {
                    stmts_start(&b.statements()).unwrap_or(e.ensure_keyword_loc().start() as usize)
                };
                let end =
                    stmts_end(&e.statements()).unwrap_or(e.ensure_keyword_loc().end() as usize);
                (start, end)
            }
            PN::Resbody(r) => (r.keyword_loc().start() as usize, resbody_end(r)),
            PN::ExcList(r) => {
                let ex = r.exceptions();
                let first = ex.iter().next().unwrap();
                let last = ex.iter().last().unwrap();
                (
                    first.location().start() as usize,
                    last.location().end() as usize,
                )
            }
            PN::SendPart(c) => shapes::send_range(c),
            PN::SuperPart(n) => match n.as_super_node() {
                Some(s) => {
                    let mut end = s.keyword_loc().end();
                    if let Some(a) = s.arguments() {
                        end = end.max(a.location().end());
                    }
                    if let Some(r) = s.rparen_loc() {
                        end = end.max(r.end());
                    }
                    (s.keyword_loc().start() as usize, end as usize)
                }
                None => loc_range(&n.as_forwarding_super_node().unwrap().keyword_loc()),
            },
            PN::LambdaOp(l) => loc_range(&l.operator_loc()),
            PN::VSend(n) => vsend_range(n),
            PN::Elsif(i) => (i.location().start() as usize, elsif_end(i)),
            PN::When(w) => {
                let end = stmts_end(&w.statements()).unwrap_or_else(|| {
                    w.conditions()
                        .iter()
                        .last()
                        .map(|c| c.location().end() as usize)
                        .unwrap_or(w.when_keyword_loc().end() as usize)
                });
                (w.when_keyword_loc().start() as usize, end)
            }
            PN::In(i) => {
                let end =
                    stmts_end(&i.statements()).unwrap_or(i.pattern().location().end() as usize);
                (i.in_keyword_loc().start() as usize, end)
            }
        }
    }

    /// The Parser node's children (only their ranges are used).
    fn children(&self, out: &mut Vec<PN<'pr>>) {
        match self {
            PN::Node(n) => node_children(n, out),
            PN::Stmts(s) => out.extend(s.body().iter().map(PN::Node)),
            PN::Rescue(b) => {
                out.extend(stmts_pn(b.statements()));
                out.extend(resbodies(b).into_iter().map(PN::Resbody));
                if let Some(e) = b.else_clause() {
                    out.extend(stmts_pn(e.statements()));
                }
            }
            PN::Ensure(b) => {
                if b.rescue_clause().is_some() {
                    out.push(PN::Rescue(b.as_node().as_begin_node().unwrap()));
                } else {
                    out.extend(stmts_pn(b.statements()));
                }
                out.extend(stmts_pn(b.ensure_clause().unwrap().statements()));
            }
            PN::Resbody(r) => {
                if !r.exceptions().is_empty() {
                    out.push(PN::ExcList(r.as_node().as_rescue_node().unwrap()));
                }
                out.extend(r.reference().map(PN::Node));
                out.extend(stmts_pn(r.statements()));
            }
            PN::ExcList(r) => out.extend(r.exceptions().iter().map(PN::Node)),
            PN::SendPart(c) => {
                let mut v = vec![];
                send_parts(c, &mut v);
                out.extend(v.into_iter().map(PN::Node));
            }
            PN::SuperPart(n) => {
                if let Some(a) = n.as_super_node().and_then(|s| s.arguments()) {
                    out.extend(a.arguments().iter().map(PN::Node));
                }
            }
            PN::LambdaOp(_) => {}
            PN::VSend(n) => {
                let mut v = vec![];
                vsend_parts(n, &mut v);
                out.extend(v.into_iter().map(PN::Node));
            }
            PN::Elsif(i) => {
                out.push(PN::Node(i.predicate()));
                out.extend(stmts_pn(i.statements()));
                if let Some(s) = i.subsequent() {
                    if let Some(e) = s.as_else_node() {
                        out.extend(stmts_pn(e.statements()));
                    } else {
                        out.extend(map_child(s));
                    }
                }
            }
            PN::When(w) => {
                out.extend(w.conditions().iter().map(PN::Node));
                out.extend(stmts_pn(w.statements()));
            }
            PN::In(i) => {
                out.push(PN::Node(i.pattern()));
                out.extend(stmts_pn(i.statements()));
            }
        }
    }

    /// Calls `f` with the Prism nodes whose subtrees hold this node's
    /// descendants (for a [`PN::Node`], the node itself).
    fn parts(&self, f: &mut dyn FnMut(&Node<'pr>)) {
        let mut each = |v: Vec<Node<'pr>>| v.iter().for_each(&mut *f);
        match self {
            PN::Node(n) => f(n),
            PN::Stmts(s) => each(s.body().iter().collect()),
            PN::Rescue(b) => {
                let mut v: Vec<Node<'pr>> = vec![];
                if let Some(s) = b.statements() {
                    v.extend(s.body().iter());
                }
                v.extend(b.rescue_clause().map(|r| r.as_node()));
                v.extend(b.else_clause().map(|e| e.as_node()));
                each(v);
            }
            PN::Ensure(b) => f(&b.as_node()),
            PN::Resbody(r) => f(&r.as_node()),
            PN::ExcList(r) => each(r.exceptions().iter().collect()),
            PN::SendPart(c) => {
                let mut v = vec![];
                send_parts(c, &mut v);
                each(v);
            }
            PN::SuperPart(n) => {
                if let Some(a) = n.as_super_node().and_then(|s| s.arguments()) {
                    each(a.arguments().iter().collect());
                }
            }
            PN::LambdaOp(_) => {}
            PN::VSend(n) => {
                let mut v = vec![];
                vsend_parts(n, &mut v);
                each(v);
            }
            PN::Elsif(i) => f(&i.as_node()),
            PN::When(w) => f(&w.as_node()),
            PN::In(i) => f(&i.as_node()),
        }
    }

    /// The heredoc node this is, if any.
    fn heredoc(&self) -> Option<&Node<'pr>> {
        match self {
            PN::Node(n) if heredoc_kind(n) == Some(HeredocKind::Str) => Some(n),
            _ => None,
        }
    }
}

/// The Parser children of a Prism node that maps 1:1.
fn node_children<'pr>(n: &Node<'pr>, out: &mut Vec<PN<'pr>>) {
    if let Some(c) = n.as_call_node()
        && let Some(b) = c.block().and_then(|b| b.as_block_node())
    {
        out.push(PN::SendPart(c));
        generic_children(&b.as_node(), out);
        return;
    }
    if let Some(b) = super_block(n) {
        let owned = match n.as_super_node() {
            Some(s) => s.as_node(),
            None => n.as_forwarding_super_node().unwrap().as_node(),
        };
        out.push(PN::SuperPart(owned));
        generic_children(&b.as_node(), out);
        return;
    }
    if let Some(l) = n.as_lambda_node() {
        out.push(PN::LambdaOp(l));
        let l = n.as_lambda_node().unwrap();
        if let Some(p) = l.parameters()
            && p.as_block_parameters_node().is_some()
        {
            out.push(PN::Node(p));
        }
        out.extend(body_pn(l.body()));
        return;
    }
    if let Some(b) = n.as_begin_node()
        && b.begin_keyword_loc().is_some()
    {
        if b.ensure_clause().is_some() {
            out.push(PN::Ensure(b));
        } else if b.rescue_clause().is_some() {
            out.push(PN::Rescue(b));
        } else if let Some(s) = b.statements() {
            out.extend(s.body().iter().map(PN::Node));
        }
        return;
    }
    generic_children(n, out);
}

/// Prism's children of `n`, statements, arguments, `else`, `ensure` and
/// block nodes flattened, numbered and `it` parameters dropped.
fn generic_children<'pr>(n: &Node<'pr>, out: &mut Vec<PN<'pr>>) {
    let mut kids = Kids {
        depth: 0,
        stack: vec![],
        out: vec![],
    };
    kids.visit(n);
    out.extend(kids.out.into_iter().filter_map(map_child));
}

struct Kids<'pr> {
    depth: u32,
    stack: Vec<bool>,
    out: Vec<Node<'pr>>,
}

fn transparent(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::StatementsNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::ElseNode { .. }
            | Node::EnsureNode { .. }
            | Node::BlockNode { .. }
    )
}

fn dropped(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::NumberedParametersNode { .. } | Node::ItParametersNode { .. }
    )
}

impl<'pr> Visit<'pr> for Kids<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            if transparent(&node) {
                self.stack.push(false);
                return;
            }
            if !dropped(&node) {
                self.out.push(node);
            }
        }
        self.depth += 1;
        self.stack.push(true);
    }
    fn visit_branch_node_leave(&mut self) {
        if self.stack.pop() == Some(true) {
            self.depth -= 1;
        }
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 && !transparent(&node) && !dropped(&node) {
            self.out.push(node);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HeredocKind {
    /// `str`/`dstr` (`heredoc?`).
    Str,
    /// `xstr`: `heredoc?`, but not looked for as one.
    Xstr,
}

fn heredoc_kind(n: &Node<'_>) -> Option<HeredocKind> {
    let opens = |o: Option<Location<'_>>| o.is_some_and(|o| o.as_slice().starts_with(b"<<"));
    match n {
        Node::StringNode { .. } => {
            opens(n.as_string_node().unwrap().opening_loc()).then_some(HeredocKind::Str)
        }
        Node::InterpolatedStringNode { .. } => {
            opens(n.as_interpolated_string_node().unwrap().opening_loc())
                .then_some(HeredocKind::Str)
        }
        Node::XStringNode { .. } => {
            opens(Some(n.as_x_string_node().unwrap().opening_loc())).then_some(HeredocKind::Xstr)
        }
        Node::InterpolatedXStringNode { .. } => opens(Some(
            n.as_interpolated_x_string_node().unwrap().opening_loc(),
        ))
        .then_some(HeredocKind::Xstr),
        _ => None,
    }
}

/// The terminator of a heredoc node.
fn heredoc_closing(n: &Node<'_>) -> usize {
    (match n {
        Node::StringNode { .. } => n.as_string_node().unwrap().closing_loc().unwrap().start(),
        Node::InterpolatedStringNode { .. } => n
            .as_interpolated_string_node()
            .unwrap()
            .closing_loc()
            .unwrap()
            .start(),
        Node::XStringNode { .. } => n.as_x_string_node().unwrap().closing_loc().start(),
        Node::InterpolatedXStringNode { .. } => n
            .as_interpolated_x_string_node()
            .unwrap()
            .closing_loc()
            .start(),
        _ => n.location().end(),
    }) as usize
}

/// Where a heredoc's body starts (`None` when it is empty).
fn heredoc_body_start(n: &Node<'_>) -> Option<usize> {
    let start = match n {
        Node::StringNode { .. } => n.as_string_node().unwrap().content_loc().start() as usize,
        Node::XStringNode { .. } => n.as_x_string_node().unwrap().content_loc().start() as usize,
        Node::InterpolatedStringNode { .. } => n
            .as_interpolated_string_node()
            .unwrap()
            .parts()
            .iter()
            .next()?
            .location()
            .start() as usize,
        Node::InterpolatedXStringNode { .. } => n
            .as_interpolated_x_string_node()
            .unwrap()
            .parts()
            .iter()
            .next()?
            .location()
            .start() as usize,
        _ => return None,
    };
    (start < heredoc_closing(n)).then_some(start)
}

/// Finds heredocs in subtrees: whether there is a `str`/`dstr` one (other
/// than `skip`) and the last line any of them (or their parts) reach.
struct HeredocScan<'a> {
    idx: &'a LineIndex,
    prism: bool,
    skip: Option<usize>,
    found: bool,
    last_line: Option<usize>,
}

impl HeredocScan<'_> {
    fn note(&mut self, n: &Node<'_>) {
        let Some(kind) = heredoc_kind(n) else {
            return;
        };
        let start = n.location().start() as usize;
        let is_skip = self.skip == Some(start);
        if kind == HeredocKind::Str && !is_skip {
            self.found = true;
        }
        let line = match kind {
            HeredocKind::Str if !is_skip => Some(self.idx.line_of(heredoc_closing(n))),
            // The node itself: its parts. The Parser gem's last part ends on
            // the terminator's line; Prism's translation ends each part where
            // Prism's does (before the body of a heredoc nested in it).
            HeredocKind::Str if self.prism => n
                .as_interpolated_string_node()
                .and_then(|d| d.parts().iter().last())
                .map(|p| self.idx.line_of(p.location().end() as usize)),
            // An `xstr` heredoc is `heredoc?` (`StrNode`), though neither
            // `node_with_heredoc?` nor folding looks for one: it ends on
            // its terminator's line, empty or not.
            HeredocKind::Xstr => Some(self.idx.line_of(heredoc_closing(n))),
            // The Parser gem's last part ends on the terminator's line.
            HeredocKind::Str => heredoc_body_start(n).map(|_| self.idx.line_of(heredoc_closing(n))),
        };
        if let Some(line) = line {
            self.last_line = Some(self.last_line.map_or(line, |l| l.max(line)));
        }
    }
}

impl<'pr> Visit<'pr> for HeredocScan<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.note(&node);
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.note(&node);
    }
}

// The calculator.

struct Calc<'a> {
    src: &'a [u8],
    idx: &'a LineIndex,
    count_comments: bool,
    fold: Fold,
    prism: bool,
    legacy_static_regexp: bool,
}

/// What the cops measure (`@node`).
enum Top<'n, 'pr> {
    Def(&'n DefNode<'pr>),
    /// A call with a literal block.
    Block(&'n CallNode<'pr>),
    /// `super`/`zsuper` with a literal block.
    Super(&'n Node<'pr>),
    Lambda(&'n LambdaNode<'pr>),
    Class(&'n ClassNode<'pr>),
    Module(&'n ModuleNode<'pr>),
    Sclass(&'n SingletonClassNode<'pr>),
    /// `A = Module.new do ... end` (the `casgn`).
    ModuleCasgn(&'n ConstantWriteNode<'pr>, &'n CallNode<'pr>),
}

impl<'pr> Top<'_, 'pr> {
    fn range(&self) -> (usize, usize) {
        match self {
            Top::Def(n) => loc_range(&n.location()),
            Top::Block(n) => loc_range(&n.location()),
            Top::Super(n) => loc_range(&n.location()),
            Top::Lambda(n) => loc_range(&n.location()),
            Top::Class(n) => loc_range(&n.location()),
            Top::Module(n) => loc_range(&n.location()),
            Top::Sclass(n) => loc_range(&n.location()),
            Top::ModuleCasgn(n, _) => loc_range(&n.location()),
        }
    }

    fn body(&self) -> Option<PN<'pr>> {
        match self {
            Top::Def(n) => body_pn(n.body()),
            Top::Block(c) | Top::ModuleCasgn(_, c) => body_pn(
                c.block()
                    .and_then(|b| b.as_block_node())
                    .and_then(|b| b.body()),
            ),
            Top::Super(n) => body_pn(super_block(n).and_then(|b| b.body())),
            Top::Lambda(n) => body_pn(n.body()),
            Top::Sclass(n) => body_pn(n.body()),
            Top::Class(_) | Top::Module(_) => None,
        }
    }
}

/// `blank?` (`lstrip` also strips NUL).
fn blank(line: &[u8]) -> bool {
    line.iter()
        .all(|&b| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | 0))
}

/// `comment_line?`: `/^\s*#/`.
fn comment_line(line: &[u8]) -> bool {
    line.iter()
        .find(|&&b| !matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
        == Some(&b'#')
}

impl<'a> Calc<'a> {
    fn irrelevant(&self, line: &[u8]) -> bool {
        blank(line) || (!self.count_comments && comment_line(line))
    }

    fn line_of(&self, byte: usize) -> usize {
        self.idx.line_of(byte)
    }

    /// The 0-based line `l` (with its line break, which counts as blank).
    fn line(&self, l: usize) -> &'a [u8] {
        let start = self.idx.line_start(l);
        let end = if l + 1 < self.idx.line_count() {
            self.idx.line_start(l + 1)
        } else {
            self.src.len()
        };
        &self.src[start..end]
    }

    /// `src[begin...end].lines.count { |l| !irrelevant_line?(l) }`.
    fn count_text(&self, begin: usize, end: usize) -> i64 {
        let text = &self.src[begin..end];
        let mut n = 0;
        let mut rest = text;
        while !rest.is_empty() {
            let cut = rest
                .iter()
                .position(|&b| b == b'\n')
                .map_or(rest.len(), |i| i + 1);
            if !self.irrelevant(&rest[..cut]) {
                n += 1;
            }
            rest = &rest[cut..];
        }
        n
    }

    /// Relevant lines among the 0-based lines `first..=last`.
    fn count_lines(&self, first: usize, last: usize) -> i64 {
        let mut n = 0;
        let mut l = first;
        while l <= last && l < self.idx.line_count() {
            if !self.irrelevant(self.line(l)) {
                n += 1;
            }
            l += 1;
        }
        n
    }

    /// `code_length` of a folded node.
    fn code_length(&self, pn: &PN<'_>) -> i64 {
        match pn.heredoc() {
            Some(h) => self.heredoc_length(h),
            None => self.body_length(pn),
        }
    }

    /// `code_length` past the classlike and heredoc checks: the lines of
    /// `extract_body(node)`.
    fn body_length(&self, pn: &PN<'_>) -> i64 {
        let (begin, end) = pn.range();
        let mut scan = HeredocScan {
            idx: self.idx,
            prism: self.prism,
            skip: match pn {
                PN::Node(n) if heredoc_kind(n) == Some(HeredocKind::Str) => Some(begin),
                _ => None,
            },
            found: false,
            last_line: None,
        };
        pn.parts(&mut |p| scan.visit(p));
        if !scan.found {
            return self.count_text(begin, end);
        }
        // `source_from_node_with_heredoc`: the last line of any
        // descendant, a heredoc's terminator for heredocs.
        let mut last = scan.last_line;
        let mut kids = vec![];
        pn.children(&mut kids);
        for k in &kids {
            let l = self.line_of(k.range().1);
            last = Some(last.map_or(l, |x| x.max(l)));
        }
        let first = self.line_of(begin);
        match last {
            Some(last) if last >= first => self.count_lines(first, last),
            _ => 0,
        }
    }

    /// `heredoc_length`: the body's relevant lines plus two.
    fn heredoc_length(&self, n: &Node<'_>) -> i64 {
        // `heredoc_body` joins the first and last parts. Prism's translation
        // ends the last part where Prism does: before the body of a heredoc
        // nested in an interpolation, which the Parser gem's parts include.
        if self.prism
            && let Some(d) = n.as_interpolated_string_node()
        {
            let parts = d.parts();
            return match (parts.iter().next(), parts.iter().last()) {
                (Some(f), Some(l)) => {
                    let start = self
                        .idx
                        .line_start(self.line_of(f.location().start() as usize));
                    self.count_text(start, (l.location().end() as usize).max(start))
                }
                _ => 0,
            } + 2;
        }
        let closing = self.line_of(heredoc_closing(n));
        let lines = match heredoc_body_start(n) {
            Some(s) => {
                let first = self.line_of(s);
                if first < closing {
                    self.count_lines(first, closing - 1)
                } else {
                    0
                }
            }
            None => 0,
        };
        lines + 2
    }

    /// `classlike_code_length` of a `class`/`module`.
    fn classlike_length(&self, node: &Node<'_>, body: Option<Node<'_>>) -> i64 {
        // `namespace_module?`: the body is a single class or module.
        if let Some(b) = &body
            && let Some(s) = b.as_statements_node()
            && s.body().len() == 1
            && s.body()
                .iter()
                .next()
                .is_some_and(|n| matches!(n, Node::ClassNode { .. } | Node::ModuleNode { .. }))
        {
            return 0;
        }
        let (begin, end) = node_range(node);
        // 1-based line numbers, as upstream has them.
        let first = self.line_of(begin) + 1;
        let last = self.line_of(end) + 1;
        let mut inner = Inner {
            idx: self.idx,
            root: begin,
            ranges: vec![],
        };
        inner.visit(node);
        let mut n = 0;
        for line in (first + 1)..last {
            if inner.ranges.iter().any(|&(a, b)| a <= line && line <= b) {
                continue;
            }
            // `@processed_source[line_number]`: 0-based, so the next line.
            if line < self.idx.line_count() && !self.irrelevant(self.line(line)) {
                n += 1;
            }
        }
        n
    }

    /// `CodeLengthCalculator#calculate`.
    fn calculate(&self, top: &Top<'_, '_>) -> i64 {
        let mut length = match top {
            Top::Class(c) => self.classlike_length(&c.as_node(), c.body()),
            Top::Module(m) => self.classlike_length(&m.as_node(), m.body()),
            _ => match top.body() {
                Some(b) => self.body_length(&b),
                None => 0,
            },
        };
        if !self.fold.any() {
            return length;
        }
        let mut folder = Folder {
            calc: self,
            delta: 0,
        };
        match top {
            Top::Def(n) => visit_def_node(&mut folder, n),
            Top::Block(c) => folder.visit_call_node(c),
            Top::Super(n) => match n {
                Node::SuperNode { .. } => {
                    visit_super_node(&mut folder, &n.as_super_node().unwrap())
                }
                _ => {
                    visit_forwarding_super_node(&mut folder, &n.as_forwarding_super_node().unwrap())
                }
            },
            Top::Lambda(n) => visit_lambda_node(&mut folder, n),
            Top::Class(n) => visit_class_node(&mut folder, n),
            Top::Module(n) => visit_module_node(&mut folder, n),
            Top::Sclass(n) => visit_singleton_class_node(&mut folder, n),
            Top::ModuleCasgn(_, c) => folder.visit_call_node(c),
        }
        length += folder.delta;
        length
    }
}

/// Line ranges (1-based) of the classes and modules inside a node.
struct Inner<'a> {
    idx: &'a LineIndex,
    root: usize,
    ranges: Vec<(usize, usize)>,
}

impl Inner<'_> {
    fn note(&mut self, n: &Node<'_>) {
        let (b, e) = node_range(n);
        if b != self.root {
            self.ranges
                .push((self.idx.line_of(b) + 1, self.idx.line_of(e) + 1));
        }
    }
}

impl<'pr> Visit<'pr> for Inner<'_> {
    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        self.note(&node.as_node());
        visit_class_node(self, node);
    }
    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.note(&node.as_node());
        visit_module_node(self, node);
    }
}

/// `each_top_level_descendant` with the foldable checks: adds
/// `1 - code_length(node)` (and `- omit_length` for a hash without
/// braces) for every folded node.
struct Folder<'c, 'a> {
    calc: &'c Calc<'a>,
    delta: i64,
}

impl<'pr> Folder<'_, '_> {
    fn fold(&mut self, pn: PN<'pr>) {
        let len = self.calc.code_length(&pn);
        self.delta += 1 - len;
    }

    /// A hash without braces, with the call it is an argument of.
    fn fold_kwhash(&mut self, hash: Node<'pr>, parent: Option<&CallNode<'pr>>) {
        let (hb, he) = node_range(&hash);
        let omit = match parent {
            Some(c) => {
                let args = c.arguments().map_or(0, |a| a.arguments().len())
                    + c.block()
                        .is_some_and(|b| b.as_block_argument_node().is_some())
                        as usize;
                match (c.opening_loc(), c.closing_loc()) {
                    (Some(o), Some(cl)) if args <= 1 && cl.as_slice() == b")" => {
                        (o.end() as usize != hb) as i64 + (cl.start() as usize != he) as i64
                    }
                    _ => 0,
                }
            }
            None => 0,
        };
        self.fold(PN::Node(hash));
        self.delta -= omit;
    }

    /// A send's receiver, arguments and block argument.
    fn send_children(&mut self, c: &CallNode<'pr>) {
        if let Some(r) = c.receiver() {
            self.visit(&r);
        }
        if let Some(a) = c.arguments() {
            for arg in a.arguments().iter() {
                if self.calc.fold.hash && arg.as_keyword_hash_node().is_some() {
                    self.fold_kwhash(arg, Some(c));
                } else {
                    self.visit(&arg);
                }
            }
        }
        if let Some(b) = c.block()
            && b.as_block_argument_node().is_some()
        {
            self.visit(&b);
        }
    }

    fn vsend(&mut self, n: Node<'pr>) {
        if self.calc.fold.call {
            self.fold(PN::VSend(n));
        } else {
            let mut parts = vec![];
            vsend_parts(&n, &mut parts);
            for p in &parts {
                self.visit(p);
            }
        }
    }
}

impl<'pr> Visit<'pr> for Folder<'_, '_> {
    fn visit_class_node(&mut self, _: &ClassNode<'pr>) {}
    fn visit_module_node(&mut self, _: &ModuleNode<'pr>) {}

    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        if self.calc.fold.array {
            self.fold(PN::Node(node.as_node()));
        } else {
            visit_array_node(self, node);
        }
    }

    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        if self.calc.fold.hash {
            self.fold(PN::Node(node.as_node()));
        } else {
            visit_hash_node(self, node);
        }
    }

    fn visit_keyword_hash_node(&mut self, node: &KeywordHashNode<'pr>) {
        if self.calc.fold.hash {
            self.fold_kwhash(node.as_node(), None);
        } else {
            visit_keyword_hash_node(self, node);
        }
    }

    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        let n = node.as_node();
        if self.calc.fold.heredoc && heredoc_kind(&n) == Some(HeredocKind::Str) {
            self.fold(PN::Node(n));
        }
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        if !self.calc.fold.heredoc {
            visit_interpolated_string_node(self, node);
            return;
        }
        let n = node.as_node();
        if heredoc_kind(&n) == Some(HeredocKind::Str) {
            self.fold(PN::Node(n));
        }
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let block = node.block();
        if node.name().as_slice() == b"=~"
            && node.call_operator_loc().is_none()
            && block.is_none()
            && node
                .receiver()
                .as_ref()
                .is_some_and(|r| shapes::static_regexp(r, self.calc.legacy_static_regexp))
        {
            // (match_with_lvasgn (regexp ...) value): not a send.
            visit_call_node(self, node);
            return;
        }
        if let Some(b) = block.as_ref().and_then(|b| b.as_block_node()) {
            if self.calc.fold.call {
                self.fold(PN::SendPart(node.as_node().as_call_node().unwrap()));
            } else {
                self.send_children(node);
            }
            visit_block_node(self, &b);
            return;
        }
        if self.calc.fold.call {
            self.fold(PN::Node(node.as_node()));
        } else {
            self.send_children(node);
        }
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // (match_with_lvasgn (regexp ...) value): the `=~` is not a send.
        visit_call_node(self, &node.call());
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        self.vsend(node.as_node());
        self.visit(&node.value());
    }
    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        self.vsend(node.as_node());
        self.visit(&node.value());
    }
    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        self.vsend(node.as_node());
        self.visit(&node.value());
    }
    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        self.vsend(node.as_node());
        self.visit(&node.value());
    }
    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        self.vsend(node.as_node());
        self.visit(&node.value());
    }
    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        self.vsend(node.as_node());
        self.visit(&node.value());
    }
    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        self.vsend(node.as_node());
    }
    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        self.vsend(node.as_node());
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        let ex = node.exceptions();
        if self.calc.fold.array && !ex.is_empty() {
            self.fold(PN::ExcList(node.as_node().as_rescue_node().unwrap()));
        } else {
            for e in ex.iter() {
                self.visit(&e);
            }
        }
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
}

// Finding the nodes.

struct Finder<'a, 'f> {
    cop: &'a Configured,
    file: &'a crate::cops::FileContext<'f>,
    calc: &'a Calc<'a>,
    /// Enclosing `class` nodes (`on_sclass` skips one inside any).
    class_depth: u32,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl Finder<'_, '_> {
    /// `check_code_length`.
    fn check(&mut self, top: &Top<'_, '_>) {
        let (begin, end) = top.range();
        let max = self.cop.max;
        let line_count = (self.calc.line_of(end) - self.calc.line_of(begin) + 1) as i64;
        if line_count <= max {
            return;
        }
        let length = self.calc.calculate(top);
        if length <= max {
            return;
        }
        let (b, e) = match top {
            Top::ModuleCasgn(c, _) => loc_range(&c.name_loc()),
            _ => (begin, end),
        };
        if !self.seen.insert((b, e)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: self.cop.name.to_string(),
            severity: Severity::Refactor,
            message: format!(
                "{} has too many lines. [{length}/{max}]",
                self.cop.kind.label()
            ),
            begin: b,
            end: e,
            ..Default::default()
        });
    }

    fn text(&self, l: &Location<'_>) -> String {
        self.file
            .source
            .text(l.start() as usize, l.end() as usize)
            .into_owned()
    }

    /// MethodLength's `define_method` block.
    fn define_method(&mut self, call: &CallNode<'_>) {
        let first = call.arguments().and_then(|a| a.arguments().iter().next());
        if let Some(arg) = first {
            match basic_literal_value(&arg, self.calc.src, &self.file.path.to_string_lossy()) {
                Literal::Name(name) if self.cop.allowed.allowed(&name) => return,
                // `nil`, `true` and `false` are basic literals without a
                // `value` method.
                Literal::NoValue => {
                    return self.error(
                        call,
                        "NoMethodError",
                        "undefined method `value' for an instance of RuboCop::AST::Node",
                    );
                }
                // A number is compared with `AllowedMethods` by `to_s`
                // (`configure` rejects entries that could equal one), then
                // `Regexp#match?` raises on it.
                Literal::Number(class) if self.cop.allowed.has_patterns() => {
                    return self.error(
                        call,
                        "TypeError",
                        &format!("no implicit conversion of {class} into String"),
                    );
                }
                _ => {}
            }
        }
        self.check(&Top::Block(call));
    }

    /// Records the exception upstream's callback raises for the block of
    /// `call` (which then adds no offense).
    fn error(&self, call: &CallNode<'_>, class: &str, message: &str) {
        let (line, column) = self
            .file
            .source
            .line_index()
            .line_col(call.location().start() as usize);
        self.file.cop_error(crate::cops::CopError {
            cop: self.cop.name,
            line: Some(line as u64),
            column: Some(column as u64),
            class: class.into(),
            message: message.into(),
        });
    }

    /// BlockLength's `on_block`.
    fn block(&mut self, top: &Top<'_, '_>, name: &str, call: Option<&CallNode<'_>>) {
        if self.cop.allowed.allowed(name) {
            return;
        }
        // `method_receiver_excluded?`.
        let receiver = call.and_then(|c| c.receiver()).map(|r| {
            self.text(&r.location())
                .chars()
                .filter(|c| !matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
                .collect::<String>()
        });
        let excluded = self.cop.allowed.methods().iter().any(|config| {
            let mut parts: Vec<&str> = config.split('.').collect();
            // Ruby's `split` drops trailing empty fields.
            while parts.last() == Some(&"") {
                parts.pop();
            }
            let (recv, method) = match (parts.first(), parts.get(1)) {
                (_, Some(m)) => (parts.first().map(|s| s.to_string()), Some(*m)),
                (Some(r), None) => (receiver.clone(), Some(*r)),
                (None, None) => (receiver.clone(), None),
            };
            method == Some(name) && recv == receiver
        });
        if excluded {
            return;
        }
        if let Some(c) = call
            && shapes::is_class_constructor_send(c)
        {
            return;
        }
        self.check(top);
    }

    /// ClassLength's `on_casgn` with the assigned expression.
    fn class_casgn(&mut self, value: &Node<'_>) {
        match value {
            Node::ClassNode { .. } => self.check(&Top::Class(&value.as_class_node().unwrap())),
            Node::SingletonClassNode { .. } => {
                self.check(&Top::Sclass(&value.as_singleton_class_node().unwrap()))
            }
            Node::CallNode { .. } => {
                let c = value.as_call_node().unwrap();
                if c.block().is_some_and(|b| b.as_block_node().is_some())
                    && !c.is_safe_navigation()
                    && c.name().as_slice() == b"new"
                    && c.receiver().is_some_and(|r| {
                        shapes::is_global_const(&r, &[b"Struct".as_slice(), b"Class"])
                    })
                {
                    self.check(&Top::Block(&c));
                }
            }
            _ => {}
        }
    }
}

/// What `allowed?` gets from a `define_method` name argument.
enum Literal {
    /// Not a basic literal: never allowed.
    Other,
    /// A symbol or a single-line string: its value.
    Name(String),
    /// `nil`, `true`, `false`: `value` raises.
    NoValue,
    /// A number, with its Ruby class.
    Number(&'static str),
}

/// `basic_literal?` and `value`, as `allowed?` sees it.
fn basic_literal_value(arg: &Node<'_>, src: &[u8], path: &str) -> Literal {
    let (loc, opening, unescaped) = match arg {
        Node::SymbolNode { .. } => {
            let s = arg.as_symbol_node().unwrap();
            (s.content_loc(), s.opening_loc(), s.unescaped().to_vec())
        }
        Node::StringNode { .. } => {
            let s = arg.as_string_node().unwrap();
            (s.content_loc(), s.opening_loc(), s.unescaped().to_vec())
        }
        Node::NilNode { .. } | Node::TrueNode { .. } | Node::FalseNode { .. } => {
            return Literal::NoValue;
        }
        Node::IntegerNode { .. } | Node::SourceLineNode { .. } => {
            return Literal::Number("Integer");
        }
        Node::FloatNode { .. } => return Literal::Number("Float"),
        // `__FILE__` is a `str` of the buffer name: the absolute path.
        Node::SourceFileNode { .. } => return Literal::Name(path.to_owned()),
        Node::RationalNode { .. } => return Literal::Number("Rational"),
        Node::ImaginaryNode { .. } => return Literal::Number("Complex"),
        _ => return Literal::Other,
    };
    // A string or symbol over several lines is a `dstr`/`dsym`.
    if splits_lines(
        src,
        loc.start() as usize,
        loc.end() as usize,
        opening_interpolates(opening),
    ) {
        return Literal::Other;
    }
    Literal::Name(String::from_utf8_lossy(&unescaped).into_owned())
}

impl<'pr> Visit<'pr> for Finder<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if self.cop.kind == Kind::Method {
            let name = String::from_utf8_lossy(node.name_loc().as_slice()).into_owned();
            if !self.cop.allowed.allowed(&name) {
                self.check(&Top::Def(node));
            }
        }
        visit_def_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            match self.cop.kind {
                Kind::Block => {
                    let name = String::from_utf8_lossy(node.name().as_slice()).into_owned();
                    self.block(&Top::Block(node), &name, Some(node));
                }
                Kind::Method if node.name().as_slice() == b"define_method" => {
                    self.define_method(node);
                }
                _ => {}
            }
        }
        visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        if self.cop.kind == Kind::Block && node.block().is_some_and(|b| b.as_block_node().is_some())
        {
            self.block(&Top::Super(&node.as_node()), "super", None);
        }
        visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if self.cop.kind == Kind::Block && node.block().is_some() {
            self.block(&Top::Super(&node.as_node()), "super", None);
        }
        visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        if self.cop.kind == Kind::Block {
            self.block(&Top::Lambda(node), "lambda", None);
        }
        visit_lambda_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        if self.cop.kind == Kind::Class {
            self.check(&Top::Class(node));
        }
        self.class_depth += 1;
        visit_class_node(self, node);
        self.class_depth -= 1;
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        if self.cop.kind == Kind::Class && self.class_depth == 0 {
            self.check(&Top::Sclass(node));
        }
        visit_singleton_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        if self.cop.kind == Kind::Module {
            self.check(&Top::Module(node));
        }
        visit_module_node(self, node);
    }

    fn visit_constant_write_node(&mut self, node: &ConstantWriteNode<'pr>) {
        let value = node.value();
        match self.cop.kind {
            Kind::Class => self.class_casgn(&value),
            Kind::Module => {
                // (casgn nil? _ (any_block (send (const {nil? cbase} :Module) :new) ...))
                if let Some(c) = value.as_call_node()
                    && c.block().is_some_and(|b| b.as_block_node().is_some())
                    && !c.is_safe_navigation()
                    && c.name().as_slice() == b"new"
                    && c.arguments().is_none()
                    && c.receiver()
                        .is_some_and(|r| shapes::is_global_const(&r, &[b"Module".as_slice()]))
                {
                    self.check(&Top::ModuleCasgn(node, &c));
                }
            }
            _ => {}
        }
        visit_constant_write_node(self, node);
    }

    fn visit_constant_path_write_node(&mut self, node: &ConstantPathWriteNode<'pr>) {
        if self.cop.kind == Kind::Class {
            self.class_casgn(&node.value());
        }
        visit_constant_path_write_node(self, node);
    }

    fn visit_constant_or_write_node(&mut self, node: &ConstantOrWriteNode<'pr>) {
        if self.cop.kind == Kind::Class {
            self.class_casgn(&node.value());
        }
        visit_constant_or_write_node(self, node);
    }

    fn visit_constant_and_write_node(&mut self, node: &ConstantAndWriteNode<'pr>) {
        if self.cop.kind == Kind::Class {
            self.class_casgn(&node.value());
        }
        visit_constant_and_write_node(self, node);
    }

    fn visit_constant_operator_write_node(&mut self, node: &ConstantOperatorWriteNode<'pr>) {
        if self.cop.kind == Kind::Class {
            self.class_casgn(&node.value());
        }
        visit_constant_operator_write_node(self, node);
    }

    fn visit_constant_path_or_write_node(&mut self, node: &ConstantPathOrWriteNode<'pr>) {
        if self.cop.kind == Kind::Class {
            self.class_casgn(&node.value());
        }
        visit_constant_path_or_write_node(self, node);
    }

    fn visit_constant_path_and_write_node(&mut self, node: &ConstantPathAndWriteNode<'pr>) {
        if self.cop.kind == Kind::Class {
            self.class_casgn(&node.value());
        }
        visit_constant_path_and_write_node(self, node);
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        if self.cop.kind == Kind::Class {
            self.class_casgn(&node.value());
        }
        visit_constant_path_operator_write_node(self, node);
    }

    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        if self.cop.kind == Kind::Class
            && node.lefts().iter().chain(node.rights().iter()).any(|t| {
                matches!(
                    t,
                    Node::ConstantTargetNode { .. } | Node::ConstantPathTargetNode { .. }
                )
            })
        {
            self.class_casgn(&node.value());
        }
        visit_multi_write_node(self, node);
    }
}
