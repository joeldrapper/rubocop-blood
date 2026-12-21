//! `Style/RedundantBegin`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports a `kwbegin` from six callbacks: the
//! body of a `def`, a `do ... end` block (target Ruby >= 2.5), a `while`/
//! `until` with `end`, the branches of an `if`/`case`/`case_match`, and every
//! `kwbegin`'s `def_node_search`, which takes the last non-allowable
//! `kwbegin` of its subtree (itself included) in Parser's pre-order. Here a
//! visitor keeps a stack of Prism ancestors, computes each `kwbegin`'s Parser
//! parent, whether it is allowable and its whole `register_offense` (offense
//! and corrector) when it is entered, and records the callbacks in
//! upstream's order; the callbacks are replayed after the walk, with
//! `add_offense`'s per-range deduplication.
//!
//! Parser-vs-Prism mapping:
//!
//! * `kwbegin` is a `BeginNode` with a `begin` keyword. Its Parser children
//!   are its statements, or a single `rescue`/`ensure` node when it has a
//!   handler. A `BeginNode` without the keyword (a body with `rescue`/
//!   `ensure`) is Parser's `rescue`/`ensure`.
//! * Parents: a `StatementsNode` is transparent with one statement and a
//!   `begin` with several (inside a plain `kwbegin` it is the `kwbegin`
//!   itself); `ElseNode` and `ArgumentsNode` are transparent;
//!   `ParenthesesNode` and `EmbeddedStatementsNode` are `begin`; a
//!   `BlockNode`/`LambdaNode` is the `block`; an operator write on a call
//!   or index is `op_asgn`/`or_asgn`/`and_asgn` for its value and the inner
//!   `send` for its receiver and arguments; `begin ... end while c` is
//!   `while_post`.
//! * Parser's `unless c; a; else; b; end` is `(if c b a)`: its `else` body
//!   comes first in pre-order, which decides the `def_node_search`'s last
//!   match.
//! * A corrector that clobbers raises `Parser::ClobberingError` inside
//!   `add_offense` upstream: the offense is dropped, the error recorded and
//!   the rest of that callback skipped, as there.

use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    ArgumentsNode, BeginNode, BlockArgumentNode, BlockNode, CallNode, ConstantPathNode, ElseNode,
    EnsureNode, Node, ParametersNode, RescueNode, SplatNode, StatementsNode, UnlessNode, Visit,
};
use std::collections::{HashMap, HashSet};

use super::util;

pub const COP_NAME: &str = "Style/RedundantBegin";

const MSG: &str = "Redundant `begin` block detected.";

/// rubocop-ast's `OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&str] = &[
    "|", "^", "&", "<=>", "==", "===", "=~", ">", ">=", "<", "<=", "<<", ">>", "+", "-", "*", "/",
    "%", "**", "~", "+@", "-@", "!@", "~@", "[]", "[]=", "!", "!=", "!~", "`",
];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantBegin),
    notes: "verified 2026-12-05: 0 diffs on spec corpus, 5 repos (default + src), rubocop spec suite, \
            autocorrect -a/-A (repos + mini corpus), edge files (def/defs/blocks incl. numbered/it, \
            assignments, post-loops, ternaries, heredocs, comments, CRLF, Shift_JIS) on Ruby \
            2.4/2.5/2.7/3.4, Prism, LineLength/SpaceInsideParens/MultilineMemoization variants; \
            reproduces setter csend parents counting as `assignment?` and the ClobberingError of a \
            modifier-if `end` sharing its statement's line",
};

pub struct RedundantBegin;

#[derive(Debug, Clone)]
pub struct Config {
    /// Target Ruby >= 2.5: `do ... end` blocks are checked.
    pub blocks: bool,
    /// `config.for_enabled_cop('Layout/LineLength')['Max']`.
    pub line_max: Option<i64>,
    /// `Layout/SpaceInsideParens` enabled with `space` or `compact`.
    pub space_inside_parens: bool,
    /// `Style/MultilineMemoization` enabled.
    pub memoization: bool,
}

impl super::NativeCop for RedundantBegin {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        let line_max = if config.cop_enabled_in_config("Layout/LineLength") {
            let ll = config.for_cop_owned("Layout/LineLength");
            match ll.get("Max") {
                None | Some(Value::Nil) => None,
                Some(_) => match ll.int("Max") {
                    Some(m) => Some(m),
                    None => return Err("unsupported Layout/LineLength Max".into()),
                },
            }
        } else {
            None
        };
        let space_inside_parens = config.cop_enabled_in_config("Layout/SpaceInsideParens")
            && config
                .for_cop_owned("Layout/SpaceInsideParens")
                .get("EnforcedStyle")
                .and_then(|v| v.as_str())
                .is_some_and(|s| s == "space" || s == "compact");
        Ok(Box::new(Config {
            blocks: config.target_ruby_version() >= 2.5,
            line_max,
            space_inside_parens,
            memoization: config.cop_enabled_in_config("Style/MultilineMemoization"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // Every offense is a `kwbegin`: without one the walk (with its
        // stack, `unless` order and replay) has nothing to report.
        let kwbegin = file
            .nodes()
            .of(super::nodes::Kind::BeginNode)
            .any(|(_, n)| {
                n.as_begin_node()
                    .is_some_and(|b| b.begin_keyword_loc().is_some())
            });
        if !kwbegin {
            return vec![];
        }
        let enabled = |b, e| file.enabled_lines(COP_NAME, b, e);
        let (offenses, errors) = check(file.source, &file.parse.node(), self, &enabled);
        let idx = file.source.line_index();
        for at in errors {
            let (line, column) = idx.line_col(at);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "Parser::ClobberingError".into(),
                message: "Parser::Source::TreeRewriter detected clobbering".into(),
            });
        }
        offenses
    }
}

/// Runs the cop over one parsed file: the offenses, and the start of each
/// node whose callback raised `Parser::ClobberingError` upstream.
pub fn check(
    src: &SourceFile,
    root: &Node<'_>,
    cfg: &Config,
    enabled: &dyn Fn(usize, usize) -> bool,
) -> (Vec<Offense>, Vec<usize>) {
    let mut v = Checker {
        cfg,
        src,
        stack: vec![],
        kws: vec![],
        open: vec![],
        callbacks: vec![],
        plans: HashMap::new(),
    };
    v.visit(root);
    v.replay(enabled)
}

/// A node's identity: no two nodes of one kind share a location.
type Key<'pr> = (usize, usize, std::mem::Discriminant<Node<'pr>>);

fn key<'pr>(node: &Node<'pr>) -> Key<'pr> {
    let loc = node.location();
    (
        loc.start() as usize,
        loc.end() as usize,
        std::mem::discriminant(node),
    )
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let loc = node.location();
    (loc.start() as usize, loc.end() as usize)
}

/// A Parser node's kind, as the cop asks about a `kwbegin`'s (or an
/// assignment's) parent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Pk {
    /// No parent.
    Nil,
    Begin,
    Kwbegin,
    /// `setter`: `assignment?` (`MethodDispatchNode#setter_method?`).
    Send {
        setter: bool,
    },
    Csend {
        setter: bool,
    },
    /// `lvasgn` ... `masgn`, `op_asgn`, `or_asgn` (`or`), `and_asgn`.
    Asgn {
        or: bool,
    },
    /// `return`, `next`, `break`.
    Value,
    /// `optarg`, `kwoptarg`.
    Opt,
    WhilePost,
    AndOr {
        semantic: bool,
    },
    If {
        ternary: bool,
        modifier: bool,
        cond: bool,
    },
    /// `while`, `until`.
    Loop {
        cond: bool,
    },
    /// `case`, `case_match`.
    Case {
        cond: bool,
    },
    /// `when`, `in_pattern`, `for`: whether the node is the body.
    BodyOwner {
        body: bool,
    },
    Def {
        endless: bool,
    },
    /// `block`, `class`, `module`, `sclass`, `rescue`, `resbody`, `ensure`.
    Container,
    Other,
}

#[derive(Debug, Clone, Copy)]
struct Parent {
    kind: Pk,
    /// The stack index of the Prism node standing for the parent.
    idx: usize,
}

/// A `kwbegin`'s Parser children.
enum Kids<'pr> {
    Empty,
    Stmts(Vec<Node<'pr>>),
    /// A single `rescue` or `ensure` node.
    Handler,
}

impl Kids<'_> {
    fn count(&self) -> usize {
        match self {
            Kids::Empty => 0,
            Kids::Stmts(v) => v.len(),
            Kids::Handler => 1,
        }
    }
}

fn kids<'pr>(b: &BeginNode<'pr>) -> Kids<'pr> {
    if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
        return Kids::Handler;
    }
    match b.statements() {
        Some(s) if !s.body().is_empty() => Kids::Stmts(s.body().iter().collect()),
        _ => Kids::Empty,
    }
}

/// A `BeginNode` that is a Parser `kwbegin` without `rescue`/`ensure`.
fn plain_kwbegin(b: &BeginNode<'_>) -> bool {
    b.begin_keyword_loc().is_some() && b.rescue_clause().is_none() && b.ensure_clause().is_none()
}

/// `contain_rescue_or_ensure?` (and `rescue_node || ensure_node`): the first
/// Parser child is a `rescue` or `ensure`, a `rescue` modifier included.
fn first_child_rescue(ks: &Kids<'_>) -> bool {
    match ks {
        Kids::Handler => true,
        Kids::Stmts(v) => v[0].as_rescue_modifier_node().is_some(),
        Kids::Empty => false,
    }
}

/// The only statement of `stmts` when it is a `kwbegin` (Parser's body).
fn sole_kwbegin<'pr>(stmts: Option<StatementsNode<'pr>>) -> Option<BeginNode<'pr>> {
    let s = stmts?;
    let body = s.body();
    if body.len() != 1 {
        return None;
    }
    let b = body.iter().next()?.as_begin_node()?;
    b.begin_keyword_loc().is_some().then_some(b)
}

fn body_kwbegin<'pr>(body: Option<Node<'pr>>) -> Option<BeginNode<'pr>> {
    sole_kwbegin(body?.as_statements_node())
}

fn last_end(stmts: Option<StatementsNode<'_>>) -> Option<usize> {
    stmts?
        .body()
        .iter()
        .last()
        .map(|n| n.location().end() as usize)
}

/// End of the Parser `rescue`/`ensure` child of a `kwbegin` with a handler.
fn handler_end(b: &BeginNode<'_>) -> usize {
    if let Some(e) = b.ensure_clause() {
        return last_end(e.statements()).unwrap_or(e.ensure_keyword_loc().end() as usize);
    }
    if let Some(e) = b.else_clause() {
        return last_end(e.statements()).unwrap_or(e.else_keyword_loc().end() as usize);
    }
    let mut r = b.rescue_clause().expect("a handler");
    while let Some(n) = r.subsequent() {
        r = n;
    }
    if let Some(e) = last_end(r.statements()) {
        return e;
    }
    if let Some(t) = r.then_keyword_loc() {
        return t.end() as usize;
    }
    if let Some(v) = r.reference() {
        return v.location().end() as usize;
    }
    if let Some(x) = r.exceptions().iter().last() {
        return x.location().end() as usize;
    }
    r.keyword_loc().end() as usize
}

/// `low_precedence_statement?`.
fn low_precedence(node: &Node<'_>) -> bool {
    if let Some(i) = node.as_if_node() {
        return i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
            && i.end_keyword_loc().is_none();
    }
    if let Some(u) = node.as_unless_node() {
        return u.end_keyword_loc().is_none();
    }
    if let Some(w) = node.as_while_node() {
        return !w.is_begin_modifier() && w.end_keyword_loc().is_none();
    }
    if let Some(w) = node.as_until_node() {
        return !w.is_begin_modifier() && w.end_keyword_loc().is_none();
    }
    if let Some(c) = node.as_call_node() {
        return !c.is_safe_navigation()
            && c.name().as_slice() == b"!"
            && c.receiver().is_some()
            && c.message_loc().is_some_and(|m| m.as_slice() == b"not");
    }
    if let Some(a) = node.as_and_node() {
        return a.operator_loc().as_slice() == b"and";
    }
    if let Some(o) = node.as_or_node() {
        return o.operator_loc().as_slice() == b"or";
    }
    false
}

/// `command_call?`.
fn command_call(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        let name = c.name().as_slice();
        return util::has_parser_args(&c)
            && !c.closing_loc().is_some_and(|l| l.as_slice() == b")")
            && !OPERATOR_METHODS.iter().any(|m| m.as_bytes() == name)
            && !c.is_attribute_write();
    }
    if let Some(s) = node.as_super_node() {
        let args = s.arguments().is_some()
            || s.block()
                .is_some_and(|b| b.as_block_argument_node().is_some());
        return args && s.rparen_loc().is_none();
    }
    if let Some(y) = node.as_yield_node() {
        return y.arguments().is_some() && y.rparen_loc().is_none();
    }
    false
}

/// Ruby's `String#lstrip` whitespace.
fn lstrip(s: &str) -> &str {
    s.trim_start_matches(['\0', '\t', '\n', '\x0b', '\x0c', '\r', ' '])
}

/// `range_with_surrounding_space(side: :left, newlines: true)` from `pos`:
/// back over `[ \t]*`, then over newlines (a CRLF is one buffer newline).
fn left_space_newlines(src: &[u8], pos: usize) -> usize {
    let mut p = pos;
    while p > 0 && matches!(src[p - 1], b' ' | b'\t') {
        p -= 1;
    }
    while p > 0 && src[p - 1] == b'\n' {
        p -= 1;
        if p > 0 && src[p - 1] == b'\r' {
            p -= 1;
        }
    }
    p
}

/// The right-hand half of `range_with_surrounding_space(newlines: true)`.
fn right_space_newlines(src: &[u8], pos: usize) -> usize {
    let mut p = pos;
    while p < src.len() && matches!(src[p], b' ' | b'\t') {
        p += 1;
    }
    loop {
        if p < src.len() && src[p] == b'\n' {
            p += 1;
        } else if p + 1 < src.len() && src[p] == b'\r' && src[p + 1] == b'\n' {
            p += 2;
        } else {
            break;
        }
    }
    p
}

/// One callback's registrations, replayed after the walk.
enum Item {
    /// `register_offense` for the `kwbegin` starting at this byte.
    Register(usize),
    /// `on_kwbegin`'s search from this index of `kws`.
    Search(usize),
}

struct Callback {
    /// Start of the node whose callback this is (for a cop error).
    at: usize,
    items: Vec<Item>,
}

struct Kw {
    start: usize,
    offensive: bool,
    /// One past the last `kws` index in this `kwbegin`'s subtree.
    last: usize,
}

/// A `register_offense` that reaches `add_offense`.
struct Plan {
    begin: usize,
    end: usize,
    corrector: Result<Corrector, CorrectorError>,
}

struct Checker<'a, 'pr> {
    cfg: &'a Config,
    src: &'a SourceFile,
    stack: Vec<Node<'pr>>,
    kws: Vec<Kw>,
    /// Indices into `kws` of the `kwbegin`s on the stack.
    open: Vec<usize>,
    callbacks: Vec<Callback>,
    /// Keyed by the `kwbegin`'s start; `None` when `end_cannot_join_statement_line?`.
    plans: HashMap<usize, Option<Plan>>,
}

impl<'pr> Checker<'_, 'pr> {
    /// The Parser parent of the node at stack index `i`.
    fn parent(&self, i: usize) -> Parent {
        let st = &self.stack;
        let mut j = i;
        while j > 0 {
            j -= 1;
            let c = &st[j + 1];
            let p = &st[j];
            let ck = key(c);
            let is = |n: &Node<'pr>| key(n) == ck;
            let kind = match p {
                Node::StatementsNode { .. } => {
                    if j > 0
                        && let Some(b) = st[j - 1].as_begin_node()
                        && plain_kwbegin(&b)
                    {
                        return Parent {
                            kind: Pk::Kwbegin,
                            idx: j - 1,
                        };
                    }
                    if p.as_statements_node().unwrap().body().len() > 1 {
                        Pk::Begin
                    } else {
                        continue;
                    }
                }
                Node::ProgramNode { .. } => Pk::Nil,
                Node::ElseNode { .. } | Node::ArgumentsNode { .. } => continue,
                Node::BeginNode { .. } => {
                    let b = p.as_begin_node().unwrap();
                    if plain_kwbegin(&b) {
                        Pk::Kwbegin
                    } else {
                        // The body or `else` of a handler: Parser's `rescue`,
                        // or `ensure` without one.
                        Pk::Container
                    }
                }
                Node::EnsureNode { .. } => Pk::Container,
                Node::RescueNode { .. } => {
                    let r = p.as_rescue_node().unwrap();
                    if r.statements().is_some_and(|s| is(&s.as_node()))
                        || r.subsequent().is_some_and(|s| is(&s.as_node()))
                    {
                        Pk::Container
                    } else {
                        Pk::Other
                    }
                }
                Node::RescueModifierNode { .. } => Pk::Container,
                Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. } => Pk::Begin,
                Node::CallNode { .. } => {
                    let call = p.as_call_node().unwrap();
                    if j > 0 && st[j - 1].as_match_write_node().is_some() {
                        Pk::Other
                    } else if call.block().is_some_and(|b| is(&b)) && c.as_block_node().is_some() {
                        Pk::Container
                    } else if call.is_safe_navigation() {
                        Pk::Csend {
                            setter: call.is_attribute_write(),
                        }
                    } else {
                        Pk::Send {
                            setter: call.is_attribute_write(),
                        }
                    }
                }
                Node::CallTargetNode { .. } => {
                    if p.as_call_target_node().unwrap().is_safe_navigation() {
                        Pk::Csend { setter: false }
                    } else {
                        Pk::Send { setter: false }
                    }
                }
                Node::IndexTargetNode { .. } => {
                    if p.as_index_target_node().unwrap().is_safe_navigation() {
                        Pk::Csend { setter: false }
                    } else {
                        Pk::Send { setter: false }
                    }
                }
                Node::CallOperatorWriteNode { .. }
                | Node::CallOrWriteNode { .. }
                | Node::CallAndWriteNode { .. }
                | Node::IndexOperatorWriteNode { .. }
                | Node::IndexOrWriteNode { .. }
                | Node::IndexAndWriteNode { .. } => {
                    let (value, safe) = op_write_value(p);
                    if is(&value) {
                        Pk::Asgn {
                            or: matches!(
                                p,
                                Node::CallOrWriteNode { .. } | Node::IndexOrWriteNode { .. }
                            ),
                        }
                    } else if safe {
                        Pk::Csend { setter: false }
                    } else {
                        Pk::Send { setter: false }
                    }
                }
                Node::LocalVariableOrWriteNode { .. }
                | Node::InstanceVariableOrWriteNode { .. }
                | Node::ClassVariableOrWriteNode { .. }
                | Node::GlobalVariableOrWriteNode { .. }
                | Node::ConstantOrWriteNode { .. }
                | Node::ConstantPathOrWriteNode { .. } => Pk::Asgn { or: true },
                Node::LocalVariableWriteNode { .. }
                | Node::InstanceVariableWriteNode { .. }
                | Node::ClassVariableWriteNode { .. }
                | Node::GlobalVariableWriteNode { .. }
                | Node::ConstantWriteNode { .. }
                | Node::ConstantPathWriteNode { .. }
                | Node::LocalVariableAndWriteNode { .. }
                | Node::InstanceVariableAndWriteNode { .. }
                | Node::ClassVariableAndWriteNode { .. }
                | Node::GlobalVariableAndWriteNode { .. }
                | Node::ConstantAndWriteNode { .. }
                | Node::ConstantPathAndWriteNode { .. }
                | Node::LocalVariableOperatorWriteNode { .. }
                | Node::InstanceVariableOperatorWriteNode { .. }
                | Node::ClassVariableOperatorWriteNode { .. }
                | Node::GlobalVariableOperatorWriteNode { .. }
                | Node::ConstantOperatorWriteNode { .. }
                | Node::ConstantPathOperatorWriteNode { .. } => Pk::Asgn { or: false },
                Node::MultiWriteNode { .. } => {
                    if is(&p.as_multi_write_node().unwrap().value()) {
                        Pk::Asgn { or: false }
                    } else {
                        Pk::Other
                    }
                }
                Node::ReturnNode { .. } | Node::NextNode { .. } | Node::BreakNode { .. } => {
                    Pk::Value
                }
                Node::OptionalParameterNode { .. } | Node::OptionalKeywordParameterNode { .. } => {
                    Pk::Opt
                }
                Node::WhileNode { .. } => {
                    let w = p.as_while_node().unwrap();
                    if w.is_begin_modifier() {
                        Pk::WhilePost
                    } else {
                        Pk::Loop {
                            cond: is(&w.predicate()),
                        }
                    }
                }
                Node::UntilNode { .. } => {
                    let w = p.as_until_node().unwrap();
                    if w.is_begin_modifier() {
                        Pk::WhilePost
                    } else {
                        Pk::Loop {
                            cond: is(&w.predicate()),
                        }
                    }
                }
                Node::IfNode { .. } => {
                    let n = p.as_if_node().unwrap();
                    let kw = n.if_keyword_loc();
                    Pk::If {
                        ternary: kw.is_none(),
                        modifier: kw.is_some_and(|k| k.as_slice() == b"if")
                            && n.end_keyword_loc().is_none(),
                        cond: is(&n.predicate()),
                    }
                }
                Node::UnlessNode { .. } => {
                    let n = p.as_unless_node().unwrap();
                    Pk::If {
                        ternary: false,
                        modifier: n.end_keyword_loc().is_none(),
                        cond: is(&n.predicate()),
                    }
                }
                Node::CaseNode { .. } => Pk::Case {
                    cond: p
                        .as_case_node()
                        .unwrap()
                        .predicate()
                        .is_some_and(|n| is(&n)),
                },
                Node::CaseMatchNode { .. } => Pk::Case {
                    cond: p
                        .as_case_match_node()
                        .unwrap()
                        .predicate()
                        .is_some_and(|n| is(&n)),
                },
                Node::WhenNode { .. } => Pk::BodyOwner {
                    body: p
                        .as_when_node()
                        .unwrap()
                        .statements()
                        .is_some_and(|s| is(&s.as_node())),
                },
                Node::InNode { .. } => Pk::BodyOwner {
                    body: p
                        .as_in_node()
                        .unwrap()
                        .statements()
                        .is_some_and(|s| is(&s.as_node())),
                },
                Node::ForNode { .. } => Pk::BodyOwner {
                    body: p
                        .as_for_node()
                        .unwrap()
                        .statements()
                        .is_some_and(|s| is(&s.as_node())),
                },
                Node::DefNode { .. } => Pk::Def {
                    endless: p.as_def_node().unwrap().equal_loc().is_some(),
                },
                Node::BlockNode { .. }
                | Node::LambdaNode { .. }
                | Node::ClassNode { .. }
                | Node::ModuleNode { .. }
                | Node::SingletonClassNode { .. } => Pk::Container,
                Node::AndNode { .. } => Pk::AndOr {
                    semantic: p.as_and_node().unwrap().operator_loc().as_slice() == b"and",
                },
                Node::OrNode { .. } => Pk::AndOr {
                    semantic: p.as_or_node().unwrap().operator_loc().as_slice() == b"or",
                },
                _ => Pk::Other,
            };
            return Parent { kind, idx: j };
        }
        Parent {
            kind: Pk::Nil,
            idx: 0,
        }
    }

    /// `statement_position?` of the node at stack index `a`.
    fn statement_position(&self, a: usize) -> bool {
        match self.parent(a).kind {
            Pk::Nil | Pk::Begin | Pk::Kwbegin | Pk::Container | Pk::Def { .. } => true,
            Pk::BodyOwner { body } => body,
            Pk::If { ternary: true, .. } => false,
            Pk::If { cond, .. } | Pk::Loop { cond } | Pk::Case { cond } => !cond,
            _ => false,
        }
    }

    /// `parentheses_required?(statement, parent)`.
    fn parentheses_required(&self, statement: &Node<'_>, par: Parent) -> bool {
        if low_precedence(statement) {
            return true;
        }
        if !command_call(statement) {
            return false;
        }
        if !is_assignment(par.kind) {
            return par.kind == Pk::Opt;
        }
        let mut a = par.idx;
        loop {
            let pp = self.parent(a);
            if is_assignment(pp.kind) {
                a = pp.idx;
            } else {
                break;
            }
        }
        !self.statement_position(a)
    }

    /// `too_long_when_joined?`.
    fn too_long_when_joined(&self, b: &BeginNode<'_>, statement: &Node<'_>) -> bool {
        let Some(max) = self.cfg.line_max else {
            return false;
        };
        let (s, e) = range(statement);
        if util::line0(self.src, s) != util::line0(self.src, e) {
            return false;
        }
        let mut length = self.src.text(s, e).chars().count() as i64;
        if low_precedence(statement) {
            length += if self.cfg.space_inside_parens { 4 } else { 2 };
        }
        let column = util::column(self.src, b.location().start() as usize) as i64;
        column + length > max
    }

    /// `allowable_kwbegin?` for the `kwbegin` at stack index `i`.
    fn allowable(&self, b: &BeginNode<'_>, ks: &Kids<'_>, par: Parent) -> bool {
        let count = ks.count();
        if count == 0 {
            return true;
        }
        if par.kind != Pk::Nil && count >= 2 {
            return true;
        }
        if first_child_rescue(ks) {
            return true;
        }
        // valid_context_using_only_begin?
        if is_assignment(par.kind) {
            let or = par.kind == (Pk::Asgn { or: true });
            if count != 1 {
                return true;
            }
            if let Kids::Stmts(v) = ks {
                let st = &v[0];
                if self.too_long_when_joined(b, st) {
                    return true;
                }
                if or && self.cfg.memoization {
                    let (s, e) = range(st);
                    if util::line0(self.src, s) != util::line0(self.src, e) && low_precedence(st) {
                        return true;
                    }
                }
            }
        }
        if matches!(par.kind, Pk::WhilePost | Pk::Send { .. } | Pk::AndOr { .. }) {
            return true;
        }
        ternary_requiring(ks, par)
    }

    /// `register_offense`: `None` when `end_cannot_join_statement_line?`.
    fn plan(&self, b: &BeginNode<'pr>, ks: &Kids<'pr>, par: Parent) -> Option<Plan> {
        let raw = &self.src.raw;
        let bk = b.begin_keyword_loc()?;
        let ek = b.end_keyword_loc()?;
        let (bs, be) = (bk.start() as usize, bk.end() as usize);
        let (es, ee) = (ek.start() as usize, ek.end() as usize);
        let multiline = util::line0(self.src, bs) != util::line0(self.src, ee);
        let use_modifier = multiline
            && matches!(
                par.kind,
                Pk::If {
                    modifier: true,
                    cond: false,
                    ..
                }
            );
        let code_after = self.code_after_end(es, ee);
        let end_break = left_space_newlines(raw, es);
        if !use_modifier && code_after {
            let statement_end = match ks {
                Kids::Empty => be,
                Kids::Stmts(v) => v.last().unwrap().location().end() as usize,
                Kids::Handler => handler_end(b),
            };
            if end_break != statement_end {
                return None;
            }
        }
        let first = match ks {
            Kids::Stmts(v) => Some(&v[0]),
            _ => None,
        };
        let corrector = (|| -> Result<Corrector, CorrectorError> {
            let mut c = Corrector::new(raw.len());
            if is_assignment(par.kind) || matches!(par.kind, Pk::Value | Pk::Opt) {
                // replace_begin_with_statement
                let first = first.ok_or(CorrectorError::OutOfBounds)?;
                let (fs, fe) = range(first);
                let mut text = self.src.text(fs, fe).into_owned();
                if self.parentheses_required(first, par) {
                    text = format!("({text})");
                }
                c.replace(bs, be, text)?;
                c.remove(be, fe)?;
                let comments = self.src.text(be, fs);
                if !lstrip(&comments).is_empty() {
                    let (ps, pe) = range(&self.stack[par.idx]);
                    c.insert_before(ps, pe, comments.into_owned())?;
                }
            } else if par.kind == (Pk::Def { endless: true }) {
                c.remove(left_space_newlines(raw, bs), right_space_newlines(raw, be))?;
            } else {
                c.remove(bs, be)?;
            }
            // correct_end
            if use_modifier {
                let (ks_, ce) = self.condition_range(&self.stack[par.idx]);
                let first = first.ok_or(CorrectorError::OutOfBounds)?;
                let (_, fe) = range(first);
                c.insert_after(fe, fe, format!(" {}", self.src.text(ks_, ce)))?;
                let e = util::whole_lines_removal(raw, ks_, ce);
                c.remove(e.begin, e.end)?;
            } else if code_after {
                c.remove(end_break, ee)?;
            } else {
                c.remove(es, ee)?;
            }
            Ok(c)
        })();
        Some(Plan {
            begin: bs,
            end: be,
            corrector,
        })
    }

    /// `condition_range` of a modifier `if`/`unless`.
    fn condition_range(&self, node: &Node<'_>) -> (usize, usize) {
        if let Some(i) = node.as_if_node() {
            let k = i.if_keyword_loc().map_or(0, |k| k.start() as usize);
            return (k, i.predicate().location().end() as usize);
        }
        let u = node.as_unless_node().unwrap();
        (
            u.unless_keyword_loc().start() as usize,
            u.predicate().location().end() as usize,
        )
    }

    /// `code_after_end_on_its_own_line?` for the `end` keyword `es..ee`.
    fn code_after_end(&self, es: usize, ee: usize) -> bool {
        if !util::begins_its_line(self.src, es) {
            return false;
        }
        let le = util::line_end_of(&self.src.raw, ee);
        let rest = self.src.text(ee, le);
        let rest = lstrip(&rest);
        !rest.is_empty() && !rest.starts_with('#')
    }

    /// Entering a `kwbegin` (on the stack's top).
    fn enter_kwbegin(&mut self, b: BeginNode<'pr>) {
        let i = self.stack.len() - 1;
        let par = self.parent(i);
        let ks = kids(&b);
        let offensive = !self.allowable(&b, &ks, par);
        let plan = self.plan(&b, &ks, par);
        let start = b.location().start() as usize;
        self.plans.insert(start, plan);
        let k = self.kws.len();
        self.kws.push(Kw {
            start,
            offensive,
            last: k + 1,
        });
        self.open.push(k);
        self.callbacks.push(Callback {
            at: start,
            items: vec![Item::Search(k)],
        });
    }

    fn enter(&mut self, node: Node<'pr>) {
        let kw = node
            .as_begin_node()
            .filter(|b| b.begin_keyword_loc().is_some());
        let cb = callbacks(&node, self.cfg.blocks);
        self.stack.push(node);
        if let Some(b) = kw {
            self.enter_kwbegin(b);
        }
        if let Some((at, items)) = cb
            && !items.is_empty()
        {
            self.callbacks.push(Callback { at, items });
        }
    }

    fn leave(&mut self) {
        if let Some(n) = self.stack.pop()
            && let Some(b) = n.as_begin_node()
            && b.begin_keyword_loc().is_some()
            && let Some(k) = self.open.pop()
        {
            self.kws[k].last = self.kws.len();
        }
    }

    /// Pushes a node its parent's visit function visited directly (without
    /// `visit`, so without `visit_branch_node_enter`).
    fn push_if_new(&mut self, node: Node<'pr>) -> bool {
        if self.stack.last().is_some_and(|t| key(t) == key(&node)) {
            return false;
        }
        self.enter(node);
        true
    }

    fn replay(self, enabled: &dyn Fn(usize, usize) -> bool) -> (Vec<Offense>, Vec<usize>) {
        let mut seen = HashSet::new();
        let mut offenses = vec![];
        let mut errors = vec![];
        let mut plans = self.plans;
        for cb in &self.callbacks {
            for item in &cb.items {
                let target = match *item {
                    Item::Register(s) => Some(s),
                    Item::Search(k) => (k..self.kws[k].last)
                        .rev()
                        .find(|&x| self.kws[x].offensive)
                        .map(|x| self.kws[x].start),
                };
                let Some(Some(plan)) = target.and_then(|s| plans.get_mut(&s)) else {
                    continue;
                };
                if !seen.insert((plan.begin, plan.end)) {
                    continue;
                }
                let on = enabled(plan.begin, plan.end);
                match &plan.corrector {
                    Ok(c) => offenses.push(Offense {
                        cop_name: COP_NAME.to_string(),
                        severity: Severity::Convention,
                        message: MSG.to_string(),
                        begin: plan.begin,
                        end: plan.end,
                        correctable: true,
                        corrector: Some(c.clone()),
                        ..Default::default()
                    }),
                    Err(_) if !on => offenses.push(Offense {
                        cop_name: COP_NAME.to_string(),
                        severity: Severity::Convention,
                        message: MSG.to_string(),
                        begin: plan.begin,
                        end: plan.end,
                        ..Default::default()
                    }),
                    Err(_) => {
                        errors.push(cb.at);
                        break;
                    }
                }
            }
        }
        (offenses, errors)
    }
}

/// `Node#assignment?`, which a setter `send`/`csend` answers too.
fn is_assignment(kind: Pk) -> bool {
    matches!(
        kind,
        Pk::Asgn { .. } | Pk::Send { setter: true } | Pk::Csend { setter: true }
    )
}

/// `ternary_operand_requiring_begin?`.
fn ternary_requiring(ks: &Kids<'_>, par: Parent) -> bool {
    if !matches!(par.kind, Pk::If { ternary: true, .. }) {
        return false;
    }
    match ks {
        Kids::Stmts(v) if v.len() == 1 => low_precedence(&v[0]),
        Kids::Handler => false,
        _ => true,
    }
}

/// The value and safe navigation of an operator write on a call or index.
fn op_write_value<'pr>(p: &Node<'pr>) -> (Node<'pr>, bool) {
    if let Some(n) = p.as_call_operator_write_node() {
        return (n.value(), n.is_safe_navigation());
    }
    if let Some(n) = p.as_call_or_write_node() {
        return (n.value(), n.is_safe_navigation());
    }
    if let Some(n) = p.as_call_and_write_node() {
        return (n.value(), n.is_safe_navigation());
    }
    if let Some(n) = p.as_index_operator_write_node() {
        return (n.value(), n.is_safe_navigation());
    }
    if let Some(n) = p.as_index_or_write_node() {
        return (n.value(), n.is_safe_navigation());
    }
    let n = p.as_index_and_write_node().unwrap();
    (n.value(), n.is_safe_navigation())
}

impl<'pr> Visit<'pr> for Checker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.leave();
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_statements_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_arguments_node(&mut self, node: &ArgumentsNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_arguments_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_else_node(&mut self, node: &ElseNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_else_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_ensure_node(&mut self, node: &EnsureNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_ensure_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_rescue_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_block_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_block_argument_node(&mut self, node: &BlockArgumentNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_block_argument_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_parameters_node(&mut self, node: &ParametersNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_parameters_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_call_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_constant_path_node(self, node);
        if pushed {
            self.leave();
        }
    }

    fn visit_splat_node(&mut self, node: &SplatNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_splat_node(self, node);
        if pushed {
            self.leave();
        }
    }

    /// Parser's `unless` puts the `else` body before the `then` body.
    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

/// `inspect_branches`' filter for one branch.
fn branch_item<'pr>(branch: Option<BeginNode<'pr>>, ternary: bool, items: &mut Vec<Item>) {
    let Some(b) = branch else {
        return;
    };
    if first_child_rescue(&kids(&b)) {
        return;
    }
    if ternary {
        let ks = kids(&b);
        let par = Parent {
            kind: Pk::If {
                ternary: true,
                modifier: false,
                cond: false,
            },
            idx: 0,
        };
        if ternary_requiring(&ks, par) {
            return;
        }
    }
    items.push(Item::Register(b.location().start() as usize));
}

/// `IfNode#branches` (Parser), as `kwbegin`s.
fn if_branches<'pr>(node: &ruby_prism::IfNode<'pr>, items: &mut Vec<Item>) {
    let ternary = node.if_keyword_loc().is_none();
    branch_item(sole_kwbegin(node.statements()), ternary, items);
    match node.subsequent() {
        None => {}
        Some(s) => {
            if let Some(elsif) = s.as_if_node() {
                if_branches(&elsif, items);
            } else if let Some(e) = s.as_else_node() {
                branch_item(sole_kwbegin(e.statements()), ternary, items);
            }
        }
    }
}

/// The callbacks (but `on_kwbegin`) a node fires when entered: the node's
/// start and its registrations.
fn callbacks(node: &Node<'_>, blocks: bool) -> Option<(usize, Vec<Item>)> {
    let at = range(node).0;
    let mut items = vec![];
    match node {
        Node::DefNode { .. } => {
            let d = node.as_def_node().unwrap();
            if let Some(b) = body_kwbegin(d.body())
                && d.equal_loc().is_none()
            {
                items.push(Item::Register(b.location().start() as usize));
            }
        }
        Node::IfNode { .. } => {
            let n = node.as_if_node().unwrap();
            let modifier = n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
                && n.end_keyword_loc().is_none();
            if !modifier {
                if_branches(&n, &mut items);
            }
        }
        Node::UnlessNode { .. } => {
            let n = node.as_unless_node().unwrap();
            if n.end_keyword_loc().is_some() {
                branch_item(sole_kwbegin(n.statements()), false, &mut items);
                if let Some(e) = n.else_clause() {
                    branch_item(sole_kwbegin(e.statements()), false, &mut items);
                }
            }
        }
        Node::CaseNode { .. } => {
            let n = node.as_case_node().unwrap();
            for w in n.conditions().iter() {
                if let Some(w) = w.as_when_node() {
                    branch_item(sole_kwbegin(w.statements()), false, &mut items);
                }
            }
            if let Some(e) = n.else_clause() {
                branch_item(sole_kwbegin(e.statements()), false, &mut items);
            }
        }
        Node::CaseMatchNode { .. } => {
            let n = node.as_case_match_node().unwrap();
            for w in n.conditions().iter() {
                if let Some(w) = w.as_in_node() {
                    branch_item(sole_kwbegin(w.statements()), false, &mut items);
                }
            }
            if let Some(e) = n.else_clause() {
                branch_item(sole_kwbegin(e.statements()), false, &mut items);
            }
        }
        Node::WhileNode { .. } => {
            let w = node.as_while_node().unwrap();
            if !w.is_begin_modifier() && w.end_keyword_loc().is_some() {
                branch_item(sole_kwbegin(w.statements()), false, &mut items);
            }
        }
        Node::UntilNode { .. } => {
            let w = node.as_until_node().unwrap();
            if !w.is_begin_modifier() && w.end_keyword_loc().is_some() {
                branch_item(sole_kwbegin(w.statements()), false, &mut items);
            }
        }
        Node::CallNode { .. } | Node::SuperNode { .. } | Node::ForwardingSuperNode { .. } => {
            if !blocks {
                return None;
            }
            let block = match node {
                Node::CallNode { .. } => node.as_call_node().unwrap().block(),
                Node::SuperNode { .. } => node.as_super_node().unwrap().block(),
                _ => node
                    .as_forwarding_super_node()
                    .unwrap()
                    .block()
                    .map(|b| b.as_node()),
            };
            let blk = block.and_then(|b| b.as_block_node())?;
            if blk.opening_loc().as_slice() == b"{" {
                return None;
            }
            if let Some(b) = body_kwbegin(blk.body()) {
                items.push(Item::Register(b.location().start() as usize));
            }
        }
        _ => return None,
    }
    Some((at, items))
}
