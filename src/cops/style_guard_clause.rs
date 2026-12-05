//! `Style/GuardClause`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two entry points. `on_def` (also
//! `define_method`/`define_singleton_method` blocks) looks at the method
//! body: a body that is an `if`, or a `begin` whose last child is one, is
//! checked as an "ending" conditional (`return unless cond`), and so,
//! recursively, is the `if` branch of every reported one. `on_if` flags an
//! `if`/`else` whose `if` or `else` branch is a single-line `raise`/`fail`/
//! `return`/`break`/`next` (or `x || raise`). Parser-vs-Prism mapping:
//!
//! * Parser `if` = Prism `IfNode`/`UnlessNode`, except an `InNode`'s
//!   pattern (Parser's `if_guard`/`unless_guard`). Parser's `if_branch` is
//!   Prism's `statements` for both (rubocop-ast swaps `unless` back);
//!   `else_branch` is the `ElseNode`'s statements or the `elsif` `IfNode`.
//!   A ternary has no `if_keyword_loc`; `modifier_form?` has no `end`.
//! * A branch or body of one statement is that statement; of two or more,
//!   a Parser `begin` ([`PNode::Stmts`]); a `ParenthesesNode` is a `begin`
//!   too, whose children are its statements.
//! * `statement?` looks at the Parser parent: a multi-statement
//!   `StatementsNode` is a `begin`/`kwbegin`; otherwise the node owning the
//!   `StatementsNode` decides (`ProgramNode` = no parent, a `def` unless
//!   endless, blocks, lambdas, `class`, `begin`/`rescue`/`ensure`, `when`,
//!   `in`, loops, parentheses and interpolation; a ternary's branches and
//!   `BEGIN`/`END` are not). A conditional that is not a statement of its
//!   parent (an argument, an assignment value, a condition) is never one.
//! * `assigned_lvar_used_in_if_branch?` collects Parser `lvasgn` names
//!   strictly below the condition (so `if x = y` itself does not count, but
//!   `if (x = y)` does): `LocalVariable*WriteNode`, and a
//!   `LocalVariableTargetNode` outside a pattern or `MatchWriteNode`; and
//!   `lvar` sources strictly below the `if` branch (`LocalVariableReadNode`).
//! * `find_heredoc_argument` follows Parser's `send`/`csend` (a Prism
//!   `CallNode` without a literal block) through its arguments (last first)
//!   and receiver; a heredoc is a string or xstring opening with `<<`, and
//!   its `heredoc_end` runs from the start of the terminator's line to its
//!   end (CR excluded).
//! * `consecutive_conditionals?` stops at the first earlier sibling that is
//!   Parser-`==` to the conditional (`style_redundant_self_assignment::
//!   parser_eq`, with the forwarding of the innermost `def`).
//!
//! The corrector is built with the calls upstream's makes, so the tree
//! (and a `ClobberingError`, reported as the cop's error) matches.

use super::style_redundant_self_assignment::parser_eq;
use super::util::{column, is_space, line_end_of, line_start_of, line0, whole_lines_removal};
use super::{CopError, FileContext};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::rstring::{State, unspell};
use crate::source::Quote;
use ruby_prism::{
    BlockArgumentNode, BlockNode, CallNode, DefNode, ElseNode, EnsureNode, IfNode, InNode,
    MatchPredicateNode, MatchRequiredNode, MatchWriteNode, Node, ParametersNode, RescueNode,
    StatementsNode, UnlessNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/GuardClause";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&GuardClause),
    notes: "Verified 2026-12-05: 0 diffs on spec corpus (7 configs), default/* + src/* (3411 offenses), repo + spec-suite difftests, -a/-A on repos and mini corpus, scratch stress (MinBodyLength 1/2/3/5/nil, 0/-1/'2' raise via bridge, AllowConsecutiveConditionals, Layout/LineLength Max 20/40/80/nil/disabled, Ruby 2.7/3.4, Prism, CRLF, Shift_JIS, heredocs, comments); corrector `ClobberingError`s reproduced as cop errors",
};

pub struct GuardClause;

pub struct Cfg {
    min_body_length: i64,
    allow_consecutive_conditionals: bool,
    /// `max_line_length`: `None` when `Layout/LineLength` is disabled.
    max_line_length: Option<i64>,
    /// `safe_autocorrect?`.
    safe: bool,
    /// The parser upstream builds the AST with (for Parser `==`).
    engine: parser_eq::Engine,
}

impl super::NativeCop for GuardClause {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['MinBodyLength'] || 1`; anything but a positive
        // integer raises (when first needed) upstream.
        let min_body_length = match cop_config.get("MinBodyLength") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => 1,
            Some(Value::Int(i)) if *i > 0 => *i,
            Some(other) => return Err(format!("MinBodyLength {}", other.inspect())),
        };
        let allow_consecutive_conditionals = cop_config
            .get("AllowConsecutiveConditionals")
            .is_some_and(Value::truthy);
        let max_line_length = if config.cop_enabled_in_config("Layout/LineLength") {
            let ll = config.for_cop_owned("Layout/LineLength");
            match ll.get("Max") {
                None | Some(Value::Nil) | Some(Value::Bool(false)) => Some(120),
                Some(Value::Int(i)) => Some(*i),
                Some(other) => return Err(format!("Layout/LineLength Max {}", other.inspect())),
            }
        } else {
            None
        };
        // `Offense#correction_safe` is `safe_autocorrect?`:
        // `cop_config.fetch('Safe', true) && cop_config.fetch('SafeAutoCorrect', true)`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(Value::truthy);
        Ok(Box::new(Cfg {
            min_body_length,
            allow_consecutive_conditionals,
            max_line_length,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            engine: parser_eq::Engine::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        check(file, self)
    }
}

/// Runs the cop over one file.
pub fn check(file: &FileContext<'_>, cfg: &Cfg) -> Vec<Offense> {
    let mut w = Walker {
        file,
        cfg,
        stack: vec![],
        forwarding: vec![],
        offenses: vec![],
        seen: HashSet::new(),
    };
    w.visit(&file.parse.node());
    w.offenses
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn loc(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// A Parser `if` node.
enum IfLike<'pr> {
    If(IfNode<'pr>),
    Unless(UnlessNode<'pr>),
}

/// A Parser node standing for a Prism branch or body: one statement, or a
/// `begin` of two or more.
enum PNode<'pr> {
    One(Node<'pr>),
    Stmts(StatementsNode<'pr>),
}

/// The Parser node of a `StatementsNode` (`None` when empty).
fn pnode(stmts: Option<StatementsNode<'_>>) -> Option<PNode<'_>> {
    let stmts = stmts?;
    let body = stmts.body();
    match body.len() {
        0 => None,
        1 => body.first().map(PNode::One),
        _ => Some(PNode::Stmts(stmts)),
    }
}

/// The Parser node of a `def`/block body.
fn body_pnode(body: Option<Node<'_>>) -> Option<PNode<'_>> {
    let body = body?;
    match body.as_statements_node() {
        Some(s) => pnode(Some(s)),
        None => Some(PNode::One(body)),
    }
}

/// The children of a Parser `begin` for a `ParenthesesNode`.
fn paren_children<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let p = node.as_parentheses_node()?;
    Some(match p.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    })
}

impl<'pr> PNode<'pr> {
    fn range(&self) -> (usize, usize) {
        match self {
            PNode::One(n) => range(n),
            PNode::Stmts(s) => {
                let body = s.body();
                let first = body.first().expect("statements");
                let last = body.last().expect("statements");
                (range(&first).0, range(&last).1)
            }
        }
    }

    /// The children when this is a Parser `begin`.
    fn begin_children(&self) -> Option<Vec<Node<'pr>>> {
        match self {
            PNode::Stmts(s) => Some(s.body().iter().collect()),
            PNode::One(n) => paren_children(n),
        }
    }

    fn if_like(&self) -> Option<IfLike<'pr>> {
        match self {
            PNode::One(n) => IfLike::from_node(n),
            PNode::Stmts(_) => None,
        }
    }

    /// `unwrap_begin`: the first child of nested `begin`s.
    fn unwrap_begin(self) -> Option<Node<'pr>> {
        match self {
            PNode::Stmts(s) => s.body().first().and_then(unwrap_begin),
            PNode::One(n) => unwrap_begin(n),
        }
    }
}

fn unwrap_begin(node: Node<'_>) -> Option<Node<'_>> {
    match paren_children(&node) {
        Some(children) => children.into_iter().next().and_then(unwrap_begin),
        None => Some(node),
    }
}

impl<'pr> IfLike<'pr> {
    fn from_node(node: &Node<'pr>) -> Option<IfLike<'pr>> {
        if let Some(n) = node.as_if_node() {
            return Some(IfLike::If(n));
        }
        node.as_unless_node().map(IfLike::Unless)
    }

    fn node(&self) -> Node<'pr> {
        match self {
            IfLike::If(n) => n.as_node(),
            IfLike::Unless(n) => n.as_node(),
        }
    }

    fn range(&self) -> (usize, usize) {
        range(&self.node())
    }

    /// `loc.keyword` (`None` for a ternary).
    fn kw(&self) -> Option<(usize, usize)> {
        match self {
            IfLike::If(n) => n.if_keyword_loc().map(|l| loc(&l)),
            IfLike::Unless(n) => Some(loc(&n.unless_keyword_loc())),
        }
    }

    /// `keyword`: `if`, `unless`, `elsif`, or empty for a ternary.
    fn keyword(&self) -> &'pr [u8] {
        match self {
            IfLike::If(n) => n.if_keyword_loc().map_or(b"", |l| l.as_slice()),
            IfLike::Unless(n) => n.unless_keyword_loc().as_slice(),
        }
    }

    fn inverse_keyword(&self) -> &'static str {
        match self.keyword() {
            b"if" => "unless",
            b"unless" => "if",
            _ => "",
        }
    }

    fn ternary(&self) -> bool {
        matches!(self, IfLike::If(n) if n.if_keyword_loc().is_none())
    }

    fn end_kw(&self) -> Option<(usize, usize)> {
        match self {
            IfLike::If(n) => n.end_keyword_loc().map(|l| loc(&l)),
            IfLike::Unless(n) => n.end_keyword_loc().map(|l| loc(&l)),
        }
    }

    fn modifier_form(&self) -> bool {
        matches!(self.keyword(), b"if" | b"unless") && self.end_kw().is_none()
    }

    fn elsif(&self) -> bool {
        self.keyword() == b"elsif"
    }

    fn condition(&self) -> Node<'pr> {
        match self {
            IfLike::If(n) => n.predicate(),
            IfLike::Unless(n) => n.predicate(),
        }
    }

    /// `loc.begin` when it is `then`.
    fn then_loc(&self) -> Option<(usize, usize)> {
        let l = match self {
            IfLike::If(n) => n.then_keyword_loc(),
            IfLike::Unless(n) => n.then_keyword_loc(),
        }?;
        (l.as_slice() == b"then").then(|| loc(&l))
    }

    fn if_branch(&self) -> Option<PNode<'pr>> {
        match self {
            IfLike::If(n) => pnode(n.statements()),
            IfLike::Unless(n) => pnode(n.statements()),
        }
    }

    fn else_node(&self) -> Option<ElseNode<'pr>> {
        match self {
            IfLike::If(n) => n.subsequent().and_then(|s| s.as_else_node()),
            IfLike::Unless(n) => n.else_clause(),
        }
    }

    fn elsif_node(&self) -> Option<IfNode<'pr>> {
        match self {
            IfLike::If(n) => n.subsequent().and_then(|s| s.as_if_node()),
            IfLike::Unless(_) => None,
        }
    }

    fn has_else(&self) -> bool {
        self.else_node().is_some() || self.elsif_node().is_some()
    }

    /// `loc.else`.
    fn else_kw(&self) -> Option<(usize, usize)> {
        if let Some(e) = self.else_node() {
            return Some(loc(&e.else_keyword_loc()));
        }
        self.elsif_node()
            .and_then(|n| n.if_keyword_loc())
            .map(|l| loc(&l))
    }

    fn else_branch(&self) -> Option<PNode<'pr>> {
        if let Some(e) = self.else_node() {
            return pnode(e.statements());
        }
        self.elsif_node().map(|n| PNode::One(n.as_node()))
    }

    fn elsif_conditional(&self) -> bool {
        self.elsif_node().is_some()
    }
}

/// Which branch holds the guard clause.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    If,
    Else,
}

/// The Parser parent of an "ending" conditional, as `statement?` and
/// `consecutive_conditionals?` need it.
enum Ctx<'pr> {
    /// A `def`/`defs`/block: `statement?` unless the `def` is endless; no
    /// earlier child is an `if`.
    Container { statement: bool },
    /// A `begin` with these children.
    Begin(Vec<Node<'pr>>),
    /// An `if` whose `if` branch it is; whether that `if`'s condition is
    /// itself an `if`.
    If { condition_is_if: bool },
}

impl Ctx<'_> {
    fn statement(&self) -> bool {
        match self {
            Ctx::Container { statement } => *statement,
            Ctx::Begin(_) | Ctx::If { .. } => true,
        }
    }
}

/// Upstream raised from the corrector block (a `ClobberingError`).
struct Raised;

struct Walker<'f, 'a> {
    file: &'f FileContext<'a>,
    cfg: &'f Cfg,
    /// Prism ancestors (and the node itself) of the node being visited;
    /// `None` for the enter hook of a node whose typed visit pushes it.
    stack: Vec<Option<Node<'a>>>,
    /// `parser_eq::def_forwarding` of the enclosing `def`s.
    forwarding: Vec<u8>,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

/// Node types a default visit reaches through their typed `visit_*`
/// method as well as through `visit` (which runs the enter hook).
fn pushed_by_typed_visit(node: &Node<'_>) -> bool {
    node.as_statements_node().is_some()
        || node.as_else_node().is_some()
        || node.as_ensure_node().is_some()
        || node.as_rescue_node().is_some()
        || node.as_block_node().is_some()
        || node.as_arguments_node().is_some()
        || node.as_block_argument_node().is_some()
        || node.as_parameters_node().is_some()
}

impl<'a> Visit<'a> for Walker<'_, 'a> {
    fn visit_branch_node_enter(&mut self, node: Node<'a>) {
        if pushed_by_typed_visit(&node) {
            self.stack.push(None);
        } else {
            self.stack.push(Some(node));
        }
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'a>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_statements_node(self, node);
        self.stack.pop();
    }

    fn visit_else_node(&mut self, node: &ElseNode<'a>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_else_node(self, node);
        self.stack.pop();
    }

    fn visit_ensure_node(&mut self, node: &EnsureNode<'a>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_ensure_node(self, node);
        self.stack.pop();
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'a>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_rescue_node(self, node);
        self.stack.pop();
    }

    fn visit_block_node(&mut self, node: &BlockNode<'a>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_block_node(self, node);
        self.stack.pop();
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'a>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_arguments_node(self, node);
        self.stack.pop();
    }

    fn visit_block_argument_node(&mut self, node: &BlockArgumentNode<'a>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_block_argument_node(self, node);
        self.stack.pop();
    }

    fn visit_parameters_node(&mut self, node: &ParametersNode<'a>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_parameters_node(self, node);
        self.stack.pop();
    }

    fn visit_def_node(&mut self, node: &DefNode<'a>) {
        // `on_def`/`on_defs`.
        let endless = node.end_keyword_loc().is_none();
        let start = node.location().start() as usize;
        self.forwarding
            .push(parser_eq::def_forwarding(node.parameters()));
        self.on_def(body_pnode(node.body()), !endless, start);
        ruby_prism::visit_def_node(self, node);
        self.forwarding.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'a>) {
        // `on_block` for `define_method`/`define_singleton_method`.
        if matches!(
            node.name().as_slice(),
            b"define_method" | b"define_singleton_method"
        ) && let Some(block) = node.block().and_then(|b| b.as_block_node())
        {
            let start = node.location().start() as usize;
            self.on_def(body_pnode(block.body()), true, start);
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_if_node(&mut self, node: &IfNode<'a>) {
        if !self.is_pattern_guard(&node.as_node()) {
            self.on_if(IfLike::If(node.as_node().as_if_node().expect("if")));
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'a>) {
        if !self.is_pattern_guard(&node.as_node()) {
            self.on_if(IfLike::Unless(
                node.as_node().as_unless_node().expect("unless"),
            ));
        }
        ruby_prism::visit_unless_node(self, node);
    }
}

impl<'f, 'a> Walker<'f, 'a> {
    /// The Prism ancestors of the node being visited, nearest first (the
    /// node itself excluded).
    fn ancestors(&self) -> impl Iterator<Item = &Node<'a>> {
        self.stack.iter().rev().flatten().skip(1)
    }

    /// An `IfNode`/`UnlessNode` that is an `InNode`'s pattern is Parser's
    /// `if_guard`/`unless_guard`.
    fn is_pattern_guard(&self, node: &Node<'a>) -> bool {
        self.ancestors()
            .next()
            .and_then(|p| p.as_in_node())
            .is_some_and(|i| range(&i.pattern()) == range(node))
    }

    /// `statement?` for the `if` being visited, from its Prism ancestors.
    fn statement_from_stack(&self) -> bool {
        let mut anc = self.ancestors();
        let Some(parent) = anc.next() else {
            return true;
        };
        if let Some(s) = parent.as_statements_node() {
            if s.body().len() >= 2 {
                // A `begin` (or `kwbegin`) holding it.
                return true;
            }
            let Some(owner) = anc.next() else {
                return true;
            };
            if owner.as_else_node().is_some() {
                return match anc.next() {
                    Some(o) => match o.as_if_node() {
                        // A ternary's branch.
                        Some(i) => i.if_keyword_loc().is_some(),
                        None => {
                            o.as_unless_node().is_some()
                                || o.as_case_node().is_some()
                                || o.as_case_match_node().is_some()
                                || o.as_begin_node().is_some()
                        }
                    },
                    None => false,
                };
            }
            if let Some(d) = owner.as_def_node() {
                return d.end_keyword_loc().is_some();
            }
            if let Some(i) = owner.as_if_node() {
                return i.if_keyword_loc().is_some();
            }
            return owner.as_program_node().is_some()
                || owner.as_block_node().is_some()
                || owner.as_lambda_node().is_some()
                || owner.as_class_node().is_some()
                || owner.as_module_node().is_some()
                || owner.as_singleton_class_node().is_some()
                || owner.as_begin_node().is_some()
                || owner.as_rescue_node().is_some()
                || owner.as_ensure_node().is_some()
                || owner.as_unless_node().is_some()
                || owner.as_when_node().is_some()
                || owner.as_in_node().is_some()
                || owner.as_while_node().is_some()
                || owner.as_until_node().is_some()
                || owner.as_for_node().is_some()
                || owner.as_parentheses_node().is_some()
                || owner.as_embedded_statements_node().is_some();
        }
        if parent.as_parentheses_node().is_some() {
            return true;
        }
        false
    }

    fn on_def(&mut self, body: Option<PNode<'a>>, statement: bool, start: usize) {
        let Some(body) = body else { return };
        if self
            .check_ending_body(&body, Ctx::Container { statement })
            .is_err()
        {
            self.raised(start);
        }
    }

    /// Records the `ClobberingError` upstream's callback at the node
    /// starting at `start` raised.
    fn raised(&self, start: usize) {
        let src = self.file.source;
        self.file.cop_error(CopError {
            cop: COP_NAME,
            line: Some(line0(src, start) as u64 + 1),
            column: Some(column(src, start) as u64),
            class: "Parser::ClobberingError".into(),
            message: "Parser::Source::TreeRewriter detected clobbering".into(),
        });
    }

    fn check_ending_body(&mut self, body: &PNode<'a>, ctx: Ctx<'a>) -> Result<(), Raised> {
        if let Some(node) = body.if_like() {
            return self.check_ending_if(node, ctx);
        }
        if let Some(children) = body.begin_children()
            && let Some(last) = children.last().and_then(IfLike::from_node)
        {
            return self.check_ending_if(last, Ctx::Begin(children));
        }
        Ok(())
    }

    fn check_ending_if(&mut self, node: IfLike<'a>, ctx: Ctx<'a>) -> Result<(), Raised> {
        if self.accepted_form(&node, true, ctx.statement()) || !self.min_body_length(&node) {
            return Ok(());
        }
        if self.cfg.allow_consecutive_conditionals && self.consecutive_conditionals(&ctx, &node) {
            return Ok(());
        }
        let scope = Quote {
            text: "return".into(),
            binary: false,
        };
        self.register_offense(&node, scope, node.inverse_keyword(), None)?;
        if let Some(branch) = node.if_branch() {
            let condition_is_if = IfLike::from_node(&node.condition()).is_some();
            self.check_ending_body(&branch, Ctx::If { condition_is_if })?;
        }
        Ok(())
    }

    fn consecutive_conditionals(&self, ctx: &Ctx<'a>, node: &IfLike<'a>) -> bool {
        match ctx {
            Ctx::Container { .. } => false,
            Ctx::If { condition_is_if } => *condition_is_if,
            Ctx::Begin(children) => {
                let me = node.range();
                let mut acc = false;
                for child in children {
                    if range(child) == me || self.parser_equal(child, &node.node()) {
                        return acc;
                    }
                    acc = IfLike::from_node(child).is_some();
                }
                acc
            }
        }
    }

    /// Parser's structural `==`.
    fn parser_equal(&self, a: &Node<'a>, b: &Node<'a>) -> bool {
        use std::os::unix::ffi::OsStrExt;
        let o = parser_eq::Options {
            source: &self.file.source.raw,
            path: self.file.path.as_os_str().as_bytes(),
            engine: self.cfg.engine,
            forwarding: self.forwarding.last().copied().unwrap_or(0),
        };
        parser_eq::equal(&o, Some(a), Some(b))
    }

    fn min_body_length(&self, node: &IfLike<'a>) -> bool {
        let src = self.file.source;
        let (Some(end), Some(kw)) = (node.end_kw(), node.kw()) else {
            return false;
        };
        (line0(src, end.0) as i64 - line0(src, kw.0) as i64) > self.cfg.min_body_length
    }

    fn on_if(&mut self, node: IfLike<'a>) {
        let statement = self.statement_from_stack();
        if self.accepted_form(&node, false, statement) {
            return;
        }
        let (guard_clause, kw, side) = if let Some(g) = node.if_branch().and_then(guard_clause) {
            (
                g,
                std::str::from_utf8(node.keyword()).unwrap_or(""),
                Side::If,
            )
        } else if let Some(g) = node.else_branch().and_then(guard_clause) {
            (g, node.inverse_keyword(), Side::Else)
        } else {
            return;
        };
        let (source_range, and_or) = guard_clause;
        let guard = (!and_or).then_some(side);
        let src = self.file.source.quote(source_range.0, source_range.1);
        let start = node.range().0;
        if self.register_offense(&node, src, kw, guard).is_err() {
            self.raised(start);
        }
    }

    fn accepted_form(&self, node: &IfLike<'a>, ending: bool, statement: bool) -> bool {
        if self.accepted_if(node, ending) || self.multiline(&node.condition()) {
            return true;
        }
        !statement
    }

    fn accepted_if(&self, node: &IfLike<'a>, ending: bool) -> bool {
        if node.modifier_form()
            || node.ternary()
            || node.elsif_conditional()
            || self.assigned_lvar_used_in_if_branch(node)
        {
            return true;
        }
        if ending {
            node.has_else()
        } else {
            !node.has_else() || node.elsif()
        }
    }

    fn multiline(&self, node: &Node<'_>) -> bool {
        let (b, e) = range(node);
        let src = self.file.source;
        line0(src, b) != line0(src, e)
    }

    fn assigned_lvar_used_in_if_branch(&self, node: &IfLike<'a>) -> bool {
        let Some(if_branch) = node.if_branch() else {
            return false;
        };
        let mut assigned = Lvasgns::default();
        let condition = node.condition();
        match condition.as_local_variable_write_node() {
            // The condition itself is not its own descendant.
            Some(w) => assigned.visit(&w.value()),
            None => assigned.visit(&condition),
        }
        if assigned.names.is_empty() {
            return false;
        }
        let mut used = Lvars::default();
        match &if_branch {
            PNode::Stmts(s) => {
                for n in s.body().iter() {
                    used.visit(&n);
                }
            }
            PNode::One(n) => {
                if n.as_local_variable_read_node().is_none() {
                    used.visit(n);
                }
            }
        }
        assigned.names.iter().any(|a| used.sources.contains(a))
    }

    fn too_long_for_single_line(&self, node: &IfLike<'a>, example: &str) -> bool {
        let Some(max) = self.cfg.max_line_length else {
            return false;
        };
        // `example.length`: bytes in a binary source (whose text is
        // spelled).
        let length = if self.file.source.encoding().is_binary() {
            unspell(example).len()
        } else {
            example.chars().count()
        };
        (column(self.file.source, node.range().0) + length) as i64 > max
    }

    fn trivial(&self, node: &IfLike<'a>) -> bool {
        let Some(if_branch) = node.if_branch() else {
            return false;
        };
        // `branches.one?` (else? only when there is no `elsif` here).
        let one = !node.has_else() || node.else_branch().is_none();
        one && if_branch.if_like().is_none() && if_branch.begin_children().is_none()
    }

    fn register_offense(
        &mut self,
        node: &IfLike<'a>,
        scope: Quote,
        conditional_keyword: &str,
        guard: Option<Side>,
    ) -> Result<(), Raised> {
        let src = self.file.source;
        let condition = range(&node.condition());
        let condition = src.quote(condition.0, condition.1);
        // Interpolated into `example`, which `format` quotes.
        let message_state = Quote::state_of([&scope, &condition], State::FORMATTED_BINARY);
        let (scope_exiting_keyword, condition) = (scope.text, condition.text);
        let mut example = format!("{scope_exiting_keyword} {conditional_keyword} {condition}");
        let mut replacement = None;
        if self.too_long_for_single_line(node, &example) {
            if self.trivial(node) {
                return Ok(());
            }
            example = format!("{conditional_keyword} {condition}; {scope_exiting_keyword}; end");
            replacement = Some(format!(
                "{conditional_keyword} {condition}\n  {scope_exiting_keyword}"
            ));
        }
        let kw = node.kw().expect("keyword");
        if !self.seen.insert(kw) {
            return Ok(());
        }
        let message = format!(
            "Use a guard clause (`{example}`) instead of wrapping the code inside a conditional expression."
        );
        let mut corrector = None;
        if self.file.enabled_lines(COP_NAME, kw.0, kw.1)
            && !(node.has_else() && guard.is_none())
            && !self.code_after_end_needs_conditional(node, guard)
        {
            match self.autocorrect(node, &example, replacement.as_deref(), guard) {
                Ok(c) => corrector = Some(c).filter(|c| !c.is_empty()),
                Err(_) => return Err(Raised),
            }
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin: kw.0,
            end: kw.1,
            correctable: corrector.is_some(),
            correction_safe: self.cfg.safe,
            corrector,
            ..Default::default()
        });
        Ok(())
    }

    fn branches(
        &self,
        node: &IfLike<'a>,
        guard: Option<Side>,
    ) -> (Option<PNode<'a>>, Option<PNode<'a>>) {
        if guard == Some(Side::Else) {
            (node.else_branch(), node.if_branch())
        } else {
            (node.if_branch(), node.else_branch())
        }
    }

    fn code_after_end_needs_conditional(&self, node: &IfLike<'a>, guard: Option<Side>) -> bool {
        let (guard_branch, _) = self.branches(node, guard);
        if guard_branch.and_then(|b| self.find_heredoc(b)).is_none() {
            return false;
        }
        let Some(end) = node.end_kw() else {
            return false;
        };
        let raw = &self.file.source.raw;
        let rest = &raw[end.1..line_end_of(raw, end.1)];
        let rest = &rest[rest.iter().take_while(|&&b| is_space(b)).count()..];
        !(rest.is_empty() || matches!(rest[0], b'#' | b';' | b')' | b']' | b'}'))
    }

    /// `find_heredoc_argument`: the heredoc's `loc.heredoc_end`.
    fn find_heredoc(&self, node: PNode<'a>) -> Option<(usize, usize)> {
        self.find_heredoc_node(node.unwrap_begin()?)
    }

    fn find_heredoc_node(&self, node: Node<'a>) -> Option<(usize, usize)> {
        let node = unwrap_begin(node)?;
        if let Some(closing) = heredoc_closing(&node) {
            let raw = &self.file.source.raw;
            let start = line_start_of(self.file.source, closing);
            return Some((start, line_end_of(raw, closing)));
        }
        let call = node.as_call_node()?;
        if call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return None;
        }
        if let Some(args) = call.arguments() {
            let args: Vec<Node<'a>> = args.arguments().iter().collect();
            for arg in args.into_iter().rev() {
                if let Some(h) = self.find_heredoc_node(arg) {
                    return Some(h);
                }
            }
        }
        self.find_heredoc_node(call.receiver()?)
    }

    fn autocorrect(
        &self,
        node: &IfLike<'a>,
        example: &str,
        multiline_replacement: Option<&str>,
        guard: Option<Side>,
    ) -> Result<Corrector, crate::corrector::CorrectorError> {
        let raw = &self.file.source.raw;
        let mut c = Corrector::new(raw.len());
        let kw = node.kw().expect("keyword");
        let cond = range(&node.condition());
        let range = (kw.0.min(cond.0), kw.1.max(cond.1));
        // A binary source's text is spelled: write its bytes.
        let text = multiline_replacement.unwrap_or(example);
        let text = if self.file.source.encoding().is_binary() {
            unspell(text).into_owned()
        } else {
            text.as_bytes().to_vec()
        };
        c.replace(range.0, range.1, text)?;
        if let Some(t) = node.then_loc() {
            c.replace(t.0, t.1, "\n")?;
        }
        let (guard_branch, leave_branch) = self.branches(node, guard);
        let heredoc = guard_branch.and_then(|b| self.find_heredoc(b));
        if multiline_replacement.is_some() {
            let at = match (guard, heredoc) {
                (Some(_), Some(h)) => h,
                _ => range,
            };
            c.insert_after(at.0, at.1, "\nend")?;
        }
        let end = node.end_kw().expect("end");
        if let Some(heredoc) = heredoc {
            // `autocorrect_heredoc_argument`.
            let line = self.file.source.line_text(line0(self.file.source, end.0));
            let stripped = line
                .trim_matches(|ch: char| ch == '\0' || ch.is_ascii_whitespace() || ch == '\x0b');
            if stripped.as_bytes() == &raw[end.0..end.1] {
                self.remove_whole_lines(&mut c, end)?;
            } else {
                c.remove(end.0, end.1)?;
            }
            if !node.has_else() {
                return Ok(c);
            }
            if let Some(leave) = leave_branch {
                let r = leave.range();
                self.remove_whole_lines(&mut c, r)?;
                let text = format!("\n{}", self.file.source.text(r.0, r.1));
                c.insert_after(heredoc.0, heredoc.1, text)?;
            }
            self.remove_whole_lines(&mut c, node.else_kw().expect("else"))?;
            let r = self.branch_to_remove(node, guard);
            self.remove_whole_lines(&mut c, r)?;
            return Ok(c);
        }
        c.remove(end.0, end.1)?;
        if !node.has_else() {
            return Ok(c);
        }
        let e = node.else_kw().expect("else");
        c.remove(e.0, e.1)?;
        let r = self.branch_to_remove(node, guard);
        c.remove(r.0, r.1)?;
        Ok(c)
    }

    fn branch_to_remove(&self, node: &IfLike<'a>, guard: Option<Side>) -> (usize, usize) {
        let branch = match guard {
            Some(Side::Else) => node.else_branch(),
            _ => node.if_branch(),
        };
        branch.expect("branch").range()
    }

    fn remove_whole_lines(
        &self,
        c: &mut Corrector,
        r: (usize, usize),
    ) -> Result<(), crate::corrector::CorrectorError> {
        let e = whole_lines_removal(&self.file.source.raw, r.0, r.1);
        c.remove(e.begin, e.end)
    }
}

/// `guard_clause?` on a branch: the matched node's range and whether it is
/// the right-hand side of an `and`/`or` (then the source reported is the
/// whole `and`/`or`, which is the branch).
fn guard_clause(branch: PNode<'_>) -> Option<((usize, usize), bool)> {
    let PNode::One(n) = branch else {
        return None;
    };
    let whole = range(&n);
    let (target, and_or) = if let Some(a) = n.as_and_node() {
        (a.right(), true)
    } else if let Some(o) = n.as_or_node() {
        (o.right(), true)
    } else {
        (n, false)
    };
    // `single_line?`.
    if !match_guard_clause(&target) || target.location().as_slice().contains(&b'\n') {
        return None;
    }
    Some((whole, and_or))
}

/// `(send nil? {:raise :fail} ...)`, `return`, `break` or `next`.
fn match_guard_clause(node: &Node<'_>) -> bool {
    if node.as_return_node().is_some()
        || node.as_break_node().is_some()
        || node.as_next_node().is_some()
    {
        return true;
    }
    node.as_call_node().is_some_and(|c| {
        c.receiver().is_none()
            && matches!(c.name().as_slice(), b"raise" | b"fail")
            && !c.block().is_some_and(|b| b.as_block_node().is_some())
    })
}

/// The terminator offset of a heredoc string, if `node` is one.
fn heredoc_closing(node: &Node<'_>) -> Option<usize> {
    let (opening, closing) = if let Some(s) = node.as_string_node() {
        (s.opening_loc(), s.closing_loc())
    } else if let Some(s) = node.as_interpolated_string_node() {
        (s.opening_loc(), s.closing_loc())
    } else if let Some(s) = node.as_x_string_node() {
        (Some(s.opening_loc()), Some(s.closing_loc()))
    } else {
        let s = node.as_interpolated_x_string_node()?;
        (Some(s.opening_loc()), Some(s.closing_loc()))
    };
    if !opening?.as_slice().starts_with(b"<<") {
        return None;
    }
    Some(closing?.start() as usize)
}

/// Parser `lvasgn` names below a node.
#[derive(Default)]
struct Lvasgns {
    names: Vec<Vec<u8>>,
    in_pattern: bool,
}

impl<'pr> Visit<'pr> for Lvasgns {
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.names.push(node.name().as_slice().to_vec());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.names.push(node.name().as_slice().to_vec());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.names.push(node.name().as_slice().to_vec());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.names.push(node.name().as_slice().to_vec());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        if !self.in_pattern {
            self.names.push(node.name().as_slice().to_vec());
        }
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // `match_with_lvasgn` has no `lvasgn` children.
        self.visit_call_node(&node.call());
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, true);
        self.visit(&node.pattern());
        self.in_pattern = saved;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        let saved = std::mem::replace(&mut self.in_pattern, true);
        self.visit(&node.pattern());
        self.in_pattern = saved;
    }

    fn visit_match_required_node(&mut self, node: &MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        let saved = std::mem::replace(&mut self.in_pattern, true);
        self.visit(&node.pattern());
        self.in_pattern = saved;
    }

    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, false);
        ruby_prism::visit_pinned_expression_node(self, node);
        self.in_pattern = saved;
    }
}

/// Parser `lvar` sources below a node.
#[derive(Default)]
struct Lvars {
    sources: HashSet<Vec<u8>>,
}

impl<'pr> Visit<'pr> for Lvars {
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        self.sources.insert(node.location().as_slice().to_vec());
    }
}

#[cfg(test)]
mod tests {
    //! Spot checks; expectations taken from upstream RuboCop 1.92.3.

    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (line, message example, correctable) per offense, and the source
    /// with every correction applied.
    fn run(src: &str, options: &str) -> (Vec<(usize, String, bool)>, String) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-guard-clause-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!(
                "AllCops:\n  TargetRubyVersion: 3.3\nLayout/LineLength:\n  Max: 80\nStyle/GuardClause:\n  Enabled: true\n{options}"
            ),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = GuardClause.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let mut all = Corrector::new(source.raw.len());
        let summary = offenses
            .iter()
            .map(|o| {
                if let Some(c) = &o.corrector {
                    all.merge(c).unwrap();
                }
                let m = &o.message;
                let ex = m[m.find('`').unwrap() + 1..m.rfind('`').unwrap()].to_string();
                (source.line_index().line_col(o.begin).0, ex, o.correctable)
            })
            .collect();
        let corrected = String::from_utf8(all.rewrite(&source.raw)).unwrap();
        (summary, corrected)
    }

    #[test]
    fn ending_if() {
        let (o, c) = run("def f\n  if x\n    work\n  end\nend\n", "");
        assert_eq!(o, vec![(2, "return unless x".into(), true)]);
        assert_eq!(c, "def f\n  return unless x\n    work\n  \nend\n");
        let (o, _) = run("def f\n  a\n  unless x\n    work\n  end\nend\n", "");
        assert_eq!(o, vec![(3, "return if x".into(), true)]);
        // Endless def bodies are not statements; assigned lvars are used.
        assert!(run("def f = if x then work end\n", "").0.is_empty());
        assert!(
            run("def f\n  if (y = x)\n    foo(y)\n  end\nend\n", "")
                .0
                .is_empty()
        );
    }

    #[test]
    fn guard_branches() {
        let (o, c) = run("if a\n  raise 'x'\nelse\n  ok\nend\n", "");
        assert_eq!(o, vec![(1, "raise 'x' if a".into(), true)]);
        assert_eq!(c, "raise 'x' if a\n  \n\n  ok\n\n");
        let (o, _) = run("if a\n  ok\nelse\n  foo || raise('x')\nend\n", "");
        assert_eq!(o, vec![(1, "foo || raise('x') unless a".into(), false)]);
        assert!(
            run("x = if a\n  raise 'x'\nelse\n  ok\nend\n", "")
                .0
                .is_empty()
        );
        assert!(
            run("if a\n  raise 'x'\nelsif b\n  ok\nend\n", "")
                .0
                .is_empty()
        );
    }

    #[test]
    fn consecutive_conditionals() {
        let src = "def f\n  if a\n    work(1)\n  end\n  if a\n    work 1\n  end\nend\n";
        let opt = "  AllowConsecutiveConditionals: true\n";
        // Parser `==` siblings: the earlier one stops the scan.
        assert_eq!(run(src, opt).0.len(), 1);
        let src = "def f\n  if a\n    work\n  end\n  if b\n    work\n  end\nend\n";
        assert!(run(src, opt).0.is_empty());
    }

    #[test]
    fn min_body_length() {
        let src = "def f\n  if x\n    work\n  end\nend\n";
        assert!(run(src, "  MinBodyLength: 2\n").0.is_empty());
        let cfg = |v: &str| {
            let dir = std::env::temp_dir().join(format!(
                "rubocop-native-guard-clause-cfg-{}-{}",
                std::process::id(),
                N.fetch_add(1, Ordering::SeqCst)
            ));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(
                dir.join(".rubocop.yml"),
                format!("Style/GuardClause:\n  MinBodyLength: {v}\n"),
            )
            .unwrap();
            let mut opts = ConfigOptions::new(dir.clone());
            opts.home = None;
            opts.xdg_config_home = None;
            let store = ConfigStore::new(opts).unwrap();
            let config = store.for_dir(&dir).unwrap();
            GuardClause
                .configure(&config.for_badge_owned(COP_NAME), &config)
                .is_ok()
        };
        assert!(!cfg("0"));
        assert!(cfg("~"));
    }
}
