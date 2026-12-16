//! `Lint/UnreachableCode`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_begin`/`on_kwbegin` on every Parser
//! statement sequence: once a non-final statement is a flow expression,
//! every following statement is an offense. `flow_expression?` registers
//! redefinitions of `raise`/`fail`/`throw`/`exit`/`exit!`/`abort` (`def`
//! and `defs`) as a side effect, only for the definitions it reaches, and
//! `instance_eval` blocks silence receiverless flow calls while the
//! Commissioner is inside them. Both pieces of state are order dependent,
//! so this is one pre-order walk in Parser's child order.
//!
//! Parser-vs-Prism mapping:
//!
//! * `begin`: a `StatementsNode` with two or more statements, except the
//!   statements of a `ParenthesesNode` or an `EmbeddedStatementsNode`
//!   (`#{}`), which are themselves the `begin` (with any number of
//!   children), and those of a keyword `BeginNode` without `rescue`/`ensure`.
//! * `kwbegin`: a keyword `BeginNode`; its children are its statements, or
//!   the single `rescue`/`ensure` node when it has one (never a flow
//!   expression).
//! * An `if`/`case` branch is its `StatementsNode` (a single node or a
//!   `begin`, both of which are flow expressions when any statement is).
//! * `unless` is Parser's `if` with the branches swapped: `if_branch` is
//!   the `else` body, and the walk visits it before the `then` body.
//! * `send`: a `CallNode` without a literal block (`raise(&b)` still is
//!   one) and not `&.`; the receiver is absent or `Kernel`/`::Kernel`.
//! * `instance_eval` blocks: a `CallNode` named `instance_eval` with a
//!   `BlockNode` (block, numblock or itblock); the count covers the whole
//!   call, receiver and arguments included, as Parser's `block` node does.
//!   Upstream only defines `after_block`, not `after_numblock`/
//!   `after_itblock`, so a `numblock` (Ruby >= 2.7) or `itblock`
//!   (Ruby >= 3.4) `instance_eval` raises the count for the rest of the
//!   file; that bug is reproduced.

use super::util::{BlockKind, block_kind, is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BeginNode, CallNode, EmbeddedStatementsNode, Node, ParenthesesNode, StatementsNode, UnlessNode,
    Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/UnreachableCode";

const MSG: &str = "Unreachable code detected.";

const REDEFINABLE: &[&[u8]] = &[b"raise", b"fail", b"throw", b"exit", b"exit!", b"abort"];

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnreachableCode),
    notes: "0 diffs: spec corpus, corpus (own/default config), edge cases \
            (redefined flow methods, instance_eval incl. the numblock/itblock \
            count leak at Ruby 2.6/2.7/3.3/3.4, if/unless/case/case-in branches); \
            no config options, no autocorrect",
};

pub struct UnreachableCode;

pub struct Cfg {
    /// Parser builds `numblock` for `_1` blocks (Ruby >= 2.7).
    numblock: bool,
    /// Parser builds `itblock` for `it` blocks (Ruby >= 3.4).
    itblock: bool,
}

impl super::NativeCop for UnreachableCode {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            redefined: HashSet::new(),
            instance_eval_count: 0,
            offenses: vec![],
            seen: HashSet::new(),
            numblock: self.numblock,
            itblock: self.itblock,
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    /// `@redefined`.
    redefined: HashSet<Vec<u8>>,
    /// `@instance_eval_count`.
    instance_eval_count: usize,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
    numblock: bool,
    itblock: bool,
}

/// The children of a Parser `begin`/`kwbegin` built from Prism statements.
fn stmts<'pr>(s: Option<StatementsNode<'pr>>) -> Vec<Node<'pr>> {
    s.map(|s| s.body().iter().collect()).unwrap_or_default()
}

fn paren_children<'pr>(node: &ParenthesesNode<'pr>) -> Vec<Node<'pr>> {
    match node.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    }
}

/// A keyword `BeginNode` whose Parser `kwbegin` holds the statements
/// directly (no `rescue`/`ensure` child).
fn plain_kwbegin(node: &BeginNode<'_>) -> bool {
    node.begin_keyword_loc().is_some()
        && node.rescue_clause().is_none()
        && node.ensure_clause().is_none()
}

/// A Parser branch (`if_branch`, `else_branch`, `when` body): `None` for nil.
fn branch<'pr>(s: Option<StatementsNode<'pr>>) -> Option<Vec<Node<'pr>>> {
    let v = stmts(s);
    (!v.is_empty()).then_some(v)
}

fn is_instance_eval_block(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"instance_eval"
        && call.block().is_some_and(|b| b.as_block_node().is_some())
}

impl Walker {
    fn on_begin(&mut self, exprs: &[Node<'_>]) {
        let mut flow_reached = false;
        for (index, expr) in exprs.iter().enumerate() {
            if flow_reached {
                let loc = expr.location();
                let range = (loc.start() as usize, loc.end() as usize);
                if self.seen.insert(range) {
                    self.offenses.push(offense(
                        COP_NAME,
                        Severity::Warning,
                        MSG.to_string(),
                        range.0,
                        range.1,
                        None,
                    ));
                }
            } else if index < exprs.len() - 1 && self.flow_expression(expr) {
                flow_reached = true;
            }
        }
    }

    /// `expressions.any? { flow_expression? }`, short-circuiting.
    fn any_flow(&mut self, exprs: &[Node<'_>]) -> bool {
        for e in exprs {
            if self.flow_expression(e) {
                return true;
            }
        }
        false
    }

    /// `flow_expression?` of a Parser branch (a single node or a `begin`).
    fn branch_flow(&mut self, b: &[Node<'_>]) -> bool {
        self.any_flow(b)
    }

    fn flow_expression(&mut self, node: &Node<'_>) -> bool {
        if node.as_return_node().is_some()
            || node.as_next_node().is_some()
            || node.as_break_node().is_some()
            || node.as_retry_node().is_some()
            || node.as_redo_node().is_some()
        {
            return true;
        }
        if let Some(call) = node.as_call_node() {
            return self.flow_command_call(&call);
        }
        if let Some(p) = node.as_parentheses_node() {
            return self.any_flow(&paren_children(&p));
        }
        if let Some(b) = node.as_begin_node() {
            // An implicit `BeginNode` is never a statement.
            return plain_kwbegin(&b) && self.any_flow(&stmts(b.statements()));
        }
        if let Some(n) = node.as_if_node() {
            let if_branch = branch(n.statements());
            let else_branch: Option<Vec<Node<'_>>> = match n.subsequent() {
                None => None,
                Some(s) => match s.as_else_node() {
                    Some(e) => branch(e.statements()),
                    None => Some(vec![s]),
                },
            };
            return self.check_if(if_branch, else_branch);
        }
        if let Some(n) = node.as_unless_node() {
            let if_branch = n.else_clause().and_then(|e| branch(e.statements()));
            return self.check_if(if_branch, branch(n.statements()));
        }
        if let Some(n) = node.as_case_node() {
            let else_branch = n.else_clause().and_then(|e| branch(e.statements()));
            let bodies = n
                .conditions()
                .iter()
                .map(|c| branch(c.as_when_node().and_then(|w| w.statements())))
                .collect();
            return self.check_case(else_branch, bodies);
        }
        if let Some(n) = node.as_case_match_node() {
            let else_branch = n.else_clause().and_then(|e| branch(e.statements()));
            let bodies = n
                .conditions()
                .iter()
                .map(|c| branch(c.as_in_node().and_then(|i| i.statements())))
                .collect();
            return self.check_case(else_branch, bodies);
        }
        if let Some(d) = node.as_def_node() {
            let name = d.name();
            if REDEFINABLE.contains(&name.as_slice()) {
                self.redefined.insert(name.as_slice().to_vec());
            }
        }
        false
    }

    fn check_if(
        &mut self,
        if_branch: Option<Vec<Node<'_>>>,
        else_branch: Option<Vec<Node<'_>>>,
    ) -> bool {
        match (if_branch, else_branch) {
            (Some(i), Some(e)) => self.branch_flow(&i) && self.branch_flow(&e),
            _ => false,
        }
    }

    fn check_case(
        &mut self,
        else_branch: Option<Vec<Node<'_>>>,
        bodies: Vec<Option<Vec<Node<'_>>>>,
    ) -> bool {
        let Some(e) = else_branch else { return false };
        if !self.branch_flow(&e) {
            return false;
        }
        for b in bodies {
            match b {
                Some(b) if self.branch_flow(&b) => {}
                _ => return false,
            }
        }
        true
    }

    /// `flow_command?` on a call, then `report_on_flow_command?`.
    fn flow_command_call(&mut self, call: &CallNode<'_>) -> bool {
        let name = call.name();
        if call.is_safe_navigation()
            || call.block().is_some_and(|b| b.as_block_node().is_some())
            || !REDEFINABLE.contains(&name.as_slice())
        {
            return false;
        }
        match call.receiver() {
            Some(r) => is_global_const(&r, &[b"Kernel"]),
            None => self.instance_eval_count == 0 && !self.redefined.contains(name.as_slice()),
        }
    }
}

impl Walker {
    /// No `after_numblock`/`after_itblock` upstream: such a block is never
    /// counted back down.
    fn leaks_count(&self, call: &CallNode<'_>) -> bool {
        match call
            .block()
            .and_then(|b| b.as_block_node())
            .map(|b| block_kind(&b))
        {
            Some(BlockKind::Numblock) => self.numblock,
            Some(BlockKind::Itblock) => self.itblock,
            _ => false,
        }
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let body: Vec<Node<'pr>> = node.body().iter().collect();
        if body.len() >= 2 {
            self.on_begin(&body);
        }
        ruby_prism::visit_statements_node(self, node);
    }

    fn visit_parentheses_node(&mut self, node: &ParenthesesNode<'pr>) {
        let children = paren_children(node);
        self.on_begin(&children);
        for c in &children {
            self.visit(c);
        }
    }

    fn visit_embedded_statements_node(&mut self, node: &EmbeddedStatementsNode<'pr>) {
        let children = stmts(node.statements());
        self.on_begin(&children);
        for c in &children {
            self.visit(c);
        }
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if plain_kwbegin(node) {
            let children = stmts(node.statements());
            self.on_begin(&children);
            for c in &children {
                self.visit(c);
            }
            if let Some(e) = node.else_clause() {
                self.visit_else_node(&e);
            }
        } else {
            ruby_prism::visit_begin_node(self, node);
        }
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        // Parser: `(if cond else_body then_body)`.
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let ie = is_instance_eval_block(node);
        if ie {
            self.instance_eval_count += 1;
        }
        ruby_prism::visit_call_node(self, node);
        if ie && !self.leaks_count(node) {
            self.instance_eval_count -= 1;
        }
    }
}
