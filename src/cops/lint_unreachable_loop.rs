//! `Lint/UnreachableLoop`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `while`/`until` (and their
//! `begin ... end while` post forms), `for`, and every block (`block`,
//! `numblock`, `itblock`) whose method is an Enumerable/enumerator method
//! or `loop` and whose `send` source matches no `AllowedPatterns`. The
//! first body statement that always breaks (`break_statement?`) makes the
//! loop an offense unless a left sibling holds a `next`/`redo` descendant
//! or the statement's last `or` descendant has a `next`/`redo` right side.
//!
//! Parser-vs-Prism mapping:
//!
//! * The loop body: no statements is `nil`; two or more statements are a
//!   `begin`; one statement is itself, unless it is a `ParenthesesNode`,
//!   which is a `begin` holding its own children. A block body that is an
//!   implicit `BeginNode` (`rescue`/`ensure`) is a `rescue`/`ensure` node,
//!   never a break statement.
//! * `left_siblings` of a lone body statement are the loop node's other
//!   children: the condition (`while`/`until`), the variable and the
//!   collection (`for`), or the `send` part (receiver and arguments, not
//!   the block) and the `args` node of a block (a numblock's `Integer` and
//!   an itblock's `:it` are skipped).
//! * `each_descendant` excludes the node itself, so a bare `next` sibling
//!   does not count; `loop_keyword?` siblings are `WhileNode`, `UntilNode`
//!   and `ForNode`, and `loop_method?` siblings are loop blocks as above.
//! * `kwbegin`: a keyword `BeginNode`; with `rescue`/`ensure` its only
//!   child is that node (never a break statement).
//! * `unless` is Parser's `if` with the branches swapped, and an `in`
//!   guard follows the pattern: the `or` search visits them in Parser's
//!   child order, since it takes the last `or` in pre-order.
//! * `break_command?` sends: `CallNode`s without a literal block (a `&blk`
//!   argument is still a `send`), not `&.`, on no receiver or
//!   `Kernel`/`::Kernel`.
//! * The loop methods: Enumerable's instance methods plus `each` (as on
//!   Ruby 3.3 with `set` loaded), the enumerator methods, any `each_*`
//!   name, and `loop`; the call may use `&.` (Parser's `csend`).
//! * The offense covers the whole loop: a `CallNode`'s location spans its
//!   block, as Parser's `block` node does.

use super::util::{allowed_patterns, is_global_const, literal_block, offense, send_range};
use crate::config::value::Regexp;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockNode, CallNode, InNode, NextNode, Node, OrNode, RedoNode, StatementsNode, UnlessNode,
    Visit,
};
use std::sync::Arc;

pub const COP_NAME: &str = "Lint/UnreachableLoop";

const MSG: &str = "This loop will have at most one iteration.";

/// `enumerable_method?` (`Enumerable.instance_methods + [:each]` on Ruby
/// 3.3), `enumerator_method?` (plus any `each_` prefix) and `:loop`.
const LOOP_METHODS: &[&[u8]] = &[
    b"all?",
    b"any?",
    b"chain",
    b"chunk",
    b"chunk_while",
    b"collect",
    b"collect_concat",
    b"compact",
    b"count",
    b"cycle",
    b"detect",
    b"downto",
    b"drop",
    b"drop_while",
    b"each",
    b"each_cons",
    b"each_entry",
    b"each_slice",
    b"each_with_index",
    b"each_with_object",
    b"entries",
    b"filter",
    b"filter_map",
    b"find",
    b"find_all",
    b"find_index",
    b"first",
    b"flat_map",
    b"grep",
    b"grep_v",
    b"group_by",
    b"include?",
    b"inject",
    b"lazy",
    b"loop",
    b"map",
    b"map!",
    b"max",
    b"max_by",
    b"member?",
    b"min",
    b"min_by",
    b"minmax",
    b"minmax_by",
    b"none?",
    b"one?",
    b"partition",
    b"reduce",
    b"reject",
    b"reject!",
    b"reverse_each",
    b"select",
    b"select!",
    b"slice_after",
    b"slice_before",
    b"slice_when",
    b"sort",
    b"sort_by",
    b"sum",
    b"take",
    b"take_while",
    b"tally",
    b"times",
    b"to_a",
    b"to_h",
    b"to_set",
    b"uniq",
    b"upto",
    b"zip",
];

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnreachableLoop),
    notes: "0 diffs: spec corpus, 5 repos (own/default config), AllowedPatterns [] / string patterns / IgnoredPatterns on default repos, 66-offense edge corpus (siblings, or/next, unless, in guards, kwbegin, parens, each_*, &., Kernel)",
};

pub struct UnreachableLoop;

pub struct Cfg {
    patterns: Vec<Arc<Regexp>>,
}

impl super::NativeCop for UnreachableLoop {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            patterns: allowed_patterns(cop_config)?,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::WhileNode,
            super::nodes::Kind::UntilNode,
            super::nodes::Kind::ForNode,
            super::nodes::Kind::CallNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

/// A left sibling of a lone loop-body statement (a child of the loop node).
enum Sibling<'pr> {
    Node(Node<'pr>),
    /// The `send` part of a block's call, given as its receiver and
    /// arguments (its descendants).
    Send(Vec<Node<'pr>>),
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

const FLOW_COMMANDS: &[&[u8]] = &[b"raise", b"fail", b"throw", b"exit", b"exit!", b"abort"];

/// The `send` branch of `break_command?`.
fn flow_command(call: &CallNode<'_>) -> bool {
    !call.is_safe_navigation()
        && literal_block(call).is_none()
        && FLOW_COMMANDS.contains(&call.name().as_slice())
        && call
            .receiver()
            .is_none_or(|r| is_global_const(&r, &[b"Kernel"]))
}

fn stmts<'pr>(s: Option<StatementsNode<'pr>>) -> Vec<Node<'pr>> {
    s.map(|s| s.body().iter().collect()).unwrap_or_default()
}

/// The children of a Parser `begin`/`kwbegin` node, or `None` when `node`
/// is neither. A `kwbegin` with `rescue`/`ensure` holds that one node.
fn begin_children<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    if let Some(p) = node.as_parentheses_node() {
        return Some(match p.body() {
            None => vec![],
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![b],
            },
        });
    }
    let b = node.as_begin_node()?;
    b.begin_keyword_loc()?;
    if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
        return Some(vec![]);
    }
    Some(stmts(b.statements()))
}

impl Walker<'_, '_> {
    /// `loop_method?` on a call carrying a literal block.
    fn loop_method(&self, call: &CallNode<'_>) -> bool {
        let name = call.name();
        let name = name.as_slice();
        if literal_block(call).is_none()
            || !(LOOP_METHODS.contains(&name) || name.starts_with(b"each_"))
        {
            return false;
        }
        let (b, e) = send_range(call);
        let src = self.file.source.text(b, e);
        !self.cfg.patterns.iter().any(|p| p.is_match(&src))
    }

    fn check(&mut self, node: &Node<'_>, body: Option<Node<'_>>, loop_siblings: Vec<Sibling<'_>>) {
        let list: Vec<Node<'_>> = match body {
            None => return,
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                // An implicit `BeginNode`: Parser's `rescue`/`ensure` body.
                None => return,
            },
        };
        let (statements, lone) = match list.as_slice() {
            [one] => match one.as_parentheses_node() {
                Some(_) => (begin_children(one).unwrap_or_default(), false),
                None => (list, true),
            },
            _ => (list, false),
        };
        let Some(i) = statements.iter().position(|s| self.break_statement(s)) else {
            return;
        };
        let preceded = if lone {
            loop_siblings.iter().any(|s| match s {
                Sibling::Node(n) => self.continue_sibling(n),
                Sibling::Send(parts) => {
                    let mut v = ContinueSearch::default();
                    for p in parts {
                        v.visit(p);
                    }
                    v.found
                }
            })
        } else {
            self.preceded(&statements[..i])
        };
        if preceded || conditional_continue_keyword(&statements[i]) {
            return;
        }
        let loc = node.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }

    /// `break_statement?`.
    fn break_statement(&self, node: &Node<'_>) -> bool {
        if node.as_return_node().is_some() || node.as_break_node().is_some() {
            return true;
        }
        if let Some(call) = node.as_call_node() {
            return flow_command(&call);
        }
        if let Some(children) = begin_children(node) {
            return self.begin_breaks(&children);
        }
        if let Some(n) = node.as_if_node() {
            let else_branch: Option<Vec<Node<'_>>> = match n.subsequent() {
                None => None,
                Some(s) => match s.as_else_node() {
                    Some(e) => Some(stmts(e.statements())),
                    None => Some(vec![s]),
                },
            };
            return self.check_if(Some(stmts(n.statements())), else_branch);
        }
        if let Some(n) = node.as_unless_node() {
            let else_branch = n.else_clause().map(|e| stmts(e.statements()));
            return self.check_if(else_branch, Some(stmts(n.statements())));
        }
        if let Some(n) = node.as_case_node() {
            let bodies = n
                .conditions()
                .iter()
                .map(|c| stmts(c.as_when_node().and_then(|w| w.statements())))
                .collect();
            return self.check_case(n.else_clause().map(|e| stmts(e.statements())), bodies);
        }
        if let Some(n) = node.as_case_match_node() {
            let bodies = n
                .conditions()
                .iter()
                .map(|c| stmts(c.as_in_node().and_then(|i| i.statements())))
                .collect();
            return self.check_case(n.else_clause().map(|e| stmts(e.statements())), bodies);
        }
        false
    }

    /// `break_statement?` of a `begin`/`kwbegin`'s children.
    fn begin_breaks(&self, children: &[Node<'_>]) -> bool {
        match children.iter().position(|s| self.break_statement(s)) {
            Some(i) => !self.preceded(&children[..i]),
            None => false,
        }
    }

    /// `break_statement?` of a Parser branch: `nil` (empty), the lone
    /// statement, or a `begin`.
    fn branch_breaks(&self, b: &[Node<'_>]) -> bool {
        match b {
            [] => false,
            [one] => self.break_statement(one),
            _ => self.begin_breaks(b),
        }
    }

    fn check_if(
        &self,
        if_branch: Option<Vec<Node<'_>>>,
        else_branch: Option<Vec<Node<'_>>>,
    ) -> bool {
        match (if_branch, else_branch) {
            (Some(i), Some(e)) => self.branch_breaks(&i) && self.branch_breaks(&e),
            _ => false,
        }
    }

    fn check_case(&self, else_branch: Option<Vec<Node<'_>>>, bodies: Vec<Vec<Node<'_>>>) -> bool {
        match else_branch {
            Some(e) if self.branch_breaks(&e) => bodies.iter().all(|b| self.branch_breaks(b)),
            _ => false,
        }
    }

    /// `preceded_by_continue_statement?` over the given left siblings.
    fn preceded(&self, left: &[Node<'_>]) -> bool {
        left.iter().any(|s| self.continue_sibling(s))
    }

    /// One left sibling: not a loop keyword or loop method, with a
    /// `next`/`redo` descendant.
    fn continue_sibling(&self, node: &Node<'_>) -> bool {
        if node.as_while_node().is_some()
            || node.as_until_node().is_some()
            || node.as_for_node().is_some()
            || node.as_call_node().is_some_and(|c| self.loop_method(&c))
        {
            return false;
        }
        let mut v = ContinueSearch::default();
        if let Some(n) = node.as_next_node() {
            ruby_prism::visit_next_node(&mut v, &n);
        } else if node.as_redo_node().is_none() {
            v.visit(node);
        }
        v.found
    }
}

/// `conditional_continue_keyword?`: the last `or` descendant in Parser's
/// pre-order has a `next`/`redo` right-hand side.
fn conditional_continue_keyword(node: &Node<'_>) -> bool {
    let mut v = LastOr::default();
    v.visit(node);
    v.last_rhs_continue.unwrap_or(false)
}

#[derive(Default)]
struct ContinueSearch {
    found: bool,
}

impl<'pr> Visit<'pr> for ContinueSearch {
    fn visit_next_node(&mut self, _node: &NextNode<'pr>) {
        self.found = true;
    }

    fn visit_redo_node(&mut self, _node: &RedoNode<'pr>) {
        self.found = true;
    }
}

#[derive(Default)]
struct LastOr {
    last_rhs_continue: Option<bool>,
}

impl<'pr> Visit<'pr> for LastOr {
    fn visit_or_node(&mut self, node: &OrNode<'pr>) {
        let rhs = node.right();
        self.last_rhs_continue = Some(rhs.as_next_node().is_some() || rhs.as_redo_node().is_some());
        ruby_prism::visit_or_node(self, node);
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

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        // Parser: `(in_pattern pattern guard body)`; Prism wraps the
        // pattern in an `if`/`unless` holding the guard.
        let pattern = node.pattern();
        let guard = if let Some(i) = pattern.as_if_node() {
            Some((i.predicate(), i.statements()))
        } else {
            pattern
                .as_unless_node()
                .map(|u| (u.predicate(), u.statements()))
        };
        match guard {
            Some((pred, pat)) => {
                if let Some(p) = pat {
                    self.visit_statements_node(&p);
                }
                self.visit(&pred);
            }
            None => self.visit(&pattern),
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

fn block_siblings<'pr>(call: &CallNode<'pr>, block: &BlockNode<'pr>) -> Vec<Sibling<'pr>> {
    let parts = call
        .receiver()
        .into_iter()
        .chain(call.arguments().map(|a| a.as_node()))
        .collect();
    let mut v = vec![Sibling::Send(parts)];
    if let Some(p) = block.parameters()
        && p.as_block_parameters_node().is_some()
    {
        v.push(Sibling::Node(p));
    }
    v
}

impl Walker<'_, '_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_while_node() {
            let node = &node;
            let body = node.statements().map(|s| s.as_node());
            self.check(&node.as_node(), body, vec![Sibling::Node(node.predicate())]);
        } else if let Some(node) = node.as_until_node() {
            let node = &node;
            let body = node.statements().map(|s| s.as_node());
            self.check(&node.as_node(), body, vec![Sibling::Node(node.predicate())]);
        } else if let Some(node) = node.as_for_node() {
            let node = &node;
            let body = node.statements().map(|s| s.as_node());
            let siblings = vec![
                Sibling::Node(node.index()),
                Sibling::Node(node.collection()),
            ];
            self.check(&node.as_node(), body, siblings);
        } else if let Some(node) = node.as_call_node() {
            let node = &node;
            if let Some(block) = literal_block(node)
                && self.loop_method(node)
            {
                self.check(&node.as_node(), block.body(), block_siblings(node, &block));
            }
        }
    }
}
