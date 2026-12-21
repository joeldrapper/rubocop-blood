//! `Lint/RequireRangeParentheses`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) handles every Parser `irange`/`erange`: it skips
//! one whose parent is a `begin`, one without both ends, and one whose
//! operator is on the line the end starts on; otherwise it flags the whole
//! range with the source of its begin and operator in the message. No
//! configuration, no autocorrection.
//!
//! Parser-vs-Prism mapping:
//!
//! * `irange`/`erange` are Prism's RangeNode and also its FlipFlopNode,
//!   which the Prism translation turns into a range too; whether Parser
//!   then sees a flip-flop is decided by the builder's `check_condition`
//!   (the predicates of `if`/`unless`/ternary/`while`/`until` and their
//!   modifier forms, the receiver of a `!`/`not` call without a dot, and
//!   recursively the operands of `&&`/`||`/`and`/`or`, a parenthesized
//!   single statement and a range's own ends). Those ranges are not
//!   `irange`s for upstream, whatever Prism called them.
//! * The parent is a Parser `begin` when the range is a statement of a
//!   StatementsNode with two or more statements (except the statements of an
//!   explicit `begin ... end` without `rescue`/`ensure`/`else`, which `kwbegin`
//!   holds directly), or the content of parentheses (ParenthesesNode, also
//!   in patterns), of an interpolation (`#{}`), of a pinned expression
//!   (`^(...)`), or of `defined?` whose `(` starts on a later line than the
//!   keyword (the translation synthesizes a `begin` there).
//! * `same_line?` compares the operator's line with the end's first line.

use super::util::{line0, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/RequireRangeParentheses";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RequireRangeParentheses),
    notes: "0 diffs: spec corpus, 10 repo dirs, TargetRubyVersion 3.2/3.4 and \
            disabled variants, edge files (CRLF, BOM, tabs, heredoc, multibyte, \
            __END__, flip-flop conditions, begin/kwbegin parents, defined?, pins); \
            no upstream autocorrect (difftest a/A 0 diffs)",
};

pub struct RequireRangeParentheses;

pub struct Cfg;

impl super::NativeCop for RequireRangeParentheses {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            skip: HashSet::new(),
            flattened: HashSet::new(),
            always_begin: HashSet::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::StatementsNode,
            super::nodes::Kind::BeginNode,
            super::nodes::Kind::ParenthesesNode,
            super::nodes::Kind::EmbeddedStatementsNode,
            super::nodes::Kind::PinnedExpressionNode,
            super::nodes::Kind::DefinedNode,
            super::nodes::Kind::IfNode,
            super::nodes::Kind::UnlessNode,
            super::nodes::Kind::WhileNode,
            super::nodes::Kind::UntilNode,
            super::nodes::Kind::CallNode,
            super::nodes::Kind::RangeNode,
            super::nodes::Kind::FlipFlopNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

type Span = (usize, usize);

fn span(loc: &Location<'_>) -> Span {
    (loc.start() as usize, loc.end() as usize)
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// Ranges upstream never sees as `irange`s with a non-`begin` parent:
    /// flip-flops after `check_condition`, and ranges whose parent is a
    /// `begin`.
    skip: HashSet<Span>,
    /// StatementsNodes held directly by a `kwbegin`.
    flattened: HashSet<Span>,
    /// StatementsNodes that are the content of a `begin` whatever their size.
    always_begin: HashSet<Span>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    /// The builder's `check_condition`: the ranges it turns into flip-flops.
    fn condition(&mut self, node: &Node<'_>) {
        if let Some(n) = node.as_parentheses_node() {
            let body = n.body();
            let single = match body.as_ref().map(|b| b.as_statements_node()) {
                Some(Some(s)) => {
                    let b = s.body();
                    if b.len() == 1 { b.iter().next() } else { None }
                }
                Some(None) => body,
                None => None,
            };
            if let Some(child) = single {
                self.condition(&child);
            }
        } else if let Some(n) = node.as_and_node() {
            self.condition(&n.left());
            self.condition(&n.right());
        } else if let Some(n) = node.as_or_node() {
            self.condition(&n.left());
            self.condition(&n.right());
        } else if let Some(n) = node.as_range_node() {
            self.skip.insert(span(&n.location()));
            if let Some(l) = n.left() {
                self.condition(&l);
            }
            if let Some(r) = n.right() {
                self.condition(&r);
            }
        } else if let Some(n) = node.as_flip_flop_node() {
            self.skip.insert(span(&n.location()));
            if let Some(l) = n.left() {
                self.condition(&l);
            }
            if let Some(r) = n.right() {
                self.condition(&r);
            }
        }
    }

    fn begin_child(&mut self, node: &Node<'_>) {
        if node.as_range_node().is_some() || node.as_flip_flop_node().is_some() {
            self.skip.insert(span(&node.location()));
        }
    }

    fn check(
        &mut self,
        loc: Location<'_>,
        left: Option<Node<'_>>,
        right: Option<Node<'_>>,
        op: Location<'_>,
    ) {
        let whole = span(&loc);
        if self.skip.contains(&whole) {
            return;
        }
        let (Some(left), Some(right)) = (left, right) else {
            return;
        };
        let src = self.file.source;
        if line0(src, op.start() as usize) == line0(src, right.location().start() as usize) {
            return;
        }
        if self
            .offenses
            .iter()
            .any(|o| o.begin == whole.0 && o.end == whole.1)
        {
            return;
        }
        let ll = left.location();
        let message = format!(
            "Wrap the range literal `{}{}` in parentheses to avoid confusion with an endless range.",
            src.text(ll.start() as usize, ll.end() as usize),
            src.text(op.start() as usize, op.end() as usize),
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            whole.0,
            whole.1,
            None,
        ));
    }
}

impl Walker<'_, '_> {
    /// The old walk's callbacks, each at its node in walk order.
    fn on_node(&mut self, node: &Node<'_>) {
        match node {
            Node::StatementsNode { .. } => {
                let node = &node.as_statements_node().unwrap();
                let key = span(&node.location());
                let body = node.body();
                let is_begin = if self.always_begin.contains(&key) {
                    true
                } else if self.flattened.contains(&key) {
                    false
                } else {
                    body.len() >= 2
                };
                if is_begin {
                    for child in body.iter() {
                        self.begin_child(&child);
                    }
                }
            }
            Node::BeginNode { .. } => {
                let node = &node.as_begin_node().unwrap();
                if node.begin_keyword_loc().is_some()
                    && node.rescue_clause().is_none()
                    && node.ensure_clause().is_none()
                    && node.else_clause().is_none()
                    && let Some(s) = node.statements()
                {
                    self.flattened.insert(span(&s.location()));
                }
            }
            Node::ParenthesesNode { .. } => {
                let node = &node.as_parentheses_node().unwrap();
                if let Some(body) = node.body() {
                    match body.as_statements_node() {
                        Some(s) => {
                            self.always_begin.insert(span(&s.location()));
                        }
                        None => self.begin_child(&body),
                    }
                }
            }
            Node::EmbeddedStatementsNode { .. } => {
                let node = &node.as_embedded_statements_node().unwrap();
                if let Some(s) = node.statements() {
                    self.always_begin.insert(span(&s.location()));
                }
            }
            Node::PinnedExpressionNode { .. } => {
                let node = &node.as_pinned_expression_node().unwrap();
                self.begin_child(&node.expression());
            }
            Node::DefinedNode { .. } => {
                let node = &node.as_defined_node().unwrap();
                if let Some(lp) = node.lparen_loc() {
                    let src = self.file.source;
                    let kw = node.keyword_loc();
                    if src.raw[kw.start() as usize..lp.end() as usize].contains(&b'\n') {
                        self.begin_child(&node.value());
                    }
                }
            }
            Node::IfNode { .. } => {
                let node = &node.as_if_node().unwrap();
                self.condition(&node.predicate());
            }
            Node::UnlessNode { .. } => {
                let node = &node.as_unless_node().unwrap();
                self.condition(&node.predicate());
            }
            Node::WhileNode { .. } => {
                let node = &node.as_while_node().unwrap();
                self.condition(&node.predicate());
            }
            Node::UntilNode { .. } => {
                let node = &node.as_until_node().unwrap();
                self.condition(&node.predicate());
            }
            Node::CallNode { .. } => {
                let node = &node.as_call_node().unwrap();
                if node.name().as_slice() == b"!"
                    && node.call_operator_loc().is_none()
                    && let Some(recv) = node.receiver()
                {
                    self.condition(&recv);
                }
            }
            Node::RangeNode { .. } => {
                let node = &node.as_range_node().unwrap();
                self.check(
                    node.location(),
                    node.left(),
                    node.right(),
                    node.operator_loc(),
                );
            }
            Node::FlipFlopNode { .. } => {
                let node = &node.as_flip_flop_node().unwrap();
                self.check(
                    node.location(),
                    node.left(),
                    node.right(),
                    node.operator_loc(),
                );
            }
            _ => {}
        }
    }
}
