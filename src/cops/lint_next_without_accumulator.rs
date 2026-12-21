//! `Lint/NextWithoutAccumulator`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), on every `block`/`numblock`/`itblock`, matches
//! `(call _recv {:reduce :inject} !sym)` as the block's call and a `begin`
//! as its body, then flags the first `next` without children found by
//! `body.each_node(:next)` (pre-order) whose nearest `any_block` ancestor is
//! that block. No corrector. Parser-vs-Prism mapping:
//!
//! * `block`/`numblock`/`itblock` on a `call` = a Prism CallNode whose
//!   `block` is a BlockNode; the parameters (none, numbered, `it`) do not
//!   matter, since all three flavours are accepted.
//! * `{:reduce :inject} !sym`: the method is `reduce`/`inject` with exactly
//!   one argument (a literal block rules out a block-pass) that is not a
//!   SymbolNode (`:a`, `:"a"`, `%s(a)`; an interpolated symbol is `dsym`).
//! * A `begin` body = a StatementsNode with two or more statements, or with
//!   a single ParenthesesNode (`(a)` is a `begin` in Parser). A one-statement
//!   body, a `kwbegin`, and a `rescue`/`ensure` body (Prism BeginNode) are
//!   not, so `reduce(0) { |a| next }` is not flagged.
//! * `(next)` without children = a NextNode without `arguments` (`next()` is
//!   `(next (begin))`).
//! * `any_block` ancestors = a CallNode, SuperNode or ForwardingSuperNode
//!   holding a literal BlockNode, and a LambdaNode. A `next` inside
//!   a `while`, a `def` or a `class` within the body still has the reduce
//!   block as its nearest block, as upstream counts it. Parser's `block`
//!   wraps the whole call (`(block (send recv :m args) params body)`), so a
//!   `next` in the receiver, the arguments or the parameters of a call (or
//!   `super`) with a literal block has that block as its nearest one, and it
//!   is not in the body.
//! * Pre-order: Prism's visitor visits children in Parser's order except for
//!   `unless ... else`, which Parser stores as `(if cond else_body body)`;
//!   `visit_unless_node` visits the else branch first.

use super::nodes::Kind;
use super::util::{literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockNode, CallNode, ForwardingSuperNode, LambdaNode, NextNode, SuperNode, UnlessNode, Visit,
};

pub const COP_NAME: &str = "Lint/NextWithoutAccumulator";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NextWithoutAccumulator),
    notes: "Spec corpus and 5 real repos (own and default config): 0 diffs. No options, no autocorrect.",
};

const MSG: &str = "Use `next` with an accumulator argument in a `reduce`.";

pub struct NextWithoutAccumulator;

pub struct Cfg;

impl super::NativeCop for NextWithoutAccumulator {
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
        // The walk's frames and the `unless` order are kept as they are; it
        // only runs when the file has both a bare `next` and a matched
        // reduce block, without which nothing can be flagged.
        let nodes = file.nodes();
        let bare_next = nodes
            .of(Kind::NextNode)
            .any(|(_, n)| n.as_next_node().is_some_and(|n| n.arguments().is_none()));
        if !bare_next || !nodes.calls().any(|(_, c)| reduce_block(&c).is_some()) {
            return vec![];
        }
        let mut w = Walker {
            frames: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// The nearest enclosing block: `Some(first bare next)` for the body of a
/// matched reduce block, `None` for any other block (or parameters).
type Frame = Option<Option<(usize, usize)>>;

struct Walker {
    frames: Vec<Frame>,
    offenses: Vec<Offense>,
}

/// `(call _recv {:reduce :inject} !sym)` with a `begin` body.
fn reduce_block<'pr>(call: &CallNode<'pr>) -> Option<BlockNode<'pr>> {
    let block = literal_block(call)?;
    let name = call.name();
    if !matches!(name.as_slice(), b"reduce" | b"inject") {
        return None;
    }
    let args = call.arguments()?.arguments();
    if args.len() != 1 || args.iter().next()?.as_symbol_node().is_some() {
        return None;
    }
    let body = block.body()?.as_statements_node()?;
    let stmts = body.body();
    let begin = match stmts.len() {
        0 => false,
        1 => stmts
            .iter()
            .next()
            .is_some_and(|s| s.as_parentheses_node().is_some()),
        _ => true,
    };
    begin.then_some(block)
}

impl Walker {
    /// The body of a matched reduce block, its own frame. The call's
    /// receiver, arguments and the block's parameters are visited under the
    /// caller's `None` frame.
    fn visit_reduce_body(&mut self, block: &BlockNode<'_>) {
        if let Some(params) = block.parameters() {
            self.visit(&params);
        }
        self.frames.push(Some(None));
        if let Some(body) = block.body() {
            self.visit(&body);
        }
        if let Some(Some(Some((begin, end)))) = self.frames.pop() {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    /// A node that Parser wraps in a `block` (its whole call is inside it).
    fn in_block(&mut self, f: impl FnOnce(&mut Self)) {
        self.frames.push(None);
        f(self);
        self.frames.pop();
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if literal_block(node).is_none() {
            ruby_prism::visit_call_node(self, node);
            return;
        }
        self.in_block(|w| match reduce_block(node) {
            Some(block) => {
                if let Some(recv) = node.receiver() {
                    w.visit(&recv);
                }
                if let Some(args) = node.arguments() {
                    w.visit_arguments_node(&args);
                }
                w.visit_reduce_body(&block);
            }
            None => ruby_prism::visit_call_node(w, node),
        });
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            self.in_block(|w| ruby_prism::visit_super_node(w, node));
        } else {
            ruby_prism::visit_super_node(self, node);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        // Only a literal block can follow a bare `super`.
        if node.block().is_some() {
            self.in_block(|w| ruby_prism::visit_forwarding_super_node(w, node));
        } else {
            ruby_prism::visit_forwarding_super_node(self, node);
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.frames.push(None);
        ruby_prism::visit_lambda_node(self, node);
        self.frames.pop();
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.visit(&node.predicate());
        if let Some(else_clause) = node.else_clause() {
            self.visit_else_node(&else_clause);
        }
        if let Some(stmts) = node.statements() {
            self.visit_statements_node(&stmts);
        }
    }

    fn visit_next_node(&mut self, node: &NextNode<'pr>) {
        if let (None, Some(Some(found @ None))) = (node.arguments(), self.frames.last_mut()) {
            let loc = node.location();
            *found = Some((loc.start() as usize, loc.end() as usize));
        }
        ruby_prism::visit_next_node(self, node);
    }
}
