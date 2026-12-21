//! `Style/ReturnNil`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `return`. It first walks the
//! return's `block`/`any_def` ancestors (plain `block` only: a `numblock` or
//! `itblock` is not visited), innermost first: a `def`/`defs` or a lambda
//! block (`send_node.method?(:lambda)`) stops the walk; so does a block whose
//! send is `(send _ {:define_method :define_singleton_method} _)`; a block
//! without arguments is skipped; a block with arguments whose send is
//! `(send !nil? ...)` (a `send`, not `&.`) suppresses the offense altogether
//! (for both styles). Then, under `return`, `(return nil)` offends; under
//! `return_nil`, a child-less `(return)` offends unless it has no
//! `any_block`/`any_def` ancestor at all. The correction replaces the return
//! with `return`, or with `(return nil)` when its parent is `&&`/`||` or a
//! ternary, `return nil` otherwise. Parser-vs-Prism mapping:
//!
//! * `(return nil)` = a ReturnNode whose only argument is a NilNode
//!   (`return(nil)` and `return (nil)` have a `begin` child in Parser and a
//!   ParenthesesNode in Prism); `(return)` = a ReturnNode without
//!   `arguments` (`return()` has a `begin` child).
//! * A Parser `block`/`numblock`/`itblock` wraps its send: a Prism CallNode
//!   with a BlockNode is that ancestor for everything inside the call
//!   (receiver and arguments as well as the block), so the frame covers the
//!   whole CallNode. The same holds for `super`/`zsuper` with a block, which
//!   never stops nor suppresses (only counts as an ancestor).
//! * `-> {}` is `(block (lambda) ...)`: Prism's LambdaNode.
//! * A numblock (`_1`/`it` params with target Ruby >= 2.7) and an itblock
//!   (`it`, target >= 3.4 under `parser_prism` only: `parser_whitequark`
//!   reads `it` as a method call at any version) are transparent to the
//!   first walk (even a lambda or `define_method` one) but count as
//!   ancestors for the top-level check.
//!   Below those versions Parser reads `_1`/`it` as method calls, so the
//!   block is a plain `block` without arguments.
//! * `args_node.children.empty?`: shadow args (`|;x|`) and `**nil` count as
//!   children; `||` is empty.
//! * The parent: an AndNode/OrNode whose operator is `&&`/`||` (not
//!   `and`/`or`), or an IfNode without `if` keyword (a ternary), whose
//!   predicate, or single-statement branch, is the return.

use super::nodes::{Id, Kind, NodeIndex};
use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, ReturnNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/ReturnNil";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ReturnNil),
    notes: "0 diffs: copdiff/difftest repos+full rubocop spec suite, -a/-A on repos+minicorpus, EnforcedStyle return+return_nil on repos and an edge file (&., numblock/itblock, lambda/define_method, ternary/&&/or, heredoc, CRLF, multibyte) at Ruby 2.6/2.7/3.3/3.4 x parser_whitequark/parser_prism, enabled without --only; itblock only under parser_prism",
};

const RETURN_MSG: &str = "Use `return` instead of `return nil`.";
const RETURN_NIL_MSG: &str = "Use `return nil` instead of `return`.";

pub struct ReturnNil;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Return,
    ReturnNil,
}

pub struct Cfg {
    style: Style,
    ruby27: bool,
    ruby34: bool,
}

impl super::NativeCop for ReturnNil {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) => s.as_str(),
            v => return Err(format!("unsupported EnforcedStyle {v:?}")),
        };
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(items)) => items,
            v => return Err(format!("unsupported SupportedStyles {v:?}")),
        };
        if !supported.iter().all(|i| matches!(i, Value::Str(_)))
            || !supported.iter().any(|i| i.as_str() == Some(style))
        {
            return Err(format!("Unknown style {style} selected!"));
        }
        let style = match style {
            "return" => Style::Return,
            "return_nil" => Style::ReturnNil,
            _ => return Err(format!("unsupported EnforcedStyle {style}")),
        };
        let v = config.target_ruby_version();
        Ok(Box::new(Cfg {
            style,
            ruby27: v >= 2.7,
            ruby34: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            frames: vec![],
            parens: HashSet::new(),
            offenses: vec![],
        };
        w.run(file.nodes());
        w.offenses
    }
}

/// What a `block`/`any_def` ancestor does to the walk.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Frame {
    /// A `def`/`defs`, a lambda block, or a `define_method` block: stop.
    Stop,
    /// A block without arguments, a block whose send is not a receiver
    /// `send`, or a numblock/itblock (not visited by the walk): go on.
    Skip,
    /// A block with arguments on a `send` with a receiver: no offense.
    Suppress,
}

struct Walker<'c> {
    cfg: &'c Cfg,
    frames: Vec<Frame>,
    /// Start offsets of returns whose parent is `&&`/`||` or a ternary.
    parens: HashSet<usize>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// The old walk in preorder: `&&`/`||`/ternary parents mark their
    /// returns before the returns are checked.
    fn run(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[Kind::AndNode, Kind::OrNode, Kind::IfNode, Kind::ReturnNode]) {
            let n = nodes.node(id);
            if let Some(node) = n.as_and_node() {
                if node.operator_loc().as_slice() == b"&&" {
                    self.mark_paren(&node.left());
                    self.mark_paren(&node.right());
                }
            } else if let Some(node) = n.as_or_node() {
                if node.operator_loc().as_slice() == b"||" {
                    self.mark_paren(&node.left());
                    self.mark_paren(&node.right());
                }
            } else if let Some(node) = n.as_if_node() {
                if node.if_keyword_loc().is_none() {
                    self.mark_paren(&node.predicate());
                    self.mark_paren_stmts(node.statements());
                    if let Some(e) = node.subsequent().and_then(|s| s.as_else_node()) {
                        self.mark_paren_stmts(e.statements());
                    }
                }
            } else {
                self.frames = self.frames_of(nodes, id);
                self.check(&n.as_return_node().expect("a ReturnNode"));
            }
        }
    }

    /// The old walk's frame stack at `id`, outermost first: one per
    /// ancestor call or `super` with a literal block, lambda and def.
    fn frames_of(&self, nodes: &NodeIndex<'_>, id: Id) -> Vec<Frame> {
        let mut out: Vec<Frame> = nodes
            .ancestors(id)
            .filter_map(|a| {
                let n = nodes.node(a);
                if let Some(c) = n.as_call_node() {
                    let block = c.block().and_then(|b| b.as_block_node())?;
                    Some(self.block_frame(&c, &block))
                } else if let Some(s) = n.as_super_node() {
                    s.block()
                        .is_some_and(|b| b.as_block_node().is_some())
                        .then_some(Frame::Skip)
                } else if let Some(s) = n.as_forwarding_super_node() {
                    s.block().is_some().then_some(Frame::Skip)
                } else if let Some(l) = n.as_lambda_node() {
                    Some(if self.special_block(l.parameters()) {
                        Frame::Skip
                    } else {
                        Frame::Stop
                    })
                } else if n.as_def_node().is_some() {
                    Some(Frame::Stop)
                } else {
                    None
                }
            })
            .collect();
        out.reverse();
        out
    }

    /// Whether Parser makes this block a `numblock`/`itblock`.
    fn special_block(&self, params: Option<Node<'_>>) -> bool {
        match params {
            Some(Node::NumberedParametersNode { .. }) => self.cfg.ruby27,
            Some(Node::ItParametersNode { .. }) => self.cfg.ruby34,
            _ => false,
        }
    }

    fn block_frame(&self, call: &CallNode<'_>, block: &BlockNode<'_>) -> Frame {
        if self.special_block(block.parameters()) {
            return Frame::Skip;
        }
        let name = call.name();
        let name = name.as_slice();
        if name == b"lambda" {
            return Frame::Stop;
        }
        let args = call.arguments().map_or(0, |a| a.arguments().len());
        if !call.is_safe_navigation()
            && (name == b"define_method" || name == b"define_singleton_method")
            && args == 1
        {
            return Frame::Stop;
        }
        if !has_arguments(block.parameters()) {
            return Frame::Skip;
        }
        if call.receiver().is_some() && !call.is_safe_navigation() {
            Frame::Suppress
        } else {
            Frame::Skip
        }
    }

    fn mark_paren(&mut self, node: &Node<'_>) {
        if node.as_return_node().is_some() {
            self.parens.insert(node.location().start() as usize);
        }
    }

    fn mark_paren_stmts(&mut self, stmts: Option<ruby_prism::StatementsNode<'_>>) {
        if let Some(s) = stmts {
            let body = s.body();
            if body.len() == 1 {
                self.mark_paren(&body.iter().next().unwrap());
            }
        }
    }
}

/// Whether Parser's `args` node of a plain block has children.
fn has_arguments(params: Option<Node<'_>>) -> bool {
    match params {
        None => false,
        // Below the numblock/itblock versions `_1`/`it` are method calls.
        Some(Node::NumberedParametersNode { .. }) | Some(Node::ItParametersNode { .. }) => false,
        Some(params) => {
            let Some(bp) = params.as_block_parameters_node() else {
                return true;
            };
            if !bp.locals().is_empty() {
                return true;
            }
            match bp.parameters() {
                None => false,
                Some(p) => {
                    !p.requireds().is_empty()
                        || !p.optionals().is_empty()
                        || p.rest().is_some()
                        || !p.posts().is_empty()
                        || !p.keywords().is_empty()
                        || p.keyword_rest().is_some()
                        || p.block().is_some()
                }
            }
        }
    }
}

impl Walker<'_> {
    fn check(&mut self, node: &ReturnNode<'_>) {
        for frame in self.frames.iter().rev() {
            match frame {
                Frame::Stop => break,
                Frame::Skip => continue,
                Frame::Suppress => return,
            }
        }
        let args: Vec<Node<'_>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let (msg, replacement) = match self.cfg.style {
            Style::Return => {
                if !(args.len() == 1 && args[0].as_nil_node().is_some()) {
                    return;
                }
                (RETURN_MSG, "return")
            }
            Style::ReturnNil => {
                if node.arguments().is_some() || self.frames.is_empty() {
                    return;
                }
                let r = if self.parens.contains(&begin) {
                    "(return nil)"
                } else {
                    "return nil"
                };
                (RETURN_NIL_MSG, r)
            }
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            msg.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: replacement.as_bytes().to_vec(),
                replacement_json: None,
            }]),
        ));
    }
}
