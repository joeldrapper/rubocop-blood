//! `Lint/NonLocalExitFromIterator`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every value-less `return` and walks its
//! `any_block`/`any_def` ancestors, innermost first: a `def`/`defs` or a
//! lambda block stops the walk; so does a block whose send is
//! `(send _ {:define_method :define_singleton_method} _)`; a block without
//! arguments is skipped; a block with arguments whose send is
//! `(call !nil? ...)` gets the offense (on the `return` keyword) and stops
//! the walk. Parser-vs-Prism mapping:
//!
//! * `return` without children = a ReturnNode without `arguments`
//!   (`return()` has a `begin` child in Parser and a ParenthesesNode
//!   argument in Prism).
//! * A Parser `block`/`numblock`/`itblock` wraps its send: a Prism CallNode
//!   with a BlockNode is that ancestor for everything inside the call
//!   (receiver and arguments as well as the block), so the frame is pushed
//!   for the whole CallNode.
//! * `-> {}` is `(block (lambda) ...)` in Parser: Prism's LambdaNode, a
//!   lambda block (`lambda?`). A CallNode block whose method is `lambda`
//!   (`send_node.method?(:lambda)`, any receiver, `&.` too) is one as well.
//! * `super do |x| end` / `super(...) do |x| end` (Prism's
//!   ForwardingSuperNode/SuperNode with a block): the send is a `zsuper`/
//!   `super` node, which is never a lambda, `define_method` or a `call`, so
//!   such a block never stops the walk and never offends; no frame needed.
//! * `define_method?`: a `send` (not `&.`) named `define_method` or
//!   `define_singleton_method` with exactly one Parser argument (a block
//!   literal leaves no block-pass, so Prism's argument count).
//! * `chained_send?`: the CallNode has a receiver (`send`/`csend` alike).
//! * `argument_list.empty?`: a block's `argument_list` is its `argument`
//!   descendants (`arg`, `optarg`, `restarg`, `kwarg`, `kwoptarg`,
//!   `kwrestarg`, `blockarg`, `forward_arg`, `shadowarg`), so `**nil`
//!   (`kwnilarg`) alone counts as no argument while shadow args (`|;x|`)
//!   count. A numblock (`_1`, Ruby >= 2.7) and an itblock (`it`, Ruby >= 3.4)
//!   always have one; below those versions Parser reads `_1`/`it` as plain
//!   method calls and the block has no arguments, while Prism still gives
//!   NumberedParametersNode/ItParametersNode.
//! * `def`/`defs` = Prism's DefNode (its receiver and parameters inside it).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, CallNode, DefNode, LambdaNode, Node, ReturnNode, Visit};

pub const COP_NAME: &str = "Lint/NonLocalExitFromIterator";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NonLocalExitFromIterator),
    notes: "0 diffs: spec corpus, 5 repos own + default config (cop has no options), edge cases (numblock/itblock by target Ruby 3.3/3.4, lambda/define_method, shadow args, **nil, blocks in receivers)",
};

const MSG: &str = "Non-local exit from iterator, without return value. \
                   `next`, `break`, `Array#find`, `Array#any?`, etc. is preferred.";

pub struct NonLocalExitFromIterator;

pub struct Cfg {
    ruby27: bool,
    ruby34: bool,
}

impl super::NativeCop for NonLocalExitFromIterator {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let v = config.target_ruby_version();
        Ok(Box::new(Cfg {
            ruby27: v >= 2.7,
            ruby34: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            frames: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// What an `any_block`/`any_def` ancestor does to the walk.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Frame {
    /// A `def`/`defs`, a lambda block, or a `define_method` block: stop.
    Stop,
    /// A block without arguments, or one whose send has no receiver: skip.
    Skip,
    /// A block with arguments on a chained send: offense, then stop.
    Offend,
}

struct Walker<'c> {
    cfg: &'c Cfg,
    frames: Vec<Frame>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn with_frame(&mut self, frame: Frame, f: impl FnOnce(&mut Self)) {
        self.frames.push(frame);
        f(self);
        self.frames.pop();
    }

    fn block_frame(&self, call: &CallNode<'_>, block: &BlockNode<'_>) -> Frame {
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
        if !self.has_arguments(block) {
            return Frame::Skip;
        }
        if call.receiver().is_some() {
            Frame::Offend
        } else {
            Frame::Skip
        }
    }

    fn has_arguments(&self, block: &BlockNode<'_>) -> bool {
        match block.parameters() {
            None => false,
            Some(Node::NumberedParametersNode { .. }) => self.cfg.ruby27,
            Some(Node::ItParametersNode { .. }) => self.cfg.ruby34,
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
                            || p.keyword_rest()
                                .is_some_and(|k| k.as_no_keywords_parameter_node().is_none())
                            || p.block().is_some()
                    }
                }
            }
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        match node.block().and_then(|b| b.as_block_node()) {
            Some(block) => {
                let frame = self.block_frame(node, &block);
                self.with_frame(frame, |w| ruby_prism::visit_call_node(w, node));
            }
            None => ruby_prism::visit_call_node(self, node),
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.with_frame(Frame::Stop, |w| ruby_prism::visit_lambda_node(w, node));
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.with_frame(Frame::Stop, |w| ruby_prism::visit_def_node(w, node));
    }

    fn visit_return_node(&mut self, node: &ReturnNode<'pr>) {
        if node.arguments().is_none() {
            for frame in self.frames.iter().rev() {
                match frame {
                    Frame::Stop => break,
                    Frame::Skip => continue,
                    Frame::Offend => {
                        let kw = node.keyword_loc();
                        self.offenses.push(offense(
                            COP_NAME,
                            Severity::Warning,
                            MSG.to_string(),
                            kw.start() as usize,
                            kw.end() as usize,
                            None,
                        ));
                        break;
                    }
                }
            }
        }
        ruby_prism::visit_return_node(self, node);
    }
}
