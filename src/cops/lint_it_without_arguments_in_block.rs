//! `Lint/ItWithoutArgumentsInBlock`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` for `it` (no `on_csend`): it
//! takes the nearest Parser `block` ancestor (`each_ancestor(:block).first`,
//! so `numblock`s are skipped and `def`/`class` are crossed), requires its
//! arguments to be `empty_and_without_delimiters?`, and flags the send when
//! it has no receiver, no arguments, no parentheses and is not a block's
//! `send_node`. The cop has `maximum_target_ruby_version 3.3`, which the
//! runner applies, so it only runs where `it` is never a block parameter.
//! No autocorrect.
//!
//! Parser-vs-Prism mapping:
//!
//! * The runner's tree is Prism at its latest syntax, where a bare `it` in a
//!   parameterless block is an `ItLocalVariableReadNode` and `it [1]` or
//!   `it -1` read that local. Upstream parses with the target's syntax
//!   (Parser up to 3.2, `Prism::Translation::Parser33` at 3.3), where `it` is
//!   always a method call (`it [1]` is `it([1])`). So when the tree has an
//!   `it` local, the file is reparsed with Prism's 3.3 syntax
//!   (`Version::CRuby3_3`) and that tree is used; if the reparse fails, the
//!   latest tree is used with `ItLocalVariableReadNode` read as
//!   `(send nil :it)`.
//! * `(send nil :it)` = a CallNode named `it` with no receiver, no
//!   arguments, no `opening_loc` and no `block` (Parser's arguments include
//!   a block-pass, Prism's `block` BlockArgumentNode; a literal block makes
//!   the send a `block`'s `send_node`).
//! * Parser `block` = a Prism BlockNode or LambdaNode whose parameters are
//!   not NumberedParametersNode (that is a `numblock`). Its arguments are
//!   `empty_and_without_delimiters?` when it has no parameters node (or an
//!   ItParametersNode); a BlockParametersNode always has parameters or
//!   `||`/`()` delimiters.
//! * Parser's `block` wraps its send, so a call's receiver and arguments
//!   (`foo(it) { }`, `it.map { }`, `super(it) { }`) have that block as an
//!   ancestor, while Prism nests the BlockNode inside the CallNode or
//!   SuperNode: those children are visited under the call's block.

use super::nodes::{Id, Kind, NodeIndex};
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::Node;

pub const COP_NAME: &str = "Lint/ItWithoutArgumentsInBlock";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ItWithoutArgumentsInBlock),
    notes: "0 diffs: spec corpus; 5 repos, own and default config; default repos at \
            TargetRubyVersion 2.7, 3.3 (prism and whitequark), 3.4; `it` stress files at \
            2.7, 3.2, 3.3 (both engines), 3.4, 4.0. Reparses with Prism's 3.3 syntax when \
            the tree has an `it` local.",
};

const MSG: &str = "`it` calls without arguments will refer to the first block param in Ruby 3.4; \
                   use `it()` or `self.it`.";

pub struct ItWithoutArgumentsInBlock;

pub struct Cfg;

impl super::NativeCop for ItWithoutArgumentsInBlock {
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
        let mut w = Walker::default();
        w.check(file.nodes());
        if !w.saw_it_local {
            return w.offenses;
        }
        let opts = ruby_prism::Options::default()
            .version(ruby_prism::Version::CRuby3_3)
            .build();
        let reparse = ruby_prism::parse_with_options(&file.source.raw, &opts);
        if reparse.errors().next().is_some() {
            return w.offenses;
        }
        let mut w = Walker::default();
        w.check(&NodeIndex::build(&reparse.node()));
        w.offenses
    }
}

#[derive(Default)]
struct Walker {
    offenses: Vec<Offense>,
    /// The nearest Parser `block` ancestor: `None` without one, else
    /// whether its arguments are `empty_and_without_delimiters?`.
    block: Option<bool>,
    /// The tree has an `it` local (Prism's latest syntax).
    saw_it_local: bool,
}

/// The state inside a block with these parameters: `None` for a
/// `numblock`, which is not a Parser `block`, so it keeps the enclosing one.
fn block_state(params: Option<Node<'_>>) -> Option<bool> {
    match params {
        None => Some(true),
        Some(p) if p.as_numbered_parameters_node().is_some() => None,
        Some(p) => Some(p.as_it_parameters_node().is_some()),
    }
}

/// [`Walker::block`] at node `id`: the state of its nearest Parser `block`.
/// A BlockNode or LambdaNode holds its own children; a call's or `super`'s
/// literal block also holds the call's receiver and arguments (but not the
/// call itself).
fn block_at(nodes: &NodeIndex<'_>, id: Id) -> Option<bool> {
    let mut child = id;
    for a in nodes.ancestors(id) {
        let n = nodes.node(a);
        let params = if let Some(b) = n.as_block_node() {
            Some(b.parameters())
        } else if let Some(l) = n.as_lambda_node() {
            Some(l.parameters())
        } else if nodes.kind(child) == Kind::BlockNode {
            // The call's block itself: visited outside it.
            None
        } else if let Some(c) = n.as_call_node() {
            c.block()
                .and_then(|b| b.as_block_node())
                .map(|b| b.parameters())
        } else if let Some(c) = n.as_super_node() {
            c.block()
                .and_then(|b| b.as_block_node())
                .map(|b| b.parameters())
        } else {
            None
        };
        if let Some(params) = params
            && let Some(state) = block_state(params)
        {
            return Some(state);
        }
        child = a;
    }
    None
}

impl Walker {
    /// `on_send` for `it`, in walk order.
    fn check(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::ItLocalVariableReadNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                if node.name().as_slice() == b"it"
                    && node.receiver().is_none()
                    && node.arguments().is_none()
                    && node.opening_loc().is_none()
                    && node.block().is_none()
                {
                    self.block = block_at(nodes, id);
                    let loc = node.location();
                    self.add(loc.start() as usize, loc.end() as usize);
                }
            } else {
                self.saw_it_local = true;
                self.block = block_at(nodes, id);
                let loc = node.location();
                self.add(loc.start() as usize, loc.end() as usize);
            }
        }
    }

    fn add(&mut self, begin: usize, end: usize) {
        if self.block != Some(true) {
            return;
        }
        if !self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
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
}
