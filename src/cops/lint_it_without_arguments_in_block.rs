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

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockNode, CallNode, ItLocalVariableReadNode, LambdaNode, Node, SuperNode, Visit,
};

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
        w.visit(&file.parse.node());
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
        w.visit(&reparse.node());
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

impl Walker {
    /// The state inside a block with these parameters (a `numblock` is not a
    /// Parser `block`, so it keeps the enclosing one).
    fn block_state(&self, params: Option<Node<'_>>) -> Option<bool> {
        match params {
            None => Some(true),
            Some(p) if p.as_numbered_parameters_node().is_some() => self.block,
            Some(p) => Some(p.as_it_parameters_node().is_some()),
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

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.name().as_slice() == b"it"
            && node.receiver().is_none()
            && node.arguments().is_none()
            && node.opening_loc().is_none()
            && node.block().is_none()
        {
            let loc = node.location();
            self.add(loc.start() as usize, loc.end() as usize);
        }
        let outer = self.block;
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.block = self.block_state(b.parameters());
        }
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        self.block = outer;
        if let Some(b) = node.block() {
            self.visit(&b);
        }
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let outer = self.block;
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.block = self.block_state(b.parameters());
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        self.block = outer;
        if let Some(b) = node.block() {
            self.visit(&b);
        }
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        let outer = self.block;
        self.block = self.block_state(node.parameters());
        ruby_prism::visit_block_node(self, node);
        self.block = outer;
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let outer = self.block;
        self.block = self.block_state(node.parameters());
        ruby_prism::visit_lambda_node(self, node);
        self.block = outer;
    }

    fn visit_it_local_variable_read_node(&mut self, node: &ItLocalVariableReadNode<'pr>) {
        self.saw_it_local = true;
        let loc = node.location();
        self.add(loc.start() as usize, loc.end() as usize);
    }
}
