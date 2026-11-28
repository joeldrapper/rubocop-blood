//! `Style/ClassVars`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks and no corrector:
//!
//! - `on_cvasgn`: every Parser `cvasgn`, reported at its `loc.name` with the
//!   variable's name in the message. Parser makes a `cvasgn` of `@@a = 1`
//!   (Prism `ClassVariableWriteNode`), of the target inside `@@a += 1`,
//!   `@@a ||= 1` and `@@a &&= 1` (`op_asgn`/`or_asgn`/`and_asgn` around a
//!   value-less `cvasgn`; Prism `ClassVariable{Operator,Or,And}WriteNode`),
//!   and of a target in `@@a, b = ...`, `for @@a in ...` and
//!   `rescue => @@a` (Prism `ClassVariableTargetNode`). In every one of them
//!   the name is Prism's `name_loc` (a target node's whole location).
//! - `on_send` (`RESTRICT_ON_SEND = [:class_variable_set]`, no `on_csend`):
//!   a `send` named `class_variable_set`, with or without a receiver but not
//!   `&.`, with a first argument, reported at that argument with its source
//!   in the message. Prism's `CallNode` without the safe-navigation flag;
//!   Parser's first argument is Prism's first `arguments` entry, or the
//!   `BlockArgumentNode` (`&blk`, an argument in Parser) when there are no
//!   others. The value-less `send` inside `x.class_variable_set ||= 1`
//!   (Prism `CallOrWriteNode` and friends) has no arguments, so it is never
//!   reported, and neither is a Prism node other than `CallNode`.
//!
//! A first argument's Parser expression is its Prism location (a heredoc's
//! is its opener in both).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    CallNode, ClassVariableAndWriteNode, ClassVariableOperatorWriteNode, ClassVariableOrWriteNode,
    ClassVariableTargetNode, ClassVariableWriteNode, Location, Visit,
};

pub const COP_NAME: &str = "Style/ClassVars";

pub const COP: super::Cop = super::Cop {
    native: Some(&ClassVars),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, corpus (own and default config), edge cases \
            (op/or/and assignments, multiple assignment, for, rescue, &., &blk, \
            splat, heredoc, keyword hash); no options, no autocorrect",
};

pub struct ClassVars;

struct Cfg;

impl super::NativeCop for ClassVars {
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
        let mut v = Visitor {
            src: &file.source.raw,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Visitor<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl Visitor<'_> {
    /// `add_offense(range, message: format(MSG, class_var: text))`, where
    /// the text is the range's source (a `cvasgn` name is its source too).
    fn add(&mut self, loc: &Location<'_>) {
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        // `add_offense` drops a second offense at one range.
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let text = String::from_utf8_lossy(&self.src[begin..end]);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Replace class var {text} with a class instance var."),
            begin,
            end,
            None,
        ));
    }
}

impl<'pr> Visit<'pr> for Visitor<'_> {
    fn visit_class_variable_write_node(&mut self, node: &ClassVariableWriteNode<'pr>) {
        self.add(&node.name_loc());
        ruby_prism::visit_class_variable_write_node(self, node);
    }

    fn visit_class_variable_operator_write_node(
        &mut self,
        node: &ClassVariableOperatorWriteNode<'pr>,
    ) {
        self.add(&node.name_loc());
        ruby_prism::visit_class_variable_operator_write_node(self, node);
    }

    fn visit_class_variable_or_write_node(&mut self, node: &ClassVariableOrWriteNode<'pr>) {
        self.add(&node.name_loc());
        ruby_prism::visit_class_variable_or_write_node(self, node);
    }

    fn visit_class_variable_and_write_node(&mut self, node: &ClassVariableAndWriteNode<'pr>) {
        self.add(&node.name_loc());
        ruby_prism::visit_class_variable_and_write_node(self, node);
    }

    fn visit_class_variable_target_node(&mut self, node: &ClassVariableTargetNode<'pr>) {
        self.add(&node.location());
        ruby_prism::visit_class_variable_target_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.name().as_slice() == b"class_variable_set" && !node.is_safe_navigation() {
            let first = node
                .arguments()
                .and_then(|a| a.arguments().iter().next())
                .map(|n| n.location())
                .or_else(|| {
                    node.block()
                        .and_then(|b| b.as_block_argument_node())
                        .map(|b| b.location())
                });
            if let Some(loc) = first {
                self.add(&loc);
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}
