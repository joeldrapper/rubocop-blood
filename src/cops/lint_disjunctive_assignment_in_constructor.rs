//! `Lint/DisjunctiveAssignmentInConstructor`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `def` (not `defs`) named
//! `initialize` and walks the leading statements of its body (the body
//! itself, or a `begin` body's children): each `or_asgn` whose target is an
//! `ivasgn` is flagged on its `||=` operator, a non-ivar `or_asgn` is skipped,
//! and the first statement that is not an `or_asgn` ends the scan. The
//! correction replaces the operator with `=`. Parser-vs-Prism mapping:
//!
//! * `def` = a DefNode without a receiver; nested defs are visited too.
//! * The Parser body: Prism's StatementsNode with one statement is that
//!   statement, with several it is a `begin`. A lone ParenthesesNode is also
//!   a `begin` (`(@a ||= 1; @b ||= 2)`), whose children are the statements
//!   of its body; only that one level is unwrapped, as upstream does.
//! * A body with `rescue`/`ensure` is Prism's BeginNode (Parser's
//!   `rescue`/`ensure` node): not an `or_asgn`, so nothing is flagged.
//! * `or_asgn` = Prism's `*OrWriteNode`s (instance, local, global, class
//!   variable, constant, constant path, call, index); only
//!   InstanceVariableOrWriteNode offends.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Lint/DisjunctiveAssignmentInConstructor";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DisjunctiveAssignmentInConstructor),
    notes: "0 diffs: spec corpus (2), 10 real-repo dirs own/default config (rails 4 each), \
            edge files at TargetRubyVersion 2.7 and 3.4 (def self.initialize, rescue/ensure \
            bodies, one-line/endless defs, parens/begin/nested parens, multiple and non-ivar \
            ||=, modifiers, top-level/singleton-class/nested defs; 47 offenses, -A output \
            identical); autocorrect -a/-A on rails/mastodon/discourse and -A on the spec \
            corpus; no options",
};

const MSG: &str = "Unnecessary disjunctive assignment. Use plain assignment.";

pub struct DisjunctiveAssignmentInConstructor;

pub struct Cfg;

impl super::NativeCop for DisjunctiveAssignmentInConstructor {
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// Parser's `or_asgn`.
fn is_or_asgn(node: &Node<'_>) -> bool {
    node.as_instance_variable_or_write_node().is_some()
        || node.as_local_variable_or_write_node().is_some()
        || node.as_global_variable_or_write_node().is_some()
        || node.as_class_variable_or_write_node().is_some()
        || node.as_constant_or_write_node().is_some()
        || node.as_constant_path_or_write_node().is_some()
        || node.as_call_or_write_node().is_some()
        || node.as_index_or_write_node().is_some()
}

impl Walker {
    fn on_def(&mut self, def: &DefNode<'_>) {
        if def.receiver().is_some() || def.name().as_slice() != b"initialize" {
            return;
        }
        let Some(body) = def.body() else { return };
        let mut lines: Vec<Node<'_>> = match body.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![body],
        };
        if lines.len() == 1
            && let Some(parens) = lines[0].as_parentheses_node()
        {
            lines = match parens.body() {
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().collect(),
                    None => vec![b],
                },
                None => vec![],
            };
        }
        for line in &lines {
            if !is_or_asgn(line) {
                break;
            }
            if let Some(ivar) = line.as_instance_variable_or_write_node() {
                let op = ivar.operator_loc();
                let (b, e) = (op.start() as usize, op.end() as usize);
                let edit = Edit {
                    begin: b,
                    end: e,
                    replacement: b"=".to_vec(),
                    replacement_json: None,
                };
                self.offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.to_string(),
                    b,
                    e,
                    Some(vec![edit]),
                ));
            }
        }
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}
