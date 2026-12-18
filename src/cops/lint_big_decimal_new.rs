//! `Lint/BigDecimalNew`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(send (const ${nil? cbase}
//! :BigDecimal) :new ...)` in `on_send` only (no `&.`). Parser-vs-Prism
//! mapping: every CallNode named `new` without `&.` whose receiver is a
//! `BigDecimal` ConstantReadNode or a parentless `::BigDecimal`
//! ConstantPathNode, plus the `send` Parser builds inside `op_asgn`,
//! `or_asgn` and `and_asgn` for `BigDecimal.new += 1` (Prism's
//! CallOperatorWriteNode/CallOrWriteNode/CallAndWriteNode with read name
//! `new`). A multiple-assignment target is `new=` in both ASTs, so it never
//! matches. The dot may be `::` (`BigDecimal::new(1)`).
//!
//! The offense is the selector; the correction removes the selector, the dot
//! and the `::` of `::BigDecimal`, as three removals (ascending order, as
//! upstream's corrector reports them).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node};

pub const COP_NAME: &str = "Lint/BigDecimalNew";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BigDecimalNew),
    notes: "",
};

const MSG: &str = "`BigDecimal.new()` is deprecated. Use `BigDecimal()` instead.";

pub struct BigDecimalNew;

impl super::NativeCop for BigDecimalNew {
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

pub struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::CallNode,
            super::nodes::Kind::CallOperatorWriteNode,
            super::nodes::Kind::CallOrWriteNode,
            super::nodes::Kind::CallAndWriteNode,
        ]) {
            let n = nodes.node(id);
            if let Some(n) = n.as_call_node() {
                w.visit_call_node(&n);
            } else if let Some(n) = n.as_call_operator_write_node() {
                w.visit_call_operator_write_node(&n);
            } else if let Some(n) = n.as_call_or_write_node() {
                w.visit_call_or_write_node(&n);
            } else if let Some(n) = n.as_call_and_write_node() {
                w.visit_call_and_write_node(&n);
            }
        }
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

fn removal(loc: &Location<'_>) -> Edit {
    Edit {
        begin: loc.start() as usize,
        end: loc.end() as usize,
        replacement: vec![],
        replacement_json: None,
    }
}

impl Walker {
    /// One Parser `send`: its receiver, dot, selector and method name.
    fn check(
        &mut self,
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
        name: &[u8],
        safe_navigation: bool,
    ) {
        if safe_navigation || name != b"new" {
            return;
        }
        let (Some(receiver), Some(dot), Some(selector)) = (receiver, dot, selector) else {
            return;
        };
        // `(const ${nil? cbase} :BigDecimal)`: the captured cbase, if any.
        let cbase = if let Some(c) = receiver.as_constant_read_node() {
            if c.name().as_slice() != b"BigDecimal" {
                return;
            }
            None
        } else if let Some(p) = receiver.as_constant_path_node() {
            if p.parent().is_some() || p.name().is_none_or(|n| n.as_slice() != b"BigDecimal") {
                return;
            }
            Some(p.delimiter_loc())
        } else {
            return;
        };
        let mut edits = vec![];
        if let Some(cb) = &cbase {
            edits.push(removal(cb));
        }
        edits.push(removal(&dot));
        edits.push(removal(&selector));
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            selector.start() as usize,
            selector.end() as usize,
            Some(edits),
        ));
    }
}

impl Walker {
    fn visit_call_node(&mut self, node: &CallNode<'_>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
            node.name().as_slice(),
            node.is_safe_navigation(),
        );
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'_>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
        );
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'_>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
        );
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'_>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
            node.read_name().as_slice(),
            node.is_safe_navigation(),
        );
    }
}
