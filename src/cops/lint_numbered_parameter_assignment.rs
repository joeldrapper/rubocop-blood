//! `Lint/NumberedParameterAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `lvasgn` whose name matches
//! `/\A_(\d+)\z/`, over the whole node, with the "reserved" message when the
//! number (`to_i` of the digits, so `_01` reads as `1`) is in `1..9` and the
//! "similar" message otherwise. Parser-vs-Prism mapping of `lvasgn`:
//!
//! * `x = v` = LocalVariableWriteNode; the `lvasgn` covers the whole write.
//! * `x += v`, `x ||= v`, `x &&= v` = LocalVariable{Operator,Or,And}WriteNode;
//!   the `lvasgn` inside the `op_asgn`/`or_asgn`/`and_asgn` is just the name.
//! * A LocalVariableTargetNode in a multiple assignment (directly, or under
//!   a splat `*x`), a `rescue => x` or a `for x in` index; it covers the
//!   name. The targets of a pattern are Parser `match_var`s and the named
//!   captures of `/(?<x>)/ =~ s` belong to a `match_with_lvasgn`, so those
//!   are not `lvasgn`s.
//!
//! The target's Prism parent is read from an ancestor stack; Prism's
//! visitor walks a `rescue` clause without the branch hooks, so
//! `visit_rescue_node` pushes it itself.
//!
//! `_1 = v` .. `_9 = v` are syntax errors for Prism (and for Parser at
//! Ruby >= 3.0), so such files never reach this cop: they go to the bridge
//! whole (upstream reports them at 2.7, only `Lint/Syntax` at 3.0+).
//! Natively the "reserved" message is seen only for names like `_01`.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, Visit};

pub const COP_NAME: &str = "Lint/NumberedParameterAssignment";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NumberedParameterAssignment),
    notes: "0 diffs: spec corpus, 5 repos own+default config, edge files \
            (op/or/and-asgn, masgn/splat/nested mlhs, for, rescue =>, patterns, \
            named captures, args, `_01`/`_0`/bignum, CRLF, EUC-JP, binary, \
            invalid UTF-8, `_1 = x`) at TargetRubyVersion 2.7, 3.3, 3.4, 4.0",
};

pub struct NumberedParameterAssignment;

pub struct Cfg;

impl super::NativeCop for NumberedParameterAssignment {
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
            offenses: vec![],
            stack: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// The message for an `lvasgn` named `name`, if upstream flags it.
fn message(name: &[u8]) -> Option<String> {
    let digits = name.strip_prefix(b"_")?;
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    // `Integer#to_s` of `to_i`: leading zeros dropped, any size.
    let first = digits.iter().position(|&b| b != b'0');
    let number = first.map_or("0", |i| std::str::from_utf8(&digits[i..]).unwrap());
    let template = if number.len() == 1 && number != "0" {
        "is reserved for numbered parameter"
    } else {
        "is similar to numbered parameter"
    };
    Some(format!("`_{number}` {template}; consider another name."))
}

/// Whether a LocalVariableTargetNode whose parent is `parent` (and
/// grandparent `grand`) is an `lvasgn` in Parser.
fn lvasgn_target(parent: Option<&Node<'_>>, grand: Option<&Node<'_>>) -> bool {
    let assignment =
        |n: &Node<'_>| n.as_multi_write_node().is_some() || n.as_multi_target_node().is_some();
    match parent {
        Some(p) if assignment(p) => true,
        Some(p) if p.as_rescue_node().is_some() || p.as_for_node().is_some() => true,
        Some(p) if p.as_splat_node().is_some() => grand.is_some_and(assignment),
        _ => false,
    }
}

struct Walker<'pr> {
    offenses: Vec<Offense>,
    stack: Vec<Node<'pr>>,
}

impl<'pr> Walker<'pr> {
    fn lvasgn(&mut self, name: &[u8], loc: Location<'_>) {
        let Some(msg) = message(name) else {
            return;
        };
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses
            .push(offense(COP_NAME, Severity::Warning, msg, begin, end, None));
    }

    /// The Prism parent of a leaf node (`n == 1`), and further up.
    fn ancestor(&self, n: usize) -> Option<&Node<'pr>> {
        self.stack.len().checked_sub(n).map(|i| &self.stack[i])
    }
}

impl<'pr> Visit<'pr> for Walker<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    /// Prism's visitor reaches a `rescue` clause (and its `subsequent`)
    /// through `visit_rescue_node` directly, without the branch hooks, so
    /// it is pushed here to be the parent of its `=> x` target.
    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        self.stack.push(node.as_node());
        ruby_prism::visit_rescue_node(self, node);
        self.stack.pop();
    }

    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.lvasgn(node.name().as_slice(), node.location());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.lvasgn(node.name().as_slice(), node.name_loc());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.lvasgn(node.name().as_slice(), node.name_loc());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.lvasgn(node.name().as_slice(), node.name_loc());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        if lvasgn_target(self.ancestor(1), self.ancestor(2)) {
            self.lvasgn(node.name().as_slice(), node.location());
        }
    }
}
