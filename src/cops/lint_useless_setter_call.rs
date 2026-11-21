//! `Lint/UselessSetterCall`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), for every `def`/`defs` with a body that is not
//! a void context (`initialize` defined with `def`, or an assignment method
//! name), takes the body's last expression; when it is a setter `send` on an
//! `lvar` receiver and `MethodVariableTracker` says that variable holds a
//! locally made object, it flags the receiver and inserts `"\n" + indent +
//! name` after the setter call. Parser-vs-Prism mapping:
//!
//! * Body: Parser's `begin` (several statements, or one parenthesized
//!   group) = a Prism StatementsNode with several statements, or one
//!   statement that is a ParenthesesNode (its statements are then the
//!   `begin`'s children; `()` has none, so nothing is flagged). A body with
//!   `rescue`/`ensure` (Prism's implicit BeginNode) is a `rescue`/`ensure`
//!   node, never a send.
//! * `(send (lvar _) ...)` + `setter_method?` (`loc.operator`): a CallNode
//!   with the ATTRIBUTE_WRITE flag (`a.b = c`, `a[i] = c`; not
//!   `a.[]=(i, c)`), not `&.` (a `csend`), on a LocalVariableReadNode.
//! * The tracker scans the Parser body pre-order, overwriting a variable's
//!   entry at each assignment, so the visiting order is Parser's: Prism's
//!   field order matches it except for `unless`, whose Parser node is
//!   `(if cond else_body then_body)`; the else branch is visited first.
//! * `masgn` = MultiWriteNode (children not scanned). Its `lhs.children`
//!   are `lefts`, a SplatNode `rest` (an ImplicitRestNode, `a, = x`, is no
//!   child) and `rights`; lvasgn/ivasgn/cvasgn/gvasgn = the
//!   Local/Instance/Class/GlobalVariableTargetNode. `rhs.array_type?` = an
//!   ArrayNode value (bracketed or not).
//! * `or_asgn`/`and_asgn`/`op_asgn` on a variable = the Local/Instance/
//!   Class/GlobalVariable{Or,And,Operator}WriteNode (children not scanned);
//!   on anything else (CallOrWriteNode, ConstantOrWriteNode, ...) the
//!   children are scanned as usual.
//! * `lvasgn`/... with a value = the Local/Instance/Class/GlobalVariable
//!   WriteNode (children still scanned). Assignments without a value
//!   (`rescue => e`, `for x in`) are TargetNodes and are skipped.
//! * `variable?` = a Local/Instance/Class/GlobalVariableReadNode (`it` is
//!   falsy either way). `literal?` = string, xstring, symbol, numeric,
//!   array, hash, regexp, range, `true`/`false`/`nil` nodes, plus
//!   `__FILE__` (`str`) and `__LINE__` (`int`); `__ENCODING__` is a
//!   `const`. A constructor `send` is a CallNode named `new` without `&.`
//!   and without a literal block (a `block` node); `&blk` is fine.

use super::util::column;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{DefNode, Node, Visit};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/UselessSetterCall";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessSetterCall),
    notes: "spec corpus, 5 repos (own and default config) and autocorrect -a/-A on rails, mastodon, discourse and the spec corpus: 0 diffs",
};

const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

pub struct UselessSetterCall;

pub struct Cfg;

impl super::NativeCop for UselessSetterCall {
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
        let mut w = Walker {
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

/// `DefNode#void_context?`.
fn void_context(def: &DefNode<'_>) -> bool {
    let name = def.name();
    let name = name.as_slice();
    (def.receiver().is_none() && name == b"initialize")
        || (!COMPARISON_OPERATORS.contains(&name) && name.ends_with(b"="))
}

/// `last_expression(body)`.
fn last_expression<'pr>(body: Node<'pr>) -> Option<Node<'pr>> {
    let Some(stmts) = body.as_statements_node() else {
        // A `rescue`/`ensure` body.
        return Some(body);
    };
    let list: Vec<Node<'pr>> = stmts.body().iter().collect();
    if list.len() == 1 {
        let only = list.into_iter().next().unwrap();
        if let Some(parens) = only.as_parentheses_node() {
            // A single parenthesized group: Parser's `begin` is the body.
            return match parens.body() {
                Some(inner) => match inner.as_statements_node() {
                    Some(s) => s.body().iter().last(),
                    None => Some(inner),
                },
                None => None,
            };
        }
        return Some(only);
    }
    list.into_iter().last()
}

impl Walker<'_, '_> {
    fn on_def(&mut self, def: &DefNode<'_>) {
        let Some(body) = def.body() else {
            return;
        };
        if void_context(def) {
            return;
        }
        let Some(last) = last_expression(body) else {
            return;
        };
        let Some(call) = last.as_call_node() else {
            return;
        };
        if !call.is_attribute_write() || call.is_safe_navigation() {
            return;
        }
        let Some(recv) = call
            .receiver()
            .and_then(|r| r.as_local_variable_read_node())
        else {
            return;
        };
        let name = recv.name();
        let name = name.as_slice().to_vec();
        let mut tracker = Tracker {
            local: HashMap::new(),
        };
        tracker.visit(&def.body().unwrap());
        if !tracker.get(&name) {
            return;
        }
        let rloc = recv.location();
        let (begin, end) = (rloc.start() as usize, rloc.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let src = self.file.source;
        let source_name = String::from_utf8_lossy(&src.raw[begin..end]).into_owned();
        let lloc = call.location();
        let (lbegin, lend) = (lloc.start() as usize, lloc.end() as usize);
        let mut text = String::from("\n");
        text.push_str(&" ".repeat(column(src, lbegin)));
        text.push_str(&source_name);
        let mut corrector = Corrector::new(src.raw.len());
        let _ = corrector.insert_after(lbegin, lend, text.into_bytes());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message: format!("Useless setter call to local variable `{source_name}`."),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}

/// `MethodVariableTracker`: a missing entry is `nil`; only truthiness is
/// ever read.
struct Tracker {
    local: HashMap<Vec<u8>, bool>,
}

/// `variable?`: the variable read's name.
fn variable_name(node: &Node<'_>) -> Option<Vec<u8>> {
    let name = if let Some(n) = node.as_local_variable_read_node() {
        n.name()
    } else if let Some(n) = node.as_instance_variable_read_node() {
        n.name()
    } else if let Some(n) = node.as_class_variable_read_node() {
        n.name()
    } else {
        node.as_global_variable_read_node()?.name()
    };
    Some(name.as_slice().to_vec())
}

/// `Node#literal?`.
fn literal(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::XStringNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::RegularExpressionNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::RangeNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::NilNode { .. }
            | Node::SourceFileNode { .. }
            | Node::SourceLineNode { .. }
    )
}

/// `constructor?(node)`.
fn constructor(node: &Node<'_>) -> bool {
    if literal(node) {
        return true;
    }
    let Some(call) = node.as_call_node() else {
        return false;
    };
    !call.is_safe_navigation()
        && call.block().is_none_or(|b| b.as_block_node().is_none())
        && call.name().as_slice() == b"new"
}

impl Tracker {
    fn get(&self, name: &[u8]) -> bool {
        self.local.get(name).copied().unwrap_or(false)
    }

    /// `process_assignment(asgn_node, rhs_node)`.
    fn assign(&mut self, name: &[u8], rhs: &Node<'_>) {
        let value = match variable_name(rhs) {
            Some(var) => self.get(&var),
            None => constructor(rhs),
        };
        self.local.insert(name.to_vec(), value);
    }

    fn set_true(&mut self, name: &[u8]) {
        self.local.insert(name.to_vec(), true);
    }
}

/// The name of an lvasgn/ivasgn/cvasgn/gvasgn target of a `masgn`.
fn target_name(node: &Node<'_>) -> Option<Vec<u8>> {
    let name = if let Some(n) = node.as_local_variable_target_node() {
        n.name()
    } else if let Some(n) = node.as_instance_variable_target_node() {
        n.name()
    } else if let Some(n) = node.as_class_variable_target_node() {
        n.name()
    } else {
        node.as_global_variable_target_node()?.name()
    };
    Some(name.as_slice().to_vec())
}

impl<'pr> Visit<'pr> for Tracker {
    fn visit_multi_write_node(&mut self, node: &ruby_prism::MultiWriteNode<'pr>) {
        let mut lhs: Vec<Node<'pr>> = node.lefts().iter().collect();
        if let Some(rest) = node.rest()
            && rest.as_splat_node().is_some()
        {
            lhs.push(rest);
        }
        lhs.extend(node.rights().iter());
        let value = node.value();
        let rhs: Option<Vec<Node<'pr>>> =
            value.as_array_node().map(|a| a.elements().iter().collect());
        for (index, target) in lhs.iter().enumerate() {
            let Some(name) = target_name(target) else {
                continue;
            };
            match rhs.as_ref().and_then(|r| r.get(index)) {
                Some(rhs_node) => self.assign(&name, rhs_node),
                None => self.set_true(&name),
            }
        }
        // `throw :skip_children`.
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        // Parser's `(if cond else_body then_body)`.
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    // Plain assignments: recorded, then their children are scanned.
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.assign(node.name().as_slice(), &node.value());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_instance_variable_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
        ruby_prism::visit_instance_variable_write_node(self, node);
    }

    fn visit_class_variable_write_node(&mut self, node: &ruby_prism::ClassVariableWriteNode<'pr>) {
        self.assign(node.name().as_slice(), &node.value());
        ruby_prism::visit_class_variable_write_node(self, node);
    }

    fn visit_global_variable_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
        ruby_prism::visit_global_variable_write_node(self, node);
    }

    // `||=` / `&&=` on a variable: recorded, children skipped.
    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
    }

    fn visit_instance_variable_or_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOrWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
    }

    fn visit_instance_variable_and_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableAndWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
    }

    fn visit_class_variable_or_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOrWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
    }

    fn visit_class_variable_and_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableAndWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
    }

    fn visit_global_variable_or_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOrWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
    }

    fn visit_global_variable_and_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableAndWriteNode<'pr>,
    ) {
        self.assign(node.name().as_slice(), &node.value());
    }

    // `op=` on a variable: `true`, children skipped.
    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.set_true(node.name().as_slice());
    }

    fn visit_instance_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOperatorWriteNode<'pr>,
    ) {
        self.set_true(node.name().as_slice());
    }

    fn visit_class_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOperatorWriteNode<'pr>,
    ) {
        self.set_true(node.name().as_slice());
    }

    fn visit_global_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOperatorWriteNode<'pr>,
    ) {
        self.set_true(node.name().as_slice());
    }
}
