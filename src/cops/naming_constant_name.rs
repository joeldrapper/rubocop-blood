//! `Naming/ConstantName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `casgn` and flags its
//! name (`node.loc.name`) unless the name matches
//! `/^[[:digit:][:upper:]_]+$/` or the assigned value is "allowed". The value
//! is the casgn's expression, or the `or_asgn`'s expression when the casgn's
//! parent is an `or_asgn`. It is allowed when it is a `block`, `const` or
//! `casgn` node, a `send` with no receiver or a receiver that is neither a
//! literal nor a `(begin literal)`, or an `if` one of whose `branches` is a
//! `const`. No options, no autocorrect. Parser-vs-Prism mapping:
//!
//! * `casgn` with a value = ConstantWriteNode / ConstantPathWriteNode; the
//!   name is `name_loc` (of the target path for the latter).
//! * `casgn` under `or_asgn` (`Foo ||= v`) = ConstantOrWriteNode /
//!   ConstantPathOrWriteNode: the value is the or-write's value.
//! * `casgn` with no expression and a parent that is not an `or_asgn`
//!   (`Foo &&= v`, `Foo += v`, `A, B = ...` incl. splats and nested
//!   `mlhs`, `rescue => Foo`, `for Foo in ...`) = Constant(Path)AndWriteNode,
//!   Constant(Path)OperatorWriteNode, ConstantTargetNode,
//!   ConstantPathTargetNode: the value is nil, so the name is always checked.
//! * A casgn that is itself the expression of an `or_asgn` (`a ||= Foo = 1`):
//!   upstream takes the parent's expression, i.e. the casgn itself, which is
//!   a `casgn`, so it never offends. That is a Constant(Path)WriteNode that is
//!   the direct `value` of any Prism `*OrWriteNode`.
//! * `block` = a CallNode, SuperNode or ForwardingSuperNode with a literal
//!   BlockNode, or a LambdaNode, unless its parameters make it a `numblock`
//!   (`_1`, target Ruby 2.7+) or an `itblock` (`it`, target Ruby 3.4+): those
//!   are neither `block` nor `send`, so they are not allowed (upstream quirk,
//!   reproduced). A `&.` call with a literal block is a `block` too.
//! * `const` = ConstantReadNode, ConstantPathNode, and `__ENCODING__`
//!   (SourceEncodingNode, which Parser emits as `Encoding::UTF_8`).
//! * `send` = a CallNode without `&.` (`csend`) and without a literal block.
//! * `literal?` = str/dstr/xstr/int/float/sym/dsym/array/hash/regexp/true/
//!   false/nil/irange/erange/complex/rational: the Prism String,
//!   InterpolatedString, XString, InterpolatedXString, Integer, Float,
//!   Symbol, InterpolatedSymbol, Array, Hash, RegularExpression,
//!   InterpolatedRegularExpression, True, False, Nil, Range, Imaginary and
//!   Rational nodes, plus `__FILE__` (str) and `__LINE__` (int).
//!   `(begin literal?)` = a ParenthesesNode holding exactly one statement
//!   that is a literal.
//! * Under parser_whitequark a spaced sign folds into the numeric literal
//!   below any postfix calls (`- 1` is `(int -1)`, `- 1.abs` is `(send
//!   (int -1) :abs)`), where Prism has a `-@`/`+@` call around the operand
//!   (`util::signed_numeric_operand`): the operand is the value.
//! * `if` = IfNode (if, elsif, modifier, ternary) and UnlessNode.
//!   `IfNode#branches`: a ternary gives both branches; otherwise the `then`
//!   body, plus, when there is an `else`/`elsif` keyword, the elsif's own
//!   branches or the else body. A branch is Parser's body: the single
//!   statement of a Prism StatementsNode (several make a `begin`, none nil).

use super::nodes::Kind;
use super::util::{BlockKind, block_kind, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, StatementsNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Naming/ConstantName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ConstantName),
    notes: "0 diffs: spec corpus, rails/mastodon/discourse/sinatra/rubocop-rspec (own and default config, and TargetRubyVersion 3.4 for itblock), edge cases (or_asgn parents, masgn/rescue/for targets, numblock/itblock, literal receivers, if branches) at Ruby 2.6/2.7/3.4. No options, no autocorrect.",
};

const MSG: &str = "Use SCREAMING_SNAKE_CASE for constants.";

pub struct ConstantName;

pub struct Cfg {
    /// Parser emits `numblock` for `_1` blocks (target Ruby 2.7+).
    numblock: bool,
    /// Parser emits `itblock` for `it` blocks (target Ruby 3.4+).
    itblock: bool,
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for ConstantName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            or_values: HashSet::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::ConstantWriteNode,
            Kind::ConstantPathWriteNode,
            Kind::ConstantOrWriteNode,
            Kind::ConstantPathOrWriteNode,
            Kind::ConstantAndWriteNode,
            Kind::ConstantPathAndWriteNode,
            Kind::ConstantOperatorWriteNode,
            Kind::ConstantPathOperatorWriteNode,
            Kind::ConstantTargetNode,
            Kind::ConstantPathTargetNode,
            Kind::LocalVariableOrWriteNode,
            Kind::InstanceVariableOrWriteNode,
            Kind::ClassVariableOrWriteNode,
            Kind::GlobalVariableOrWriteNode,
            Kind::CallOrWriteNode,
            Kind::IndexOrWriteNode,
        ]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_constant_write_node() {
                w.visit_constant_write_node(&node);
            } else if let Some(node) = node.as_constant_path_write_node() {
                w.visit_constant_path_write_node(&node);
            } else if let Some(node) = node.as_constant_or_write_node() {
                w.visit_constant_or_write_node(&node);
            } else if let Some(node) = node.as_constant_path_or_write_node() {
                w.visit_constant_path_or_write_node(&node);
            } else if let Some(node) = node.as_constant_and_write_node() {
                w.visit_constant_and_write_node(&node);
            } else if let Some(node) = node.as_constant_path_and_write_node() {
                w.visit_constant_path_and_write_node(&node);
            } else if let Some(node) = node.as_constant_operator_write_node() {
                w.visit_constant_operator_write_node(&node);
            } else if let Some(node) = node.as_constant_path_operator_write_node() {
                w.visit_constant_path_operator_write_node(&node);
            } else if let Some(node) = node.as_constant_target_node() {
                w.visit_constant_target_node(&node);
            } else if let Some(node) = node.as_constant_path_target_node() {
                w.visit_constant_path_target_node(&node);
            } else if let Some(node) = node.as_local_variable_or_write_node() {
                w.visit_local_variable_or_write_node(&node);
            } else if let Some(node) = node.as_instance_variable_or_write_node() {
                w.visit_instance_variable_or_write_node(&node);
            } else if let Some(node) = node.as_class_variable_or_write_node() {
                w.visit_class_variable_or_write_node(&node);
            } else if let Some(node) = node.as_global_variable_or_write_node() {
                w.visit_global_variable_or_write_node(&node);
            } else if let Some(node) = node.as_call_or_write_node() {
                w.visit_call_or_write_node(&node);
            } else if let Some(node) = node.as_index_or_write_node() {
                w.visit_index_or_write_node(&node);
            }
        }

        w.offenses
    }
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    /// Start offsets of Constant(Path)WriteNodes that are the direct value of
    /// an or-write (their Parser parent is an `or_asgn`).
    or_values: HashSet<usize>,
    offenses: Vec<Offense>,
}

/// `SNAKE_CASE = /^[[:digit:][:upper:]_]+$/`.
fn snake_case(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c == '_' || crate::unicode::is_digit(c) || crate::unicode::is_upper(c))
}

/// Parser's body for a Prism statements list: its single statement.
fn single<'pr>(stmts: Option<StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let stmts = stmts?;
    let body = stmts.body();
    if body.len() == 1 {
        body.iter().next()
    } else {
        None
    }
}

fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some()
        || node.as_constant_path_node().is_some()
        || node.as_source_encoding_node().is_some()
}

/// `Node#literal?`.
fn is_literal(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::XStringNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::RegularExpressionNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::NilNode { .. }
            | Node::RangeNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::RationalNode { .. }
            | Node::SourceFileNode { .. }
            | Node::SourceLineNode { .. }
    )
}

/// `{(send literal? ...) (send (begin literal?) ...)}` on the receiver;
/// `whitequark` folds a spaced sign into the literal in parentheses.
fn literal_receiver(recv: &Node<'_>, whitequark: bool) -> bool {
    if is_literal(recv) {
        return true;
    }
    let Some(paren) = recv.as_parentheses_node() else {
        return false;
    };
    let inner = match paren.body() {
        None => None,
        Some(b) => match b.as_statements_node() {
            Some(s) => single(Some(s)),
            None => Some(b),
        },
    };
    inner.is_some_and(|n| {
        is_literal(&n)
            || (whitequark
                && n.as_call_node()
                    .is_some_and(|c| super::util::signed_numeric(&c).is_some()))
    })
}

/// `IfNode#branches`, keeping only whether one of them is a `const`.
fn branches_contain_const(node: &Node<'_>) -> bool {
    let mut branches: Vec<Option<Node<'_>>> = vec![];
    if let Some(i) = node.as_if_node() {
        branches.push(single(i.statements()));
        match i.subsequent() {
            None => {}
            Some(sub) => {
                if let Some(e) = sub.as_else_node() {
                    branches.push(single(e.statements()));
                } else if sub.as_if_node().is_some() {
                    // `elsif`: its own branches.
                    if branches_contain_const(&sub) {
                        return true;
                    }
                }
            }
        }
    } else if let Some(u) = node.as_unless_node() {
        branches.push(single(u.statements()));
        if let Some(e) = u.else_clause() {
            branches.push(single(e.statements()));
        }
    }
    branches.iter().flatten().any(is_const)
}

impl Walker<'_, '_> {
    /// Whether the Prism block parameters make the block a Parser `block`
    /// (not a `numblock`/`itblock`).
    fn plain_block_params(&self, params: Option<Node<'_>>) -> bool {
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() => !self.cfg.numblock,
            Some(p) if p.as_it_parameters_node().is_some() => !self.cfg.itblock,
            _ => true,
        }
    }

    fn plain_block(&self, block: &ruby_prism::BlockNode<'_>) -> bool {
        match block_kind(block) {
            BlockKind::Block => true,
            BlockKind::Numblock => !self.cfg.numblock,
            BlockKind::Itblock => !self.cfg.itblock,
        }
    }

    /// `allowed_assignment?(value)`.
    fn allowed(&self, value: Option<Node<'_>>) -> bool {
        let Some(value) = value else {
            return false;
        };
        if self.cfg.whitequark
            && let Some((operand, _)) = value
                .as_call_node()
                .and_then(|c| super::util::signed_numeric_operand(&c))
        {
            return self.allowed(Some(operand));
        }
        // `block`
        if let Some(call) = value.as_call_node() {
            if let Some(b) = call.block().and_then(|b| b.as_block_node()) {
                // A literal block: `block`, or a `numblock`/`itblock` (which
                // is neither `block` nor `send`).
                return self.plain_block(&b);
            }
            // `send` (not `csend`): no receiver, or a non-literal one.
            if call.is_safe_navigation() {
                return false;
            }
            return call
                .receiver()
                .is_none_or(|r| !literal_receiver(&r, self.cfg.whitequark));
        }
        if let Some(l) = value.as_lambda_node() {
            return self.plain_block_params(l.parameters());
        }
        if let Some(s) = value.as_super_node() {
            return s
                .block()
                .and_then(|b| b.as_block_node())
                .is_some_and(|b| self.plain_block(&b));
        }
        if let Some(s) = value.as_forwarding_super_node() {
            return s.block().is_some_and(|b| self.plain_block(&b));
        }
        // `const`, `casgn`
        if is_const(&value)
            || value.as_constant_write_node().is_some()
            || value.as_constant_path_write_node().is_some()
        {
            return true;
        }
        // `if` with a `const` branch
        if value.as_if_node().is_some() || value.as_unless_node().is_some() {
            return branches_contain_const(&value);
        }
        false
    }

    fn check(&mut self, name_loc: ruby_prism::Location<'_>, value: Option<Node<'_>>) {
        if self.allowed(value) {
            return;
        }
        let (begin, end) = (name_loc.start() as usize, name_loc.end() as usize);
        if snake_case(&self.file.source.text(begin, end)) {
            return;
        }
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            None,
        ));
    }

    /// Records a casgn that is the direct value of an `or_asgn`.
    fn note_or_value(&mut self, value: &Node<'_>) {
        if value.as_constant_write_node().is_some() || value.as_constant_path_write_node().is_some()
        {
            self.or_values.insert(value.location().start() as usize);
        }
    }
}

impl Walker<'_, '_> {
    fn visit_constant_write_node(&mut self, node: &ruby_prism::ConstantWriteNode<'_>) {
        let value = node.value();
        if self.or_values.contains(&(node.location().start() as usize)) {
            // The parent `or_asgn`'s expression is this casgn: allowed.
        } else {
            self.check(node.name_loc(), Some(value));
        }
    }

    fn visit_constant_path_write_node(&mut self, node: &ruby_prism::ConstantPathWriteNode<'_>) {
        if !self.or_values.contains(&(node.location().start() as usize)) {
            self.check(node.target().name_loc(), Some(node.value()));
        }
    }

    fn visit_constant_or_write_node(&mut self, node: &ruby_prism::ConstantOrWriteNode<'_>) {
        let value = node.value();
        self.check(node.name_loc(), Some(value));
        self.note_or_value(&node.value());
    }

    fn visit_constant_path_or_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathOrWriteNode<'_>,
    ) {
        self.check(node.target().name_loc(), Some(node.value()));
        self.note_or_value(&node.value());
    }

    fn visit_constant_and_write_node(&mut self, node: &ruby_prism::ConstantAndWriteNode<'_>) {
        self.check(node.name_loc(), None);
    }

    fn visit_constant_path_and_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathAndWriteNode<'_>,
    ) {
        self.check(node.target().name_loc(), None);
    }

    fn visit_constant_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantOperatorWriteNode<'_>,
    ) {
        self.check(node.name_loc(), None);
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathOperatorWriteNode<'_>,
    ) {
        self.check(node.target().name_loc(), None);
    }

    fn visit_constant_target_node(&mut self, node: &ruby_prism::ConstantTargetNode<'_>) {
        self.check(node.location(), None);
    }

    fn visit_constant_path_target_node(&mut self, node: &ruby_prism::ConstantPathTargetNode<'_>) {
        self.check(node.name_loc(), None);
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'_>,
    ) {
        self.note_or_value(&node.value());
    }

    fn visit_instance_variable_or_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOrWriteNode<'_>,
    ) {
        self.note_or_value(&node.value());
    }

    fn visit_class_variable_or_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOrWriteNode<'_>,
    ) {
        self.note_or_value(&node.value());
    }

    fn visit_global_variable_or_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOrWriteNode<'_>,
    ) {
        self.note_or_value(&node.value());
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'_>) {
        self.note_or_value(&node.value());
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'_>) {
        self.note_or_value(&node.value());
    }
}
