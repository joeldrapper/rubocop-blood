//! `Style/NestedModifier`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `if`/`while`/`until` node in
//! pre-order: a modifier-form node whose Parser parent is a modifier-form
//! node, and that no earlier offense node contains (`part_of_ignored_node?`,
//! by source range), is reported at its keyword and ignored. The correction
//! (only when both are `if`/`unless`) replaces the inner keyword through the
//! end of the outer condition with `outer_kw lhs op rhs`.
//!
//! Parser-vs-Prism mapping:
//!
//! * Modifier form: an `IfNode` with an `if` keyword and no `end` (not a
//!   ternary or `elsif`), an `UnlessNode` without `end`, a `WhileNode` /
//!   `UntilNode` without `end` that is not `begin ... end while`
//!   (`while_post`). An `IfNode`/`UnlessNode` that is an `InNode`'s pattern
//!   is Parser's `if_guard`, not an `if`.
//! * A modifier's Parser body is the sole statement of its `StatementsNode`.
//! * `low_precedence?` / `operand_source` / `requires_parens?` see Parser
//!   types: a call with a literal block is a `block` (neither `send` nor
//!   `csend`), a `&blk` is an argument, `super` with a literal block is a
//!   `block`, a bare `super` is `zsuper`. `COMPARISON_OPERATORS &
//!   node.children` is true for `send`/`csend` of a comparison, a `sym` of
//!   one, and a `def`/`defs` of one.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallNode, IfNode, InNode, Location, Node, UnlessNode, UntilNode, Visit, WhileNode,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/NestedModifier";

const MSG: &str = "Avoid using nested modifiers.";

/// rubocop-ast's `COMPARISON_OPERATORS`.
const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NestedModifier),
    notes: "no options; zero diffs: spec corpus, real-world corpus (default and own configs), \
            autocorrect -a/-A (repos and rubocop spec suite); setter operands \
            (`a.b = 1` -> `(a.b=(1))`) and the `defined? a && b` correction reproduced",
};

pub struct NestedModifier;

struct Configured;

impl super::NativeCop for NestedModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: &file.source.raw,
            guards: HashSet::new(),
            ignored: vec![],
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// A Parser `if` node (`if`/`unless`, modifier or not) or `while`/`until`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    If,
    Unless,
    Loop,
}

/// A modifier-form conditional, as `check` sees it.
struct Modifier<'pr> {
    kind: Kind,
    keyword: Location<'pr>,
    predicate: Node<'pr>,
    body: Option<Node<'pr>>,
    begin: usize,
    end: usize,
}

fn sole_statement<'pr>(s: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let s = s?;
    let body = s.body();
    if body.len() == 1 {
        body.iter().next()
    } else {
        None
    }
}

impl<'pr> Modifier<'pr> {
    fn of(node: &Node<'pr>, guards: &HashSet<usize>) -> Option<Modifier<'pr>> {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if guards.contains(&begin)
            && (node.as_if_node().is_some() || node.as_unless_node().is_some())
        {
            return None;
        }
        if let Some(n) = node.as_if_node() {
            let kw = n.if_keyword_loc()?;
            if kw.as_slice() != b"if" || n.end_keyword_loc().is_some() {
                return None;
            }
            return Some(Modifier {
                kind: Kind::If,
                keyword: kw,
                predicate: n.predicate(),
                body: sole_statement(n.statements()),
                begin,
                end,
            });
        }
        if let Some(n) = node.as_unless_node() {
            if n.end_keyword_loc().is_some() {
                return None;
            }
            return Some(Modifier {
                kind: Kind::Unless,
                keyword: n.unless_keyword_loc(),
                predicate: n.predicate(),
                body: sole_statement(n.statements()),
                begin,
                end,
            });
        }
        if let Some(n) = node.as_while_node() {
            if n.is_begin_modifier() || n.end_keyword_loc().is_some() {
                return None;
            }
            return Some(Modifier {
                kind: Kind::Loop,
                keyword: n.while_keyword_loc(),
                predicate: n.predicate(),
                body: sole_statement(n.statements()),
                begin,
                end,
            });
        }
        if let Some(n) = node.as_until_node() {
            if n.is_begin_modifier() || n.end_keyword_loc().is_some() {
                return None;
            }
            return Some(Modifier {
                kind: Kind::Loop,
                keyword: n.until_keyword_loc(),
                predicate: n.predicate(),
                body: sole_statement(n.statements()),
                begin,
                end,
            });
        }
        None
    }

    fn keyword_str(&self) -> &'static str {
        match self.kind {
            Kind::If => "if",
            Kind::Unless => "unless",
            Kind::Loop => "",
        }
    }
}

struct Checker<'a> {
    src: &'a [u8],
    /// Start offsets of `InNode` guards (Parser `if_guard`/`unless_guard`).
    guards: HashSet<usize>,
    /// Ranges of the nodes upstream's `ignore_node` recorded.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'a> Checker<'a> {
    fn src(&self, node: &Node<'_>) -> &'a [u8] {
        let l = node.location();
        &self.src[l.start() as usize..l.end() as usize]
    }

    fn report(&mut self, outer: &Modifier<'_>, inner: &Modifier<'_>) {
        let kw = &inner.keyword;
        let edits = if inner.kind != Kind::Loop && outer.kind != Kind::Loop {
            let end = outer.predicate.location().end() as usize;
            Some(vec![Edit {
                begin: kw.start() as usize,
                end,
                replacement: self.new_expression(inner, outer),
                replacement_json: None,
            }])
        } else {
            None
        };
        self.offenses.push(crate::cops::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            kw.start() as usize,
            kw.end() as usize,
            edits,
        ));
        self.ignored.push((inner.begin, inner.end));
    }

    fn new_expression(&self, inner: &Modifier<'_>, outer: &Modifier<'_>) -> Vec<u8> {
        let operator: &[u8] = if outer.kind == Kind::If { b"&&" } else { b"||" };
        let lh = self.left_hand_operand(&outer.predicate, operator);
        let rh = self.right_hand_operand(&inner.predicate, inner.kind != outer.kind);
        let mut out = Vec::new();
        out.extend_from_slice(outer.keyword_str().as_bytes());
        out.push(b' ');
        out.extend_from_slice(&lh);
        out.push(b' ');
        out.extend_from_slice(operator);
        out.push(b' ');
        out.extend_from_slice(&rh);
        out
    }

    fn left_hand_operand(&self, cond: &Node<'_>, operator: &[u8]) -> Vec<u8> {
        let expr = self.operand_source(cond);
        if (cond.as_or_node().is_some() && operator == b"&&") || low_precedence(cond) {
            paren(expr)
        } else {
            expr
        }
    }

    fn right_hand_operand(&self, cond: &Node<'_>, negated: bool) -> Vec<u8> {
        let mut expr = self.operand_source(cond);
        if requires_parens(cond, negated) {
            expr = paren(expr);
        }
        if negated {
            expr.insert(0, b'!');
        }
        expr
    }

    fn operand_source(&self, cond: &Node<'_>) -> Vec<u8> {
        if let Some(call) = cond.as_call_node()
            && parser_type(&call) == CallType::Send
            && crate::cops::util::has_parser_args(&call)
            && !crate::cops::util::operator_method(call.name().as_slice())
        {
            return self.add_parentheses_to_method_arguments(&call);
        }
        self.src(cond).to_vec()
    }

    fn add_parentheses_to_method_arguments(&self, call: &CallNode<'_>) -> Vec<u8> {
        let mut expr = Vec::new();
        if let Some(r) = call.receiver() {
            expr.extend_from_slice(self.src(&r));
            expr.push(b'.');
        }
        expr.extend_from_slice(call.name().as_slice());
        expr.push(b'(');
        let mut args: Vec<&[u8]> = vec![];
        if let Some(a) = call.arguments() {
            for arg in a.arguments().iter() {
                args.push(self.src(&arg));
            }
        }
        if let Some(b) = call.block() {
            args.push(self.src(&b));
        }
        expr.extend_from_slice(&args.join(&b", "[..]));
        expr.push(b')');
        expr
    }
}

fn paren(expr: Vec<u8>) -> Vec<u8> {
    let mut out = Vec::with_capacity(expr.len() + 2);
    out.push(b'(');
    out.extend_from_slice(&expr);
    out.push(b')');
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallType {
    Send,
    Csend,
    /// A call with a literal block: Parser's `block`/`numblock`/`itblock`.
    Block,
}

fn parser_type(call: &CallNode<'_>) -> CallType {
    if crate::cops::util::literal_block(call).is_some() {
        CallType::Block
    } else if call.is_safe_navigation() {
        CallType::Csend
    } else {
        CallType::Send
    }
}

/// `low_precedence?`.
fn low_precedence(node: &Node<'_>) -> bool {
    if let Some(n) = node.as_and_node() {
        return n.operator_loc().as_slice() == b"and";
    }
    if let Some(n) = node.as_or_node() {
        return n.operator_loc().as_slice() == b"or";
    }
    if let Some(n) = node.as_if_node() {
        // `[if ternary?]`
        return n.if_keyword_loc().is_none();
    }
    if is_assignment(node) {
        return true;
    }
    if let Some(call) = node.as_call_node() {
        match parser_type(&call) {
            CallType::Send => {
                // `[send prefix_not?]`
                return call.name().as_slice() == b"!"
                    && call.message_loc().is_some_and(|m| m.as_slice() == b"not");
            }
            CallType::Csend => {
                return crate::cops::util::has_parser_args(&call)
                    && !call.opening_loc().is_some_and(|l| l.as_slice() == b"(")
                    && !crate::cops::util::operator_method(call.name().as_slice());
            }
            CallType::Block => return false,
        }
    }
    if let Some(n) = node.as_yield_node() {
        return n.arguments().is_some() && n.lparen_loc().is_none();
    }
    if let Some(n) = node.as_super_node() {
        let block = n.block();
        if block.as_ref().is_some_and(|b| b.as_block_node().is_some()) {
            return false;
        }
        let has_args = n.arguments().is_some() || block.is_some();
        return has_args && n.lparen_loc().is_none();
    }
    false
}

/// rubocop-ast's `assignment?`: `lvasgn ivasgn cvasgn gvasgn casgn masgn
/// op_asgn or_asgn and_asgn`, and on a `send`/`csend`/`indexasgn`
/// (`MethodDispatchNode`) `setter_method?`: `loc.operator`, the `=` of
/// `a.b = 1`, `a&.b = 1`, `a[1] = 2` (not `a.b=(1)`).
fn is_assignment(node: &Node<'_>) -> bool {
    if let Some(call) = node.as_call_node() {
        return parser_type(&call) != CallType::Block && call.equal_loc().is_some();
    }
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
    )
}

/// `requires_parens?`.
fn requires_parens(node: &Node<'_>, negated: bool) -> bool {
    let operator_keyword = node.as_and_node().is_some() || node.as_or_node().is_some();
    (negated && operator_keyword)
        || node.as_or_node().is_some()
        || low_precedence(node)
        || has_comparison_child(node)
}

/// `!(COMPARISON_OPERATORS & node.children).empty?`.
fn has_comparison_child(node: &Node<'_>) -> bool {
    let name = if let Some(call) = node.as_call_node() {
        if parser_type(&call) == CallType::Block {
            return false;
        }
        call.name().as_slice().to_vec()
    } else if let Some(s) = node.as_symbol_node() {
        s.unescaped().to_vec()
    } else if let Some(d) = node.as_def_node() {
        d.name().as_slice().to_vec()
    } else {
        return false;
    };
    COMPARISON_OPERATORS.contains(&name.as_slice())
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        let pattern = node.pattern();
        if pattern.as_if_node().is_some() || pattern.as_unless_node().is_some() {
            self.guards.insert(pattern.location().start() as usize);
        }
        ruby_prism::visit_in_node(self, node);
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.on_conditional(&node.as_node());
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_conditional(&node.as_node());
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        self.on_conditional(&node.as_node());
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        self.on_conditional(&node.as_node());
        ruby_prism::visit_until_node(self, node);
    }
}

impl Checker<'_> {
    /// `check(node)` for a node, visited before its children. A modifier's
    /// modifier body is checked here too (as upstream will when it reaches
    /// it, with this node as its parent), since Prism nodes carry no parent
    /// link.
    fn on_conditional(&mut self, node: &Node<'_>) {
        let Some(outer) = Modifier::of(node, &self.guards) else {
            return;
        };
        let Some(inner) = outer
            .body
            .as_ref()
            .and_then(|b| Modifier::of(b, &self.guards))
        else {
            return;
        };
        // `part_of_ignored_node?(inner)`: by range, as upstream checks it
        // when it visits the inner node (after this one).
        if self
            .ignored
            .iter()
            .any(|&(b, e)| b <= inner.begin && e >= inner.end)
        {
            return;
        }
        self.report(&outer, &inner);
    }
}
