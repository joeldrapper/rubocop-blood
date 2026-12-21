//! `Style/AndOr`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports the operator of every `and`/`or` node
//! written with a keyword: with `EnforcedStyle: always` from `on_and`/`on_or`,
//! with `conditionals` (the default) only for those found by `each_node` in
//! the condition of an `if`/`while`/`until` (and their post forms). The
//! corrector adds parentheses around operands that would bind differently
//! with `&&`/`||`.
//!
//! Parser-vs-Prism mapping:
//!
//! * `and`/`or` are `AndNode`/`OrNode`; `operator_loc` is `loc.operator`.
//!   Pattern alternation (`in a | b`) is not an `or` in either AST.
//! * Parser's `if` is `IfNode` (including ternaries and `elsif`) and
//!   `UnlessNode`; `while`/`while_post` is `WhileNode`, `until`/`until_post`
//!   is `UntilNode`; the condition is `predicate`. An `IfNode`/`UnlessNode`
//!   that is an `InNode`'s pattern is Parser's `if_guard`/`unless_guard`
//!   (no `on_if`); its `statements` hold the pattern, visited before the
//!   guard as Parser's `in_pattern` children are.
//! * Parser converts ranges and regexps in conditions (through `and`/`or`,
//!   `!` and single-child `begin`) into flip-flops and `match_current_line`;
//!   Prism does the same (`FlipFlopNode`, `MatchLastLineNode`), so only a
//!   `RangeNode` is Parser's `irange`/`erange`.
//! * A Parser `block`/`numblock`/`itblock` is a `CallNode` whose `block` is a
//!   `BlockNode`, a `SuperNode`/`ForwardingSuperNode` with a `BlockNode`, or
//!   a `LambdaNode` (whose `send_node` is `(send nil :lambda)`, which has no
//!   arguments, so every correction of it is a no-op). Its range is the
//!   Prism node's; the `send` part is [`send_range`] for a call.
//! * `send`/`csend` are `CallNode`; `super` is `SuperNode`; `zsuper`
//!   (`ForwardingSuperNode`) is neither a call nor a `super` for `type?`.
//!   `setter_method?` (`loc.operator`) is `equal_loc`, which `a.b = 1`,
//!   `a&.b = 1` and `a[1] = 2` have and an explicit `a.[]=(1, 2)` lacks.
//!   `loc.selector` is `message_loc` (`[1]` for an index), `super`'s
//!   `selector` is its keyword; `loc.dot` is `call_operator_loc`;
//!   `loc.begin`/`loc.end` of a send are `opening_loc`/`closing_loc` (`(`,
//!   or `[`/`]` for an index) and of `super`/`yield`/`defined?` the
//!   `lparen_loc`/`rparen_loc`; a `not(x)` call has `opening_loc` `(`, as
//!   Parser's `not_op` gives it `loc.begin`. `return`/`next`/`break` never
//!   have `loc.begin` (`return(1)` is a `begin` argument in both ASTs).
//!   A `&blk` is an argument in Parser and the call's `block` in Prism.
//! * `assignment?` (`lvasgn ivasgn cvasgn gvasgn casgn masgn op_asgn
//!   or_asgn and_asgn`) is every `*WriteNode` (local, instance, class,
//!   global, constant, constant path, multi) and every `*OperatorWriteNode`,
//!   `*OrWriteNode`, `*AndWriteNode` (those include `Call*` and `Index*`).
//!   `MatchWriteNode` is Parser's `match_with_lvasgn`, not an assignment.
//! * `node.parent.and_type?` for an `or` node holds when the `OrNode` is a
//!   direct child of an `AndNode` (parentheses are a `ParenthesesNode` in
//!   Prism and a `begin` in Parser). `node.equal?(node.parent.children.last)`
//!   for an operand is whether it is the right-hand side.
//! * The traversal is pre-order with Parser's child order, so offenses (and
//!   their correctors, which the team merges in that order) come out in
//!   upstream's order; `UnlessNode` visits its `else` before its body, as
//!   Parser's `(if cond else_body body)` does.
//! * Each correction is a `Corrector` built with upstream's calls in
//!   upstream's order. A corrector call that fails (`ClobberingError`)
//!   aborts the callback as upstream's raise does: the offense is dropped
//!   (its range stays taken) and the cop error is recorded.

use super::nodes::{Id, Kind, NodeIndex};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{
    AndNode, CallNode, IfNode, InNode, Node, OrNode, SuperNode, UnlessNode, UntilNode, Visit,
    WhileNode,
};
use std::collections::HashSet;

use super::util::{column, line0, operator_method, send_range};

pub const COP_NAME: &str = "Style/AndOr";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AndOr),
    notes: "both EnforcedStyles native; 0 diffs: spec corpus, 5 repos own + default config, EnforcedStyle always on default repos, edge cases under Parser and Prism engines; autocorrect native (-a/-A on rails/mastodon/discourse, -A on spec corpus)",
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Conditionals,
    Always,
}

pub struct AndOr;

struct Configured {
    style: Style,
}

impl super::NativeCop for AndOr {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        // `ConfigurableEnforcedStyle#style`: raises unless the style is one
        // of `SupportedStyles`; leave anything unusual to the bridge.
        let name = cop_config
            .get("EnforcedStyle")
            .and_then(Value::as_str)
            .ok_or("unsupported EnforcedStyle")?;
        let style = match name {
            "conditionals" => Style::Conditionals,
            "always" => Style::Always,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        let supported = cop_config
            .get("SupportedStyles")
            .map(Value::to_array)
            .unwrap_or_default();
        if !supported.iter().any(|v| v.as_str() == Some(name)) {
            return Err("EnforcedStyle not in SupportedStyles".into());
        }
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut ck = Checker {
            file,
            src: &file.source.raw,
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        match self.style {
            Style::Always => {
                for (node, parent_and) in logical_nodes(nodes, nodes.root()) {
                    // Each `on_and`/`on_or` is its own callback: an error
                    // stops only that one.
                    if let Err(e) = ck.process_logical_operator(&node, parent_and) {
                        ck.error(&node, e);
                    }
                }
            }
            Style::Conditionals if preorder_conditionals(nodes) => {
                for id in nodes.ids_of_any(&[
                    Kind::IfNode,
                    Kind::UnlessNode,
                    Kind::WhileNode,
                    Kind::UntilNode,
                ]) {
                    // The condition (`predicate`) is the first child each
                    // of these visits.
                    let mut v = CondVisitor { ck: &mut ck };
                    v.on_conditionals_at(nodes, id, id + 1);
                }
            }
            Style::Conditionals => {
                let mut v = CondVisitor { ck: &mut ck };
                v.visit(&file.parse.node());
            }
        }
        ck.offenses
    }
}

/// Why a callback stopped (upstream raises).
enum Raised {
    Clobbering,
    UnaryNegation,
}

/// Whether the `conditionals` walk reaches the conditionals in preorder:
/// it does unless it reorders some children (an `unless` with an `else`,
/// visited else-first, or an `in` pattern with a guard), and then the cop
/// walks the tree itself ([`CondVisitor`]).
fn preorder_conditionals(nodes: &NodeIndex<'_>) -> bool {
    nodes
        .of(Kind::UnlessNode)
        .all(|(_, n)| n.as_unless_node().unwrap().else_clause().is_none())
        && nodes.of(Kind::InNode).all(|(_, n)| {
            let p = n.as_in_node().unwrap().pattern();
            p.as_if_node().is_none() && p.as_unless_node().is_none()
        })
}

/// Every `and`/`or` node in the subtree of `root`, pre-order, with
/// whether its parent (in that subtree) is an `and` node
/// (`node.parent&.and_type?`).
fn logical_nodes<'pr>(nodes: &NodeIndex<'pr>, root: Id) -> Vec<(Node<'pr>, bool)> {
    nodes
        .subtree(root)
        .filter_map(|id| match nodes.kind(id) {
            Kind::AndNode => Some((nodes.node(id).as_and_node()?.as_node(), false)),
            Kind::OrNode => {
                let parent_and = id != root
                    && nodes
                        .parent(id)
                        .is_some_and(|p| nodes.kind(p) == Kind::AndNode);
                Some((nodes.node(id).as_or_node()?.as_node(), parent_and))
            }
            _ => None,
        })
        .collect()
}

/// [`logical_nodes`] for a tree the cop walks itself.
fn logical_nodes_walk<'pr>(root: &Node<'pr>) -> Vec<(Node<'pr>, bool)> {
    let mut c = Collect {
        out: vec![],
        under_and: HashSet::new(),
    };
    c.visit(root);
    c.out
}

struct Collect<'pr> {
    out: Vec<(Node<'pr>, bool)>,
    /// Ranges of `OrNode`s that are a direct child of an `AndNode`.
    under_and: HashSet<(usize, usize)>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

impl<'pr> Visit<'pr> for Collect<'pr> {
    fn visit_and_node(&mut self, node: &AndNode<'pr>) {
        self.out.push((node.as_node(), false));
        for child in [node.left(), node.right()] {
            if child.as_or_node().is_some() {
                self.under_and.insert(range(&child));
            }
        }
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &OrNode<'pr>) {
        let n = node.as_node();
        let parent_and = self.under_and.contains(&range(&n));
        self.out.push((n, parent_and));
        ruby_prism::visit_or_node(self, node);
    }
}

/// The `conditionals` walk: `on_if`/`on_while`/`on_until` (and the post
/// forms) inspect their condition.
struct CondVisitor<'c, 'a, 'f> {
    ck: &'c mut Checker<'a, 'f>,
}

impl<'pr> CondVisitor<'_, '_, '_> {
    /// [`Self::on_conditionals`] for the node `id` of the index, whose
    /// condition is `condition`.
    fn on_conditionals_at(&mut self, nodes: &NodeIndex<'pr>, id: Id, condition: Id) {
        for (op, parent_and) in logical_nodes(nodes, condition) {
            if let Err(e) = self.ck.process_logical_operator(&op, parent_and) {
                self.ck.error(nodes.node(id), e);
                return;
            }
        }
    }

    fn on_conditionals(&mut self, node: &Node<'pr>, condition: &Node<'pr>) {
        for (op, parent_and) in logical_nodes_walk(condition) {
            if let Err(e) = self.ck.process_logical_operator(&op, parent_and) {
                // The callback stops; the rest of this condition is not
                // inspected by this node.
                self.ck.error(node, e);
                return;
            }
        }
    }
}

impl<'pr> Visit<'pr> for CondVisitor<'_, '_, '_> {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.on_conditionals(&node.as_node(), &node.predicate());
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_conditionals(&node.as_node(), &node.predicate());
        // Parser: `(if cond else_body body)`.
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        self.on_conditionals(&node.as_node(), &node.predicate());
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        self.on_conditionals(&node.as_node(), &node.predicate());
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        let pattern = node.pattern();
        // `in pattern if guard`: an `if_guard`, not an `if`.
        let guard = if let Some(g) = pattern.as_if_node() {
            Some((g.statements(), g.predicate()))
        } else {
            pattern
                .as_unless_node()
                .map(|g| (g.statements(), g.predicate()))
        };
        match guard {
            Some((stmts, predicate)) => {
                if let Some(s) = stmts {
                    self.visit_statements_node(&s);
                }
                self.visit(&predicate);
            }
            None => self.visit(&pattern),
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

/// A Parser `send`/`csend` or `super` node, as `correct_send` sees it.
enum Dispatch<'pr> {
    Call(CallNode<'pr>),
    Super(SuperNode<'pr>),
}

impl<'pr> Dispatch<'pr> {
    fn name(&self) -> &'pr [u8] {
        match self {
            Dispatch::Call(c) => c.name().as_slice(),
            Dispatch::Super(_) => b"super",
        }
    }

    /// `node.loc.dot` (`.`, `&.` or `::`).
    fn dot(&self) -> Option<&'pr [u8]> {
        match self {
            Dispatch::Call(c) => c.call_operator_loc().map(|l| l.as_slice()),
            Dispatch::Super(_) => None,
        }
    }

    /// `node.selector.end_pos`.
    fn selector_end(&self) -> Option<usize> {
        match self {
            Dispatch::Call(c) => c.message_loc().map(|l| l.end() as usize),
            Dispatch::Super(s) => Some(s.keyword_loc().end() as usize),
        }
    }

    /// `parenthesized_call?`: `loc.begin` is `(`.
    fn parenthesized_call(&self) -> bool {
        match self {
            Dispatch::Call(c) => c.opening_loc().is_some_and(|l| l.as_slice() == b"("),
            Dispatch::Super(s) => s.lparen_loc().is_some(),
        }
    }

    /// `parenthesized?`: `loc.end` is `)`.
    fn parenthesized(&self) -> bool {
        match self {
            Dispatch::Call(c) => c.closing_loc().is_some_and(|l| l.as_slice() == b")"),
            Dispatch::Super(s) => s.rparen_loc().is_some(),
        }
    }

    fn block_arg(&self) -> Option<Node<'pr>> {
        let b = match self {
            Dispatch::Call(c) => c.block(),
            Dispatch::Super(s) => s.block(),
        };
        b.filter(|b| b.as_block_argument_node().is_some())
    }

    fn has_literal_block(&self) -> bool {
        let b = match self {
            Dispatch::Call(c) => c.block(),
            Dispatch::Super(s) => s.block(),
        };
        b.is_some_and(|b| b.as_block_node().is_some())
    }

    fn arguments(&self) -> Option<ruby_prism::ArgumentsNode<'pr>> {
        match self {
            Dispatch::Call(c) => c.arguments(),
            Dispatch::Super(s) => s.arguments(),
        }
    }

    /// `arguments?` (a `&blk` counts).
    fn has_arguments(&self) -> bool {
        self.arguments().is_some() || self.block_arg().is_some()
    }

    /// `last_argument`'s range.
    fn last_argument(&self) -> Option<(usize, usize)> {
        if let Some(b) = self.block_arg() {
            return Some(range(&b));
        }
        self.arguments()
            .and_then(|a| a.arguments().iter().last())
            .map(|a| range(&a))
    }

    /// The Parser node's range without a literal block.
    fn send_range(&self) -> (usize, usize) {
        match self {
            Dispatch::Call(c) => send_range(c),
            Dispatch::Super(s) => {
                let start = s.location().start() as usize;
                let mut end = s.keyword_loc().end() as usize;
                if let Some(a) = s.arguments() {
                    end = end.max(a.location().end() as usize);
                }
                if let Some(b) = self.block_arg() {
                    end = end.max(range(&b).1);
                }
                if let Some(r) = s.rparen_loc() {
                    end = end.max(r.end() as usize);
                }
                (start, end)
            }
        }
    }

    /// `node.block_node || node`: the range of the block wrapping the call,
    /// or of the call.
    fn block_or_send_range(&self) -> (usize, usize) {
        if self.has_literal_block() {
            match self {
                Dispatch::Call(c) => range(&c.as_node()),
                Dispatch::Super(s) => range(&s.as_node()),
            }
        } else {
            self.send_range()
        }
    }
}

/// What `correct_operand` makes of a node: `expr.send_node` for a block.
enum Operand<'pr> {
    Dispatch(Dispatch<'pr>),
    /// A lambda's `(send nil :lambda)`: a call nothing is corrected on.
    LambdaSend,
    Other,
}

fn operand<'pr>(node: &Node<'pr>) -> Operand<'pr> {
    if let Some(c) = node.as_call_node() {
        Operand::Dispatch(Dispatch::Call(c))
    } else if let Some(s) = node.as_super_node() {
        Operand::Dispatch(Dispatch::Super(s))
    } else if node.as_lambda_node().is_some() {
        Operand::LambdaSend
    } else {
        Operand::Other
    }
}

/// Whether the Prism node is a Parser `block`/`numblock`/`itblock`.
fn is_any_block(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        return c.block().is_some_and(|b| b.as_block_node().is_some());
    }
    if let Some(s) = node.as_super_node() {
        return s.block().is_some_and(|b| b.as_block_node().is_some());
    }
    if let Some(s) = node.as_forwarding_super_node() {
        return s.block().is_some();
    }
    node.as_lambda_node().is_some()
}

/// `assignment?`.
fn is_assignment(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
    )
}

/// `wrap_in_parentheses?`.
fn wrap_in_parentheses(node: &Node<'_>) -> bool {
    match node {
        Node::ReturnNode { .. }
        | Node::NextNode { .. }
        | Node::BreakNode { .. }
        | Node::YieldNode { .. }
        | Node::MatchPredicateNode { .. }
        | Node::MatchRequiredNode { .. }
        | Node::RangeNode { .. }
        | Node::DefinedNode { .. } => true,
        Node::IfNode { .. } => node
            .as_if_node()
            .is_some_and(|i| i.if_keyword_loc().is_none()),
        _ => is_assignment(node),
    }
}

/// `parenthesized_call?` of a node `wrap_in_parentheses?` accepts.
fn other_parenthesized_call(node: &Node<'_>) -> bool {
    if let Some(y) = node.as_yield_node() {
        return y.lparen_loc().is_some();
    }
    if let Some(d) = node.as_defined_node() {
        return d.lparen_loc().is_some();
    }
    false
}

/// `node.children.empty?` of a node `wrap_in_parentheses?` accepts.
fn other_childless(node: &Node<'_>) -> bool {
    if let Some(r) = node.as_return_node() {
        return r.arguments().is_none();
    }
    if let Some(n) = node.as_next_node() {
        return n.arguments().is_none();
    }
    if let Some(b) = node.as_break_node() {
        return b.arguments().is_none();
    }
    if let Some(y) = node.as_yield_node() {
        return y.arguments().is_none();
    }
    false
}

const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

type Res = Result<(), Raised>;

fn clob<T, E>(r: Result<T, E>) -> Result<T, Raised> {
    r.map_err(|_| Raised::Clobbering)
}

impl<'a, 'f> Checker<'a, 'f> {
    fn error(&self, node: &Node<'_>, e: Raised) {
        let start = node.location().start() as usize;
        let (class, message) = match e {
            Raised::Clobbering => (
                "Parser::ClobberingError",
                "Parser::Source::TreeRewriter detected clobbering",
            ),
            Raised::UnaryNegation => ("RuntimeError", "unrecognized unary negation operator"),
        };
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line0(self.file.source, start) as u64 + 1),
            column: Some(column(self.file.source, start) as u64),
            class: class.to_string(),
            message: message.to_string(),
        });
    }

    fn process_logical_operator(&mut self, node: &Node<'_>, parent_and: bool) -> Res {
        let (op, left, right, is_and) = if let Some(n) = node.as_and_node() {
            (n.operator_loc(), n.left(), n.right(), true)
        } else if let Some(n) = node.as_or_node() {
            (n.operator_loc(), n.left(), n.right(), false)
        } else {
            return Ok(());
        };
        let current = op.as_slice();
        if current == b"&&" || current == b"||" {
            return Ok(());
        }
        let (begin, end) = (op.start() as usize, op.end() as usize);
        if !self.seen.insert((begin, end)) {
            return Ok(());
        }
        let prefer = if is_and { "&&" } else { "||" };
        let message = format!(
            "Use `{prefer}` instead of `{}`.",
            String::from_utf8_lossy(current)
        );
        let mut c = Corrector::new(self.src.len());
        let built = (|| -> Res {
            self.correct_operand(&left, false, &mut c)?;
            self.correct_operand(&right, true, &mut c)?;
            clob(c.replace(begin, end, prefer))?;
            // `keep_operator_precedence`.
            if !is_and && parent_and {
                let (b, e) = range(node);
                clob(c.wrap(b, e, "(", ")"))?;
            } else if is_and && right.as_or_node().is_some() {
                let (b, e) = range(&right);
                clob(c.wrap(b, e, "(", ")"))?;
            }
            Ok(())
        })();
        if let Err(e) = built {
            // Upstream only runs the corrector block on an enabled line.
            if self
                .file
                .enabled_line(COP_NAME, line0(self.file.source, begin))
            {
                return Err(e);
            }
            c = Corrector::new(self.src.len());
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        });
        Ok(())
    }

    fn correct_operand(&self, expr: &Node<'_>, is_last: bool, c: &mut Corrector) -> Res {
        match operand(expr) {
            Operand::Dispatch(d) => self.correct_send(&d, c),
            Operand::LambdaSend => Ok(()),
            // A `zsuper` (with or without a block) is neither a call nor
            // one of `wrap_in_parentheses?`'s types.
            Operand::Other if expr.as_forwarding_super_node().is_some() => Ok(()),
            Operand::Other => {
                if wrap_in_parentheses(expr) {
                    self.correct_other_node(expr, is_last, c)
                } else {
                    Ok(())
                }
            }
        }
    }

    fn correct_send(&self, node: &Dispatch<'_>, c: &mut Corrector) -> Res {
        if node.name() == b"!"
            && let Dispatch::Call(call) = node
        {
            return self.correct_not(call, c);
        }
        if let Dispatch::Call(call) = node
            && call.equal_loc().is_some()
        {
            // `correct_setter`.
            if let Some(r) = call.receiver() {
                let (b, e) = range(&r);
                clob(c.insert_before(b, e, "("))?;
            }
            if let Some((b, e)) = node.last_argument() {
                clob(c.insert_after(b, e, ")"))?;
            }
            return Ok(());
        }
        if wrap_whole_call(node) {
            // `correct_other(node.block_node || node)`.
            if !node.has_literal_block() && node.parenthesized_call() {
                return Ok(());
            }
            let (b, e) = node.block_or_send_range();
            return clob(c.wrap(b, e, "(", ")"));
        }
        self.correct_block_receiver(node, c)?;
        if !correctable_send(node) {
            return Ok(());
        }
        let Some(begin_paren) = node.selector_end() else {
            return Ok(());
        };
        // `whitespace_before_arg`: one character after the selector, unless
        // the call's source has a `?` followed by a non-space.
        let (sb, se) = node.send_range();
        let text = &self.src[sb..se];
        let predicate_glued = text
            .windows(2)
            .any(|w| w[0] == b'?' && !super::util::is_space(w[1]));
        let end_paren = if predicate_glued {
            begin_paren
        } else {
            next_char_end(self.src, begin_paren)
        };
        clob(c.remove(begin_paren, end_paren))?;
        clob(c.insert_before(begin_paren, end_paren, "("))?;
        if let Some((b, e)) = node.last_argument() {
            clob(c.insert_after(b, e, ")"))?;
        }
        Ok(())
    }

    fn correct_not(&self, node: &CallNode<'_>, c: &mut Corrector) -> Res {
        let Some(receiver) = node.receiver() else {
            // `negation_method?` needs a receiver.
            return Err(Raised::UnaryNegation);
        };
        let selector = node.message_loc().map(|l| l.as_slice());
        if selector == Some(b"!".as_slice()) {
            // `receiver.send_node` for a block, then only a call or `super`.
            match operand(&receiver) {
                Operand::Dispatch(d) => self.correct_send(&d, c),
                Operand::LambdaSend | Operand::Other => Ok(()),
            }
        } else if selector == Some(b"not".as_slice()) {
            // `correct_other(node)`: a send has children.
            if node.opening_loc().is_some_and(|l| l.as_slice() == b"(") {
                return Ok(());
            }
            let (b, e) = send_range(node);
            clob(c.wrap(b, e, "(", ")"))
        } else {
            Err(Raised::UnaryNegation)
        }
    }

    /// `correct_other` for a node `wrap_in_parentheses?` accepts.
    fn correct_other_node(&self, node: &Node<'_>, is_last: bool, c: &mut Corrector) -> Res {
        if other_parenthesized_call(node) {
            return Ok(());
        }
        if other_childless(node) && is_last {
            return Ok(());
        }
        let (b, e) = range(node);
        clob(c.wrap(b, e, "(", ")"))
    }

    /// `correct_block_receiver`.
    fn correct_block_receiver(&self, node: &Dispatch<'_>, c: &mut Corrector) -> Res {
        let Dispatch::Call(call) = node else {
            return Ok(());
        };
        // `receiver = receiver.receiver while receiver&.call_type?`
        let mut receiver = call.receiver();
        loop {
            let Some(r) = receiver else {
                return Ok(());
            };
            if is_any_block(&r) {
                return self.correct_operand(&r, false, c);
            }
            match r.as_call_node() {
                Some(rc) => receiver = rc.receiver(),
                None => return Ok(()),
            }
        }
    }
}

/// `wrap_whole_call?`.
fn wrap_whole_call(node: &Dispatch<'_>) -> bool {
    let name = node.name();
    if COMPARISON_OPERATORS.contains(&name) {
        return true;
    }
    if name == b"[]" {
        return false;
    }
    node.dot() == Some(b".".as_slice()) && operator_method(name)
}

/// `correctable_send?`.
fn correctable_send(node: &Dispatch<'_>) -> bool {
    if operator_method(node.name()) && node.dot().is_none() {
        return false;
    }
    !node.parenthesized() && node.has_arguments()
}

/// The end of the character starting at `pos` (Parser's positions are
/// characters; `end_paren += 1`).
fn next_char_end(src: &[u8], pos: usize) -> usize {
    let mut e = pos + 1;
    while e < src.len() && (src[e] & 0xC0) == 0x80 {
        e += 1;
    }
    e
}
