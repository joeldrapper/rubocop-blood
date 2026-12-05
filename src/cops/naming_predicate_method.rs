//! `Naming/PredicateMethod`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) collects every return value of a `def`/`defs`
//! body: the body itself (unless it is a `begin`), the value of every
//! `return` anywhere below it (`each_descendant(:return)`, nested blocks and
//! defs included), and its last value. Conditionals (`if`, `while`, `until`,
//! `case`, `case_match`) are replaced by the last values of their branches
//! and `and`/`or` by their clauses, recursively. A method whose name ends in
//! `?` is flagged when a value is a non-boolean literal (in `conservative`
//! mode only when no value is boolean); any other method is flagged when all
//! values except `super`/`zsuper` are boolean. In `conservative` mode a
//! `super`, `zsuper` or a call that is not a comparison, predicate or
//! negation makes any name acceptable. The offense is the def's name; there
//! is no correction. Only `any?`/`all?`/`empty?` are asked of the values,
//! so upstream's `Set` (structural dedup) changes nothing and a `Vec` does.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser `begin` = a `StatementsNode` of two or more statements, or a
//!   `ParenthesesNode` (`(a)`, `(a; b)`, `()`), whose children are its
//!   statements. A lone statement is itself; no statements is `nil`. A
//!   `BeginNode` is `kwbegin`, or the `rescue`/`ensure` of a def body:
//!   opaque either way.
//! * `return` = `ReturnNode`. rubocop-ast's `WrappedArguments#arguments`
//!   replaces a `begin` first argument by its children (dropping any other
//!   argument: `return (1), 2` returns `1`). No arguments is `s(:nil)`, more
//!   than one is `s(:array)`, else the argument (`*a` is a `splat`, `a: 1` a
//!   `hash`).
//! * `if` = `IfNode`/`UnlessNode`. rubocop-ast's `IfNode#branches`: a
//!   ternary (no `if_keyword_loc`) gives both branches; without an `else`
//!   keyword only the if-branch; with one, the if-branch and either the
//!   `elsif`'s own branches (recursively) or the else-branch. The cop then
//!   adds `s(:nil)` only when the outermost node's else-branch is nil, so the
//!   implicit `nil` of an `elsif` chain without a final `else` is lost
//!   (reproduced). `unless` swaps the children, so its body is the
//!   if-branch.
//! * `case`/`case_match` = `CaseNode`/`CaseMatchNode`: `when`/`in` bodies,
//!   then the else body (or nil) when there is an `else`, and `s(:nil)` when
//!   there is no else body.
//! * `while`/`until` = `WhileNode`/`UntilNode` without the begin-modifier
//!   flag (`begin ... end while c` is `while_post`, not a conditional).
//! * `send`/`csend` = a `CallNode` without a literal block (with one it is a
//!   `block`); `!x` and `not x` are `!` with a receiver (`not()` has the
//!   empty `begin` as receiver). `super`/`zsuper` = `SuperNode`/
//!   `ForwardingSuperNode` without a literal block. `MatchWriteNode` is
//!   `match_with_lvasgn`, not a call.
//! * Literals (`Node::LITERALS`): `true`/`false` (boolean), `nil`, strings,
//!   `__FILE__` (`str`), `__LINE__` (`int`), xstrings, numbers, symbols,
//!   arrays, hashes (`KeywordHashNode` too), regexps, ranges.

use super::mixins::allowed_methods::AllowedMethods;
use super::util::{offense, operator_method};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{DefNode, IfNode, Node, ReturnNode, StatementsNode, Visit};

pub const COP_NAME: &str = "Naming/PredicateMethod";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PredicateMethod),
    notes: "0 diffs: spec corpus (508), 5 repos with own and default config (2512), default repos with \
            Mode aggressive, AllowedMethods [] and a custom list, AllowedPatterns strings, AllowBangMethods true; an edge-case \
            file (returns, elsif/unless/case/in branches, while_post, super/zsuper, not(), literals) \
            under conservative, aggressive and AllowBangMethods/WaywardPredicates/AllowedPatterns \
            variants; default repos with WaywardPredicates [], a custom list, a combined Mode aggressive/regexp \
            AllowedPatterns variant, and symbol Mode with IgnoredMethods and scalar WaywardPredicates. \
            Non-string Mode goes to the bridge",
};

const MSG_PREDICATE: &str = "Predicate method names should end with `?`.";
const MSG_NON_PREDICATE: &str = "Non-predicate method names should not end with `?`.";

const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

pub struct PredicateMethod;

pub struct Cfg {
    allowed: AllowedMethods,
    conservative: bool,
    allow_bang_methods: bool,
    wayward_predicates: Vec<String>,
    /// parser_whitequark: a spaced sign folds into the numeric literal
    /// below any postfix calls (`- 1` is `(int -1)`, `- 1.abs` is `(send
    /// (int -1) :abs)`), where Prism has a `-@`/`+@` call around the operand
    /// (`util::signed_numeric_operand`).
    whitequark: bool,
}

impl super::NativeCop for PredicateMethod {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allowed = AllowedMethods::from_config(cop_config)?;
        // `cop_config.fetch('Mode', :conservative).to_sym`: anything but a
        // string or symbol raises upstream.
        let conservative = match cop_config.get("Mode") {
            None => true,
            Some(Value::Str(s) | Value::Sym(s)) => s == "conservative",
            Some(other) => return Err(format!("Mode: {}", other.inspect())),
        };
        let allow_bang_methods = cop_config
            .get("AllowBangMethods")
            .is_some_and(Value::truthy);
        // `Array(...).include?(name.to_s)`: only strings can match.
        let wayward_predicates = cop_config
            .get("WaywardPredicates")
            .map(Value::to_array)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|v| match v {
                Value::Str(s) => Some(s),
                _ => None,
            })
            .collect();
        Ok(Box::new(Cfg {
            allowed,
            conservative,
            allow_bang_methods,
            wayward_predicates,
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'c> {
    cfg: &'c Cfg,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}

/// A Parser node as the cop sees it.
enum PNode<'pr> {
    /// `s(:nil)`, made by the cop.
    Nil,
    /// `s(:array)`, made by the cop.
    Array,
    /// A Parser `begin` and its children.
    Begin(Vec<Node<'pr>>),
    /// A Prism node that is a Parser node of its own.
    Node(Node<'pr>),
}

/// A processed return value.
enum Kind {
    Boolean,
    /// A literal other than `true`/`false` (`nil` included).
    Literal,
    Call {
        name: Vec<u8>,
        receiver: bool,
    },
    /// `super` / `zsuper`.
    Super,
    Other,
}

/// The Parser node a Prism node stands for (a `ParenthesesNode` is a
/// `begin`).
fn pnode(node: Node<'_>) -> PNode<'_> {
    if let Some(p) = node.as_parentheses_node() {
        let children = match p.body() {
            None => vec![],
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![b],
            },
        };
        return PNode::Begin(children);
    }
    PNode::Node(node)
}

/// The Parser node of a statement list (`nil` when empty).
fn pnode_stmts(stmts: Option<StatementsNode<'_>>) -> Option<PNode<'_>> {
    let body: Vec<Node<'_>> = stmts.map(|s| s.body().iter().collect())?;
    match body.len() {
        0 => None,
        1 => Some(pnode(body.into_iter().next().unwrap())),
        _ => Some(PNode::Begin(body)),
    }
}

/// The Parser node of a def body.
fn pnode_body(body: Node<'_>) -> Option<PNode<'_>> {
    match body.as_statements_node() {
        Some(s) => pnode_stmts(Some(s)),
        None => Some(pnode(body)),
    }
}

fn as_return<'pr>(p: &PNode<'pr>) -> Option<ReturnNode<'pr>> {
    match p {
        PNode::Node(n) => n.as_return_node(),
        _ => None,
    }
}

/// `extract_return_value` on a `return`.
fn return_value<'pr>(ret: &ReturnNode<'pr>) -> PNode<'pr> {
    let mut args: Vec<Node<'pr>> = ret
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    // `WrappedArguments#arguments`: a `begin` first child stands for its
    // children, and the other children are dropped.
    if args
        .first()
        .is_some_and(|a| a.as_parentheses_node().is_some())
        && let PNode::Begin(children) = pnode(args.swap_remove(0))
    {
        args = children;
    }
    match args.len() {
        0 => PNode::Nil,
        1 => pnode(args.into_iter().next().unwrap()),
        _ => PNode::Array,
    }
}

/// `extract_return_value`.
fn extract_return_value(p: PNode<'_>) -> PNode<'_> {
    match as_return(&p) {
        Some(r) => return_value(&r),
        None => p,
    }
}

/// `last_value`.
fn last_value(p: PNode<'_>) -> PNode<'_> {
    let value = match p {
        PNode::Begin(mut children) => children.pop().map_or(PNode::Nil, pnode),
        other => other,
    };
    extract_return_value(value)
}

/// `branch ? last_value(branch) : s(:nil)`.
fn branch_value(branch: Option<PNode<'_>>) -> PNode<'_> {
    branch.map_or(PNode::Nil, last_value)
}

/// The values of `node.each_descendant(:return)`.
#[derive(Default)]
struct Returns<'pr> {
    values: Vec<PNode<'pr>>,
}

impl<'pr> Visit<'pr> for Returns<'pr> {
    fn visit_return_node(&mut self, node: &ReturnNode<'pr>) {
        self.values.push(return_value(node));
        ruby_prism::visit_return_node(self, node);
    }
}

/// rubocop-ast's `IfNode#branches` for an `if`/`elsif`/ternary.
fn if_branches<'pr>(node: &IfNode<'pr>) -> Vec<Option<PNode<'pr>>> {
    let if_branch = pnode_stmts(node.statements());
    let Some(sub) = node.subsequent() else {
        return vec![if_branch];
    };
    let mut branches = vec![if_branch];
    if let Some(elsif) = sub.as_if_node() {
        branches.extend(if_branches(&elsif));
    } else if let Some(e) = sub.as_else_node() {
        branches.push(pnode_stmts(e.statements()));
    }
    branches
}

impl Cfg {
    fn allowed(&self, node: &DefNode<'_>, name: &[u8]) -> bool {
        let name_str = String::from_utf8_lossy(name);
        name == b"initialize"
            || self.allowed.allowed_method(&name_str)
            || self.allowed.matches_allowed_pattern(&name_str)
            || (self.allow_bang_methods && name.ends_with(b"!"))
            || operator_method(name)
            || node.body().and_then(pnode_body).is_none()
    }

    /// `return_values(node.body)`.
    fn return_values<'pr>(&self, body: Node<'pr>) -> Vec<Kind> {
        let mut returns = Returns::default();
        returns.visit(&body);
        let Some(p) = pnode_body(body) else {
            return vec![];
        };
        // Upstream also adds `extract_return_value(body)` for a body that is
        // not a `begin`: that is `last_value(body)` again.
        let mut values = returns.values;
        values.push(last_value(p));
        let mut out = vec![];
        process_return_values(values, self.whitequark, &mut out);
        out
    }

    fn method_returning_boolean(&self, value: &Kind) -> bool {
        let Kind::Call { name, receiver } = value else {
            return false;
        };
        if self
            .wayward_predicates
            .iter()
            .any(|w| w.as_bytes() == name.as_slice())
        {
            return false;
        }
        COMPARISON_OPERATORS.contains(&name.as_slice())
            || name.ends_with(b"?")
            || (*receiver && name == b"!")
    }

    fn boolean_return(&self, value: &Kind) -> bool {
        matches!(value, Kind::Boolean) || self.method_returning_boolean(value)
    }

    fn acceptable(&self, values: &[Kind]) -> bool {
        self.conservative
            && values.iter().any(|v| {
                matches!(v, Kind::Super)
                    || (matches!(v, Kind::Call { .. }) && !self.method_returning_boolean(v))
            })
    }

    fn potential_non_predicate(&self, values: &[Kind]) -> bool {
        if self.conservative && values.iter().any(|v| self.boolean_return(v)) {
            return false;
        }
        values.iter().any(|v| matches!(v, Kind::Literal))
    }

    fn all_return_values_boolean(&self, values: &[Kind]) -> bool {
        let mut rest = values
            .iter()
            .filter(|v| !matches!(v, Kind::Super))
            .peekable();
        rest.peek().is_some() && rest.all(|v| self.boolean_return(v))
    }
}

/// `process_return_values`, flattened into the kinds the cop asks about.
fn process_return_values(values: Vec<PNode<'_>>, whitequark: bool, out: &mut Vec<Kind>) {
    for value in values {
        let node = match value {
            PNode::Nil | PNode::Array => {
                out.push(Kind::Literal);
                continue;
            }
            PNode::Begin(_) => {
                out.push(Kind::Other);
                continue;
            }
            PNode::Node(n) => n,
        };
        if let Some(branches) = conditional_branches(&node) {
            process_return_values(branches, whitequark, out);
        } else if node.as_and_node().is_some() || node.as_or_node().is_some() {
            let mut clauses = vec![];
            and_or_clauses(node, &mut clauses);
            process_return_values(clauses, whitequark, out);
        } else {
            out.push(classify(&node, whitequark));
        }
    }
}

/// `extract_conditional_branches` when the node is `conditional?`.
fn conditional_branches<'pr>(node: &Node<'pr>) -> Option<Vec<PNode<'pr>>> {
    if let Some(w) = node.as_while_node() {
        if w.is_begin_modifier() {
            return None;
        }
        return Some(vec![branch_value(pnode_stmts(w.statements()))]);
    }
    if let Some(u) = node.as_until_node() {
        if u.is_begin_modifier() {
            return None;
        }
        return Some(vec![branch_value(pnode_stmts(u.statements()))]);
    }
    if let Some(i) = node.as_if_node() {
        // The outermost node's else-branch: the `elsif` node, or the else
        // body; a ternary always has one.
        let else_branch_nil = match i.subsequent() {
            None => true,
            Some(sub) => match sub.as_else_node() {
                Some(e) => pnode_stmts(e.statements()).is_none(),
                None => false,
            },
        };
        let mut branches: Vec<PNode<'pr>> = if_branches(&i).into_iter().map(branch_value).collect();
        if else_branch_nil {
            branches.push(PNode::Nil);
        }
        return Some(branches);
    }
    if let Some(u) = node.as_unless_node() {
        let mut branches = vec![branch_value(pnode_stmts(u.statements()))];
        let else_branch = u.else_clause().and_then(|e| pnode_stmts(e.statements()));
        let else_nil = else_branch.is_none();
        if u.else_clause().is_some() {
            branches.push(branch_value(else_branch));
        }
        if else_nil {
            branches.push(PNode::Nil);
        }
        return Some(branches);
    }
    if let Some(c) = node.as_case_node() {
        let mut branches: Vec<PNode<'pr>> = c
            .conditions()
            .iter()
            .map(|w| branch_value(w.as_when_node().and_then(|w| pnode_stmts(w.statements()))))
            .collect();
        let else_branch = c.else_clause().and_then(|e| pnode_stmts(e.statements()));
        let else_nil = else_branch.is_none();
        if c.else_clause().is_some() {
            branches.push(branch_value(else_branch));
        }
        if else_nil {
            branches.push(PNode::Nil);
        }
        return Some(branches);
    }
    if let Some(c) = node.as_case_match_node() {
        // An empty `else` is `empty_else` (truthy), whose branch is nil;
        // either way the values hold a `nil`.
        let mut branches: Vec<PNode<'pr>> = c
            .conditions()
            .iter()
            .map(|w| branch_value(w.as_in_node().and_then(|w| pnode_stmts(w.statements()))))
            .collect();
        let else_branch = c.else_clause().and_then(|e| pnode_stmts(e.statements()));
        branches.push(branch_value(else_branch));
        return Some(branches);
    }
    None
}

/// `extract_and_or_clauses`.
fn and_or_clauses<'pr>(node: Node<'pr>, out: &mut Vec<PNode<'pr>>) {
    if let Some(a) = node.as_and_node() {
        and_or_clauses(a.left(), out);
        and_or_clauses(a.right(), out);
    } else if let Some(o) = node.as_or_node() {
        and_or_clauses(o.left(), out);
        and_or_clauses(o.right(), out);
    } else {
        out.push(pnode(node));
    }
}

fn classify(node: &Node<'_>, whitequark: bool) -> Kind {
    if whitequark
        && let Some((operand, _)) = node
            .as_call_node()
            .and_then(|c| super::util::signed_numeric_operand(&c))
    {
        return classify(&operand, whitequark);
    }
    match node {
        Node::TrueNode { .. } | Node::FalseNode { .. } => Kind::Boolean,
        Node::NilNode { .. }
        | Node::StringNode { .. }
        | Node::InterpolatedStringNode { .. }
        | Node::XStringNode { .. }
        | Node::InterpolatedXStringNode { .. }
        | Node::SourceFileNode { .. }
        | Node::SourceLineNode { .. }
        | Node::IntegerNode { .. }
        | Node::FloatNode { .. }
        | Node::RationalNode { .. }
        | Node::ImaginaryNode { .. }
        | Node::SymbolNode { .. }
        | Node::InterpolatedSymbolNode { .. }
        | Node::ArrayNode { .. }
        | Node::HashNode { .. }
        | Node::KeywordHashNode { .. }
        | Node::RegularExpressionNode { .. }
        | Node::InterpolatedRegularExpressionNode { .. }
        | Node::RangeNode { .. } => Kind::Literal,
        Node::CallNode { .. } => {
            let call = node.as_call_node().unwrap();
            if call.block().is_some_and(|b| b.as_block_node().is_some()) {
                return Kind::Other;
            }
            Kind::Call {
                name: call.name().as_slice().to_vec(),
                receiver: call.receiver().is_some(),
            }
        }
        Node::SuperNode { .. } => {
            let sup = node.as_super_node().unwrap();
            if sup.block().is_some_and(|b| b.as_block_node().is_some()) {
                Kind::Other
            } else {
                Kind::Super
            }
        }
        Node::ForwardingSuperNode { .. } => {
            if node.as_forwarding_super_node().unwrap().block().is_some() {
                Kind::Other
            } else {
                Kind::Super
            }
        }
        _ => Kind::Other,
    }
}

impl Walker<'_> {
    fn on_def(&mut self, node: &DefNode<'_>) {
        let cfg = self.cfg;
        let name = node.name();
        let name = name.as_slice();
        if cfg.allowed(node, name) {
            return;
        }
        let Some(body) = node.body() else {
            return;
        };
        let values = cfg.return_values(body);
        if cfg.acceptable(&values) {
            return;
        }
        let predicate = name.ends_with(b"?");
        let message = if predicate && cfg.potential_non_predicate(&values) {
            MSG_NON_PREDICATE
        } else if !predicate && cfg.all_return_values_boolean(&values) {
            MSG_PREDICATE
        } else {
            return;
        };
        let loc = node.name_loc();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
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
            message.to_string(),
            begin,
            end,
            None,
        ));
    }
}
