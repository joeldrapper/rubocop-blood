//! `Style/IfWithSemicolon`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3, with `OnNormalIfUnless`) checks every keyword
//! `if`/`unless` (not a modifier, not a ternary) whose `loc.begin` is a `;`,
//! unless its Parser parent is an `if` (which also skips every `elsif`) or
//! it lies inside an `if` it already reported (`ignore_node` runs whether or
//! not the offense's lines are disabled). The Parser-vs-Prism mapping:
//!
//! * `loc.begin` depends on the parser engine. The Parser gem takes the
//!   `then` rule's token: a `then` keyword when there is one, otherwise the
//!   `;` or newline ending the condition (only blanks and `\`-newline line
//!   continuations may come between). Prism's translator
//!   (`parser_prism`) takes `then`, or `srange_semicolon`: a `;` after
//!   nothing but `\s` (newlines included) between the predicate and the
//!   body / `else` / `end`.
//! * Branches: a Prism `StatementsNode` with one statement is that
//!   statement; with several it is a Parser `begin` (so is a
//!   `ParenthesesNode`). `if_branch`/`else_branch` are the textual body and
//!   `else` part for `unless` too; an `elsif` is the `else_branch`.
//! * A call with a literal block, a lambda and `super`/`zsuper` with a
//!   block are `any_block`; only a `CallNode` without a literal block is a
//!   `send`/`csend` (`call_type?`), and `setter_method?`/`assignment?` on
//!   it is Prism's `equal_loc`. Parser's arguments include a `&blk`.
//! * The Parser parent of the `if` (for `if_type?` and `operand_of_parent?`)
//!   is found from the Prism parent: `IfNode`/`UnlessNode` (not a
//!   `case`/`in` guard) through a one-statement body or `else`, `AndNode`/
//!   `OrNode`, or a call (the `CallNode` of its receiver or arguments, the
//!   receiver of `a.b += 1`/`a[i] += 1`/`a.b, c = 1` targets; not an `=~`
//!   on a static regexp literal, which is Parser's `match_with_lvasgn`
//!   with or without named captures: also not a `send` for `call_type?`).
//! * Sources are the buffer's (`SourceFile::exact_text`: UTF-8, CRLF as
//!   LF, a binary source's bytes kept, back to bytes via `text_bytes`).

use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Location, Node, StatementsNode};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/IfWithSemicolon";

const MSG_IF_ELSE: &str = "Do not use `%k %e;` - use `if/else` instead.";
const MSG_NEWLINE: &str = "Do not use `%k %e;` - use a newline instead.";
const MSG_TERNARY: &str = "Do not use `%k %e;` - use a ternary operator instead.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IfWithSemicolon),
    notes: "0 diffs incl. -a/-A (alone and with all default cops): spec corpus (68), spec suite (223), 10 repo configs, adversarial (unless/then/elsif chains, nesting, paren-needing values, match_with_lvasgn, heredocs, comments, CRLF, Shift_JIS/Latin-1/EUC-JP/binary) on whitequark 2.7/3.3/3.4 and prism 3.3/3.4",
};

pub struct IfWithSemicolon;

impl super::NativeCop for IfWithSemicolon {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity`, `AutoCorrect` and
        // `Safe`/`SafeAutoCorrect` are applied by the runner.
        let engine = config.parser_engine();
        let prism = match engine.as_str() {
            "parser_prism" => true,
            "parser_whitequark" => false,
            _ => return Err(format!("unsupported ParserEngine {engine}")),
        };
        let legacy_regexp = !prism && config.target_ruby_version() < 3.3;
        Ok(Box::new(Configured {
            prism,
            legacy_regexp,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// `ParserEngine: parser_prism` (Prism's Parser translator).
    prism: bool,
    /// The Parser gem below Ruby 3.3: a regexp interpolating only plain
    /// strings is static (`match_with_lvasgn`).
    legacy_regexp: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self.prism, self.legacy_regexp)
    }
}

/// Runs the cop over one parsed file; `prism` selects the `parser_prism`
/// engine's `loc.begin`, `legacy_regexp` the Parser gem's static regexps
/// below Ruby 3.3.
pub fn check<'pr>(
    src: &SourceFile,
    nodes: &super::nodes::NodeIndex<'pr>,
    prism: bool,
    legacy_regexp: bool,
) -> Vec<Offense> {
    let mut c = Checker {
        src,
        prism,
        legacy_regexp,
        parents: HashMap::new(),
        guards: HashSet::new(),
        ignored: vec![],
        offenses: vec![],
        _p: std::marker::PhantomData,
    };
    for id in nodes.ids_of_any(&[
        super::nodes::Kind::IfNode,
        super::nodes::Kind::UnlessNode,
        super::nodes::Kind::InNode,
        super::nodes::Kind::AndNode,
        super::nodes::Kind::OrNode,
        super::nodes::Kind::CallNode,
        super::nodes::Kind::CallOperatorWriteNode,
        super::nodes::Kind::CallOrWriteNode,
        super::nodes::Kind::CallAndWriteNode,
        super::nodes::Kind::IndexOperatorWriteNode,
        super::nodes::Kind::IndexOrWriteNode,
        super::nodes::Kind::IndexAndWriteNode,
        super::nodes::Kind::CallTargetNode,
        super::nodes::Kind::IndexTargetNode,
    ]) {
        let n = nodes.node(id);
        if let Some(n) = n.as_if_node() {
            c.visit_if_node(&n);
        } else if let Some(n) = n.as_unless_node() {
            c.visit_unless_node(&n);
        } else if let Some(n) = n.as_in_node() {
            c.visit_in_node(&n);
        } else if let Some(n) = n.as_and_node() {
            c.visit_and_node(&n);
        } else if let Some(n) = n.as_or_node() {
            c.visit_or_node(&n);
        } else if let Some(n) = n.as_call_node() {
            c.visit_call_node(&n);
        } else if let Some(n) = n.as_call_operator_write_node() {
            c.visit_call_operator_write_node(&n);
        } else if let Some(n) = n.as_call_or_write_node() {
            c.visit_call_or_write_node(&n);
        } else if let Some(n) = n.as_call_and_write_node() {
            c.visit_call_and_write_node(&n);
        } else if let Some(n) = n.as_index_operator_write_node() {
            c.visit_index_operator_write_node(&n);
        } else if let Some(n) = n.as_index_or_write_node() {
            c.visit_index_or_write_node(&n);
        } else if let Some(n) = n.as_index_and_write_node() {
            c.visit_index_and_write_node(&n);
        } else if let Some(n) = n.as_call_target_node() {
            c.visit_call_target_node(&n);
        } else if let Some(n) = n.as_index_target_node() {
            c.visit_index_target_node(&n);
        }
    }
    c.offenses
}

// ---------------------------------------------------------------------------
// Prism helpers

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn loc(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn is_if_like(n: &Node<'_>) -> bool {
    matches!(n, Node::IfNode { .. } | Node::UnlessNode { .. })
}

/// The key of an `if`/`unless` node in [`Checker::parents`].
fn key(n: &Node<'_>) -> (usize, usize, bool) {
    let (b, e) = range(n);
    (b, e, matches!(n, Node::UnlessNode { .. }))
}

/// A Parser node as the cop sees it: a Prism node, or a `begin` of several
/// statements (its source range).
enum PNode<'pr> {
    N(Node<'pr>),
    Begin(usize, usize),
}

impl PNode<'_> {
    fn range(&self) -> (usize, usize) {
        match self {
            PNode::N(n) => range(n),
            PNode::Begin(b, e) => (*b, *e),
        }
    }
}

/// The Parser branch a body becomes: `nil`, its one statement, or a `begin`.
fn branch<'pr>(s: Option<StatementsNode<'pr>>) -> Option<PNode<'pr>> {
    let body = s?.body();
    let first = body.iter().next()?;
    if body.len() == 1 {
        return Some(PNode::N(first));
    }
    let last = body.iter().last()?;
    Some(PNode::Begin(range(&first).0, range(&last).1))
}

/// A Parser `if` node (`IfNode`/`UnlessNode`: keyword, `elsif`, modifier or
/// ternary), with rubocop-ast's normalized branches.
struct IfView<'pr> {
    ternary: bool,
    unless: bool,
    predicate: Node<'pr>,
    if_branch: Option<PNode<'pr>>,
    else_branch: Option<PNode<'pr>>,
    /// `else?` (`loc.else`: an `else` or `elsif` keyword).
    has_else: bool,
}

fn if_view<'pr>(n: &Node<'pr>) -> Option<IfView<'pr>> {
    if let Some(i) = n.as_if_node() {
        let (else_branch, has_else) = match i.subsequent() {
            None => (None, false),
            Some(s) => match s.as_else_node() {
                Some(e) => (branch(e.statements()), true),
                None => (Some(PNode::N(s)), true),
            },
        };
        return Some(IfView {
            ternary: i.if_keyword_loc().is_none(),
            unless: false,
            predicate: i.predicate(),
            if_branch: branch(i.statements()),
            else_branch,
            has_else,
        });
    }
    let u = n.as_unless_node()?;
    Some(IfView {
        ternary: false,
        unless: true,
        predicate: u.predicate(),
        if_branch: branch(u.statements()),
        else_branch: u.else_clause().and_then(|e| branch(e.statements())),
        has_else: u.else_clause().is_some(),
    })
}

fn is_elsif(n: &Node<'_>) -> bool {
    n.as_if_node()
        .and_then(|i| i.if_keyword_loc())
        .is_some_and(|k| k.as_slice() == b"elsif")
}

fn pnode_if_type(p: &PNode<'_>) -> bool {
    matches!(p, PNode::N(n) if is_if_like(n))
}

fn pnode_begin_type(p: &PNode<'_>) -> bool {
    match p {
        PNode::Begin(..) => true,
        PNode::N(n) => n.as_parentheses_node().is_some(),
    }
}

/// Calls `f` on each of `IfNode#branches.compact`.
fn each_branch<'pr>(v: &IfView<'pr>, f: &mut dyn FnMut(&PNode<'pr>)) {
    if let Some(b) = &v.if_branch {
        f(b);
    }
    if !v.ternary && !v.has_else {
        return;
    }
    match &v.else_branch {
        // `elsif_conditional?`
        Some(PNode::N(e)) if !v.ternary && is_elsif(e) => {
            if let Some(ev) = if_view(e) {
                each_branch(&ev, f);
            }
        }
        Some(b) => f(b),
        None => {}
    }
}

/// A `send`/`csend` node: a call without a literal block that is not a
/// `match_with_lvasgn`.
fn call_type<'pr>(n: &Node<'pr>, legacy: bool) -> Option<CallNode<'pr>> {
    let c = n.as_call_node()?;
    if matches!(c.block(), Some(Node::BlockNode { .. })) || match_with_lvasgn(&c, legacy) {
        return None;
    }
    Some(c)
}

/// Parser's `match_op`: `recv =~ arg` with a static regexp literal receiver
/// (named captures or not) is a `match_with_lvasgn`, not a `send`. An
/// interpolation of plain strings is static only for the Parser gem below
/// Ruby 3.3 (`legacy`).
fn match_with_lvasgn(c: &CallNode<'_>, legacy: bool) -> bool {
    c.name().as_slice() == b"=~"
        && c.call_operator_loc().is_none()
        && c.receiver()
            .is_some_and(|r| super::util::static_regexp(&r, legacy))
}

/// A `send` node (not `&.`).
fn send_type<'pr>(n: &Node<'pr>, legacy: bool) -> Option<CallNode<'pr>> {
    call_type(n, legacy).filter(|c| !c.is_safe_navigation())
}

/// `any_block_type?`.
fn any_block_type(n: &Node<'_>) -> bool {
    match n {
        Node::CallNode { .. } => matches!(
            n.as_call_node().and_then(|c| c.block()),
            Some(Node::BlockNode { .. })
        ),
        Node::SuperNode { .. } => matches!(
            n.as_super_node().and_then(|c| c.block()),
            Some(Node::BlockNode { .. })
        ),
        Node::ForwardingSuperNode { .. } => n
            .as_forwarding_super_node()
            .is_some_and(|s| s.block().is_some()),
        Node::LambdaNode { .. } => true,
        _ => false,
    }
}

/// Parser's argument count: Prism's arguments plus a `&blk`.
fn has_parser_args(c: &CallNode<'_>) -> bool {
    super::util::has_parser_args(c)
}

/// `first_argument` (Parser's, a `&blk` coming last).
fn first_argument<'pr>(c: &CallNode<'pr>) -> Option<Node<'pr>> {
    if let Some(a) = c.arguments()
        && let Some(f) = a.arguments().iter().next()
    {
        return Some(f);
    }
    c.block().filter(|b| b.as_block_argument_node().is_some())
}

fn name_is(c: &CallNode<'_>, name: &[u8]) -> bool {
    c.name().as_slice() == name
}

fn message_is(c: &CallNode<'_>, text: &[u8]) -> bool {
    c.message_loc().is_some_and(|m| m.as_slice() == text)
}

/// `prefix_not?`: `not foo`.
fn prefix_not(c: &CallNode<'_>) -> bool {
    c.receiver().is_some() && name_is(c, b"!") && message_is(c, b"not")
}

/// `prefix_bang?`: `!foo`.
fn prefix_bang(c: &CallNode<'_>) -> bool {
    c.receiver().is_some() && name_is(c, b"!") && message_is(c, b"!")
}

/// `parenthesized?` (`loc.end` is `)`).
fn call_parenthesized(c: &CallNode<'_>) -> bool {
    c.closing_loc().is_some_and(|l| l.as_slice() == b")")
}

const ARITHMETIC_OPERATORS: &[&[u8]] = &[b"+", b"-", b"*", b"/", b"%", b"**"];

/// `require_argument_parentheses?`.
fn require_argument_parentheses(n: &Node<'_>, legacy: bool) -> bool {
    match call_type(n, legacy) {
        Some(c) => call_requires_parentheses(&c),
        None => false,
    }
}

/// `require_argument_parentheses?` of a `send`/`csend` (a call's send part,
/// its literal block left out).
fn call_requires_parentheses(c: &CallNode<'_>) -> bool {
    let name = c.name();
    let name = name.as_slice();
    if ARITHMETIC_OPERATORS.contains(&name) || c.equal_loc().is_some() {
        return false;
    }
    !call_parenthesized(c) && has_parser_args(c) && name != b"[]" && name != b"[]="
}

/// `assignment?`: the `ASSIGNMENTS` types, or a setter `send`/`csend`.
fn assignment(n: &Node<'_>, legacy: bool) -> bool {
    if let Some(c) = call_type(n, legacy) {
        return c.equal_loc().is_some();
    }
    write_value(n).is_some()
}

/// The value of an `ASSIGNMENTS` node (`expression`).
fn write_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value_of {
        ($($as:ident),* $(,)?) => {
            $(if let Some(w) = n.$as() { return Some(w.value()); })*
        };
    }
    value_of!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_multi_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_call_operator_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
        as_index_operator_write_node,
        as_index_or_write_node,
        as_index_and_write_node,
    );
    None
}

/// `lower_precedence_than_ternary?`.
fn lower_precedence_than_ternary(n: &Node<'_>, legacy: bool) -> bool {
    if matches!(
        n,
        Node::AndNode { .. }
            | Node::OrNode { .. }
            | Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::RescueModifierNode { .. }
            | Node::MatchPredicateNode { .. }
            | Node::MatchRequiredNode { .. }
            | Node::WhileNode { .. }
            | Node::UntilNode { .. }
    ) {
        return true;
    }
    if let Some(c) = send_type(n, legacy)
        && (prefix_not(&c) || prefix_bang_on_command(&c, legacy))
    {
        return true;
    }
    if command_assignment(n, legacy) {
        return true;
    }
    keyword_command(n)
}

/// `prefix_bang_on_command?`.
fn prefix_bang_on_command(c: &CallNode<'_>, legacy: bool) -> bool {
    if !prefix_bang(c) {
        return false;
    }
    let Some(receiver) = c.receiver() else {
        return false;
    };
    require_argument_parentheses(&receiver, legacy)
        || lower_precedence_than_ternary(&receiver, legacy)
}

/// `command_assignment?`.
fn command_assignment(n: &Node<'_>, legacy: bool) -> bool {
    if !assignment(n, legacy) {
        return false;
    }
    let value = match call_type(n, legacy) {
        // `last_argument` (a setter has no `&blk`).
        Some(c) => c.arguments().and_then(|a| a.arguments().iter().last()),
        None => write_value(n),
    };
    let Some(mut value) = value else {
        return false;
    };
    if let Some(a) = value.as_array_node()
        && a.opening_loc().is_none()
    {
        return true;
    }
    if let Some(r) = value.as_rescue_modifier_node() {
        value = r.expression();
    }
    command_value(&value, legacy)
}

/// `command_value?`.
fn command_value(n: &Node<'_>, legacy: bool) -> bool {
    // `node = node.send_node if node.any_block_type?`
    if any_block_type(n) {
        if let Some(c) = n.as_call_node() {
            // The send part: no setter, not `defined?`/`yield`/`super`.
            return !binary_operator_call(&c) && call_requires_parentheses(&c);
        }
        if let Some(s) = n.as_super_node() {
            // `super` with arguments (a literal block leaves no `&blk`).
            return s.lparen_loc().is_none() && s.arguments().is_some();
        }
        // `zsuper`, `lambda`.
        return false;
    }
    if command_assignment(n, legacy) {
        return true;
    }
    if n.as_defined_node().is_some() {
        return false;
    }
    if keyword_command(n) {
        return true;
    }
    if let Some(c) = call_type(n, legacy)
        && binary_operator_call(&c)
    {
        return false;
    }
    require_argument_parentheses(n, legacy)
}

/// `keyword_command?`: `yield`/`super`/`defined?` with unparenthesized
/// arguments.
fn keyword_command(n: &Node<'_>) -> bool {
    if let Some(y) = n.as_yield_node() {
        return y.arguments().is_some() && y.lparen_loc().is_none();
    }
    if let Some(s) = n.as_super_node() {
        let block_pass = match s.block() {
            Some(Node::BlockNode { .. }) => return false,
            Some(_) => true,
            None => false,
        };
        return (s.arguments().is_some() || block_pass) && s.lparen_loc().is_none();
    }
    if let Some(d) = n.as_defined_node() {
        return d.lparen_loc().is_none();
    }
    false
}

/// `binary_operator_call?` of a `send`/`csend`.
fn binary_operator_call(c: &CallNode<'_>) -> bool {
    let Some(selector) = c.message_loc() else {
        return false;
    };
    super::util::operator_method(c.name().as_slice())
        && c.location().start() != selector.start()
        && c.call_operator_loc().is_none()
}

/// How the Parser parent of an `if` sees it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Parent {
    /// An `if` node.
    If,
    /// `and`/`or`.
    OperatorKeyword,
    /// A `send`/`csend` with the `if` as receiver or argument.
    Call {
        receiver: bool,
        prefix_not: bool,
        /// `operator_method? && !method?(:[]) && !method?(:[]=)`.
        operator: bool,
    },
}

impl Parent {
    fn call(c: &CallNode<'_>, receiver: bool) -> Parent {
        let name = c.name();
        let name = name.as_slice();
        Parent::Call {
            receiver,
            prefix_not: prefix_not(c),
            operator: super::util::operator_method(name) && name != b"[]" && name != b"[]=",
        }
    }
}

struct Checker<'a, 'pr> {
    src: &'a SourceFile,
    prism: bool,
    legacy_regexp: bool,
    /// The Parser parents of `if`/`unless` nodes that have one of interest.
    parents: HashMap<(usize, usize, bool), Parent>,
    /// `case`/`in` guards (Parser's `if_guard`/`unless_guard`).
    guards: HashSet<(usize, usize, bool)>,
    /// `ignore_node`: the ranges of reported `if`s.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
    _p: std::marker::PhantomData<&'pr ()>,
}

impl<'a, 'pr> Checker<'a, 'pr> {
    /// `Range#source` (exact: a binary source's bytes spelled).
    fn text(&self, r: (usize, usize)) -> String {
        self.src.exact_text(r.0, r.1)
    }

    fn mark(&mut self, n: &Node<'pr>, parent: Parent) {
        if is_if_like(n) {
            self.parents.insert(key(n), parent);
        }
    }

    fn mark_body(&mut self, s: Option<StatementsNode<'pr>>, parent: Parent) {
        if let Some(PNode::N(n)) = branch(s) {
            self.mark(&n, parent);
        }
    }

    /// The `if` branch's (or `unless`'s) children whose Parser parent it is.
    fn mark_if_children(&mut self, n: &Node<'pr>) {
        if self.guards.contains(&key(n)) {
            return;
        }
        if let Some(i) = n.as_if_node() {
            self.mark(&i.predicate(), Parent::If);
            self.mark_body(i.statements(), Parent::If);
            if let Some(s) = i.subsequent() {
                match s.as_else_node() {
                    Some(e) => self.mark_body(e.statements(), Parent::If),
                    None => self.mark(&s, Parent::If),
                }
            }
        } else if let Some(u) = n.as_unless_node() {
            self.mark(&u.predicate(), Parent::If);
            self.mark_body(u.statements(), Parent::If);
            if let Some(e) = u.else_clause() {
                self.mark_body(e.statements(), Parent::If);
            }
        }
    }

    /// `loc.begin` when it is a `;`: its offset.
    fn semicolon_begin(&self, then: Option<Location<'pr>>, predicate: &Node<'pr>) -> Option<usize> {
        if then.is_some() {
            return None;
        }
        let raw = &self.src.raw;
        let mut i = range(predicate).1;
        if self.prism {
            // `srange_semicolon`: `\A\s*;`.
            while i < raw.len() && super::util::is_space(raw[i]) {
                i += 1;
            }
        } else {
            loop {
                match raw.get(i) {
                    Some(b' ' | b'\t' | 0x0b | 0x0c | b'\r') if raw.get(i + 1) != Some(&b'\n') => {
                        i += 1
                    }
                    Some(b'\\') if raw.get(i + 1) == Some(&b'\n') => i += 2,
                    Some(b'\\')
                        if raw.get(i + 1) == Some(&b'\r') && raw.get(i + 2) == Some(&b'\n') =>
                    {
                        i += 3
                    }
                    _ => break,
                }
            }
        }
        (raw.get(i) == Some(&b';')).then_some(i)
    }

    /// `on_if` / `on_normal_if_unless`.
    fn on_if(&mut self, n: &Node<'pr>) {
        let (keyword, then, end) = if let Some(i) = n.as_if_node() {
            let Some(k) = i.if_keyword_loc() else {
                return; // ternary
            };
            (k, i.then_keyword_loc(), i.end_keyword_loc())
        } else if let Some(u) = n.as_unless_node() {
            (
                u.unless_keyword_loc(),
                u.then_keyword_loc(),
                u.end_keyword_loc(),
            )
        } else {
            return;
        };
        // `modifier_form?`
        if end.is_none() && keyword.as_slice() != b"elsif" {
            return;
        }
        let parent = self.parents.get(&key(n)).copied();
        if parent == Some(Parent::If) {
            return;
        }
        let (b, e) = range(n);
        if self.ignored.iter().any(|&(ib, ie)| ib <= b && e <= ie) {
            return;
        }
        let Some(view) = if_view(n) else {
            return;
        };
        let Some(semi) = self.semicolon_begin(then, &view.predicate) else {
            return;
        };

        let (mut begin, mut return_with_argument, mut masgn_or_block) = (false, false, false);
        each_branch(&view, &mut |p| {
            begin |= pnode_begin_type(p);
            if let PNode::N(n) = p {
                return_with_argument |= n.as_return_node().is_some_and(|r| r.arguments().is_some());
                masgn_or_block |= n.as_multi_write_node().is_some() || any_block_type(n);
            }
        });
        let require_newline = begin || return_with_argument;

        let template = if require_newline {
            MSG_NEWLINE
        } else if view
            .else_branch
            .as_ref()
            .is_some_and(|e| pnode_if_type(e) || pnode_begin_type(e))
            || masgn_or_block
        {
            MSG_IF_ELSE
        } else {
            MSG_TERNARY
        };
        let keyword = String::from_utf8_lossy(keyword.as_slice()).into_owned();
        let message = template
            .replace("%k", &keyword)
            .replace("%e", &self.text(range(&view.predicate)));
        let message_state = self.src.formatted_state(&message);

        let edit = if require_newline || masgn_or_block {
            Edit {
                begin: semi,
                end: semi + 1,
                replacement: b"\n".to_vec(),
                replacement_json: None,
            }
        } else {
            Edit {
                begin: b,
                end: e,
                replacement: self.src.text_bytes(&self.replacement(&view, parent)),
                replacement_json: None,
            }
        };
        self.offenses.push(
            offense(
                COP_NAME,
                Severity::Convention,
                message,
                b,
                e,
                Some(vec![edit]),
            )
            .with_message_state(message_state),
        );
        self.ignored.push((b, e));
    }

    /// `replacement`.
    fn replacement(&self, v: &IfView<'pr>, parent: Option<Parent>) -> String {
        if v.else_branch.as_ref().is_some_and(pnode_if_type) {
            return self.correct_elsif(v);
        }
        let mut then_code = match &v.if_branch {
            Some(b) => self.ternary_operand(b),
            None => "nil".to_string(),
        };
        let mut else_code = match &v.else_branch {
            Some(b) => self.ternary_operand(b),
            None => "nil".to_string(),
        };
        if v.unless {
            std::mem::swap(&mut then_code, &mut else_code);
        }
        let ternary = format!(
            "{} ? {} : {}",
            self.ternary_condition(&v.predicate),
            then_code,
            else_code
        );
        if operand_of_parent(parent) {
            format!("({ternary})")
        } else {
            ternary
        }
    }

    fn source(&self, p: &Option<PNode<'pr>>) -> String {
        p.as_ref()
            .map_or_else(String::new, |p| self.text(p.range()))
    }

    /// `correct_elsif`.
    fn correct_elsif(&self, v: &IfView<'pr>) -> String {
        let else_part = match &v.else_branch {
            Some(PNode::N(e)) => match if_view(e) {
                Some(ev) => chop(self.build_else_branch(&ev)),
                None => String::new(),
            },
            _ => String::new(),
        };
        format!(
            "if {}\n  {}\n{}\nend",
            self.text(range(&v.predicate)),
            self.source(&v.if_branch),
            else_part
        )
    }

    /// `build_else_branch`.
    fn build_else_branch(&self, second: &IfView<'pr>) -> String {
        let mut result = format!(
            "elsif {}\n  {}\n",
            self.text(range(&second.predicate)),
            self.source(&second.if_branch)
        );
        if let Some(eb) = &second.else_branch {
            match eb {
                PNode::N(e) if is_if_like(e) => {
                    if let Some(ev) = if_view(e) {
                        result += &self.build_else_branch(&ev);
                    }
                }
                _ => {
                    result += &format!("else\n  {}\n", self.text(eb.range()));
                }
            }
        }
        result
    }

    /// `ternary_condition`.
    fn ternary_condition(&self, condition: &Node<'pr>) -> String {
        if assignment(condition, self.legacy_regexp) {
            format!("({})", self.text(range(condition)))
        } else {
            self.ternary_operand_node(condition)
        }
    }

    /// `ternary_operand`.
    fn ternary_operand(&self, p: &PNode<'pr>) -> String {
        match p {
            PNode::Begin(..) => self.text(p.range()),
            PNode::N(n) => self.ternary_operand_node(n),
        }
    }

    fn ternary_operand_node(&self, n: &Node<'pr>) -> String {
        if lower_precedence_than_ternary(n, self.legacy_regexp) {
            format!("({})", self.text(range(n)))
        } else {
            self.build_expression(n)
        }
    }

    /// `build_expression`.
    fn build_expression(&self, n: &Node<'pr>) -> String {
        if !require_argument_parentheses(n, self.legacy_regexp) {
            return self.text(range(n));
        }
        let c = n.as_call_node().expect("call");
        let (b, e) = range(n);
        let (Some(selector), Some(first)) = (c.message_loc(), first_argument(&c)) else {
            return self.text((b, e));
        };
        format!(
            "{}({})",
            self.text((b, loc(&selector).1)),
            self.text((range(&first).0, e))
        )
    }
}

/// `operand_of_parent?`.
fn operand_of_parent(parent: Option<Parent>) -> bool {
    match parent {
        None | Some(Parent::If) => false,
        Some(Parent::OperatorKeyword) => true,
        Some(Parent::Call {
            receiver,
            prefix_not,
            operator,
        }) => !prefix_not && (receiver || operator),
    }
}

/// Ruby's `String#chop`.
fn chop(mut s: String) -> String {
    if s.ends_with("\r\n") {
        s.truncate(s.len() - 2);
    } else {
        s.pop();
    }
    s
}

impl<'pr> Checker<'_, 'pr> {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let n = node.as_node();
        self.on_if(&n);
        self.mark_if_children(&n);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        let n = node.as_node();
        self.on_if(&n);
        self.mark_if_children(&n);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        let p = node.pattern();
        if is_if_like(&p) {
            self.guards.insert(key(&p));
        }
    }

    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'pr>) {
        self.mark(&node.left(), Parent::OperatorKeyword);
        self.mark(&node.right(), Parent::OperatorKeyword);
    }

    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'pr>) {
        self.mark(&node.left(), Parent::OperatorKeyword);
        self.mark(&node.right(), Parent::OperatorKeyword);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // A `match_with_lvasgn` (a `MatchWriteNode`'s call, or `=~` on any
        // static regexp) is no call parent.
        if !match_with_lvasgn(node, self.legacy_regexp) {
            if let Some(r) = node.receiver() {
                self.mark(&r, Parent::call(node, true));
            }
            if let Some(a) = node.arguments() {
                let p = Parent::call(node, false);
                for arg in a.arguments().iter() {
                    self.mark(&arg, p);
                }
            }
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r, RECEIVER);
        }
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r, RECEIVER);
        }
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r, RECEIVER);
        }
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r, RECEIVER);
        }
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r, RECEIVER);
        }
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r, RECEIVER);
        }
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.mark(&node.receiver(), RECEIVER);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        self.mark(&node.receiver(), RECEIVER);
    }
}

/// The receiver of the `send` inside an `op_asgn`/`or_asgn`/`and_asgn` or an
/// `mlhs` (never `not`).
const RECEIVER: Parent = Parent::Call {
    receiver: true,
    prefix_not: false,
    operator: false,
};

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run_with(src: &str, prism: bool) -> Vec<(String, String, String)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&file.raw);
        check(
            &file,
            &crate::cops::nodes::NodeIndex::build(&parse.node()),
            prism,
            !prism,
        )
        .into_iter()
        .map(|o| {
            let e = &o.edits[0];
            let mut out = file.raw[..e.begin].to_vec();
            out.extend_from_slice(&e.replacement);
            out.extend_from_slice(&file.raw[e.end..]);
            (
                src[o.begin..o.end].to_string(),
                o.message,
                String::from_utf8(out).unwrap(),
            )
        })
        .collect()
    }

    fn run(src: &str) -> Vec<(String, String, String)> {
        run_with(src, false)
    }

    fn corrected(src: &str) -> String {
        let r = run(src);
        assert_eq!(r.len(), 1, "{src}: {:?}", r);
        r[0].2.clone()
    }

    #[test]
    fn ternary() {
        let r = run("if cond; run else dont end\n");
        assert_eq!(r[0].0, "if cond; run else dont end");
        assert_eq!(
            r[0].1,
            "Do not use `if cond;` - use a ternary operator instead."
        );
        assert_eq!(r[0].2, "cond ? run : dont\n");
        assert_eq!(
            corrected("if a = b; run else dont end\n"),
            "(a = b) ? run : dont\n"
        );
        assert_eq!(corrected("unless cond; run end\n"), "cond ? nil : run\n");
        assert_eq!(
            corrected("if cond;do_something arg end\n"),
            "cond ? do_something(arg) : nil\n"
        );
        assert_eq!(
            corrected("x = if cond; foo else bar end.baz\n"),
            "x = (cond ? foo : bar).baz\n"
        );
        assert_eq!(
            corrected("x = not(if cond; bar else baz end)\n"),
            "x = not(cond ? bar : baz)\n"
        );
        assert_eq!(
            corrected("if cond; x = foo a do end else y = bar a rescue nil end\n"),
            "cond ? (x = foo a do end) : (y = bar a rescue nil)\n"
        );
        // `=~` on a regexp literal is `match_with_lvasgn`, not a send.
        assert_eq!(corrected("if /x/ =~ a; c end\n"), "/x/ =~ a ? c : nil\n");
        assert_eq!(corrected("/x/ =~ if a; b end\n"), "/x/ =~ a ? b : nil\n");
        assert_eq!(corrected("x =~ if a; b end\n"), "x =~ (a ? b : nil)\n");
        assert_eq!(
            corrected("if !foo(a); !bar[b] else dont end\n"),
            "!foo(a) ? !bar[b] : dont\n"
        );
    }

    #[test]
    fn newline_and_elsif() {
        assert_eq!(
            corrected("if cond; run elsif cond2; run2 else dont end\n"),
            "if cond\n  run\nelsif cond2\n  run2\nelse\n  dont\nend\n"
        );
        assert_eq!(
            corrected("if cond; return value end\n"),
            "if cond\n return value end\n"
        );
        let r = run("if foo; bar, baz = qux else quux end\n");
        assert_eq!(r[0].1, "Do not use `if foo;` - use `if/else` instead.");
    }

    #[test]
    fn skips() {
        assert!(run("if a then b end\n").is_empty());
        assert!(run("if a\n b end\n").is_empty());
        assert!(run("a if b\n").is_empty());
        assert!(run("if a; if b; c end end\n").len() == 1);
        // A newline before the `;` only counts for Prism's translator.
        assert!(run("if a\n; b end\n").is_empty());
        assert_eq!(run_with("if a\n; b end\n", true).len(), 1);
        // A line continuation only for the Parser gem.
        assert_eq!(run("if a \\\n; b end\n").len(), 1);
        assert!(run_with("if a \\\n; b end\n", true).is_empty());
    }
}
