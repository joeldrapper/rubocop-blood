//! `Style/RedundantSelf`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) keeps a hash from Parser node to an array of
//! local variable names, filled while the Commissioner walks the tree in
//! pre-order. `add_scope` makes every descendant of a `def`/`defs` share one
//! new array, and every descendant of a block share the block's own array;
//! a name pushed to a node's array is visible to every `self.x` whose
//! ancestors-or-self own that array, from then on. That reduces to: a name
//! pushed to node `N` lands on the nearest strict `def` ancestor of `N`, or
//! else the outermost block ancestor, or else `N` itself, and is visible to
//! that node's subtree for the rest of the walk. Here each such owner is a
//! frame on a stack; a send is allowed when any active frame has its name.
//!
//! Parser-vs-Prism mapping:
//!
//! * A call with a literal block is `(block (send ...) args body)` in Parser:
//!   the block wraps the send, so its scope covers the receiver and
//!   arguments, and the block's `args` are visited after them. Prism nests a
//!   `BlockNode` inside the `CallNode`; the block frame is opened at the
//!   `CallNode`. Same for `LambdaNode` and `super` with a block.
//! * `lvasgn` is `LocalVariableWriteNode`, the `LocalVariable*WriteNode`
//!   operator forms, and a `LocalVariableTargetNode` outside a pattern
//!   (multiple assignment, `rescue => e`, `for e in`); inside a pattern it is
//!   a `match_var`. `MatchWriteNode` (`match_with_lvasgn`) has no `lvasgn`.
//! * Prism chains `rescue` clauses through `subsequent`; Parser's `resbody`
//!   nodes are siblings, so a clause's exception variable is scoped to it.
//! * An `IfNode`/`UnlessNode` that is an `InNode`'s pattern is Parser's
//!   `if_guard`, not an `if`, and its pattern comes before the guard.
//! * `self.a ||= 1` / `&&=` / `+=` (`Call*WriteNode`) are allowed through
//!   `allow_self`; a `CallTargetNode` is a send without `loc.operator`
//!   (so not a setter): reported in `rescue => self.e` and `for self.a in`
//!   (an upstream quirk), skipped as a multiple assignment target.
//! * Parser `numblock`/`itblock` only exist from Ruby 2.7/3.4 on; below
//!   that a Prism numbered/`it` block is a plain block with empty arguments
//!   (it matters for `it_method_in_block?`, which only looks at `block`).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    BlockParametersNode, CallNode, CallTargetNode, DefNode, ForwardingSuperNode, IfNode, InNode,
    IndexTargetNode, LambdaNode, LocalVariableAndWriteNode, LocalVariableOperatorWriteNode,
    LocalVariableOrWriteNode, LocalVariableTargetNode, LocalVariableWriteNode, Location,
    MatchPredicateNode, MatchRequiredNode, MatchWriteNode, MultiTargetNode, MultiWriteNode, Node,
    ParametersNode, PinnedExpressionNode, RescueNode, SuperNode, UnlessNode, UntilNode, Visit,
    WhileNode,
};
use std::collections::{HashMap, HashSet};
use std::mem::Discriminant;

pub const COP_NAME: &str = "Style/RedundantSelf";

const MSG: &str = "Redundant `self` detected.";

/// `Kernel.methods(false)` in the Ruby 3.3 that runs upstream.
const KERNEL_METHODS: &[&str] = &[
    "Array",
    "Complex",
    "Float",
    "Hash",
    "Integer",
    "Pathname",
    "Rational",
    "String",
    "URI",
    "__callee__",
    "__dir__",
    "__method__",
    "`",
    "abort",
    "at_exit",
    "autoload",
    "autoload?",
    "binding",
    "block_given?",
    "caller",
    "caller_locations",
    "catch",
    "eval",
    "exec",
    "exit",
    "exit!",
    "fail",
    "fork",
    "format",
    "gets",
    "global_variables",
    "iterator?",
    "lambda",
    "load",
    "local_variables",
    "loop",
    "open",
    "p",
    "print",
    "printf",
    "proc",
    "putc",
    "puts",
    "raise",
    "rand",
    "readline",
    "readlines",
    "require",
    "require_relative",
    "select",
    "set_trace_func",
    "sleep",
    "spawn",
    "sprintf",
    "srand",
    "syscall",
    "system",
    "test",
    "throw",
    "trace_var",
    "trap",
    "untrace_var",
    "warn",
];

const KEYWORDS: &[&str] = &[
    "alias",
    "and",
    "begin",
    "break",
    "case",
    "class",
    "def",
    "defined?",
    "do",
    "else",
    "elsif",
    "end",
    "ensure",
    "false",
    "for",
    "if",
    "in",
    "module",
    "next",
    "nil",
    "not",
    "or",
    "redo",
    "rescue",
    "retry",
    "return",
    "self",
    "super",
    "then",
    "true",
    "undef",
    "unless",
    "until",
    "when",
    "while",
    "yield",
    "__FILE__",
    "__LINE__",
    "__ENCODING__",
];

/// rubocop-ast's `OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&str] = &[
    "|", "^", "&", "<=>", "==", "===", "=~", ">", ">=", "<", "<=", "<<", ">>", "+", "-", "*", "/",
    "%", "**", "~", "+@", "-@", "!@", "~@", "[]", "[]=", "!", "!=", "!~", "`",
];

fn listed(list: &[&str], name: &[u8]) -> bool {
    list.iter().any(|m| m.as_bytes() == name)
}

#[derive(Debug, Clone)]
pub struct Config {
    /// Target Ruby >= 2.7: a Prism numbered-parameter block is a `numblock`.
    pub numblock: bool,
    /// Target Ruby >= 3.4: a Prism `it` block is an `itblock`.
    pub itblock: bool,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            numblock: true,
            itblock: false,
        }
    }
}

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantSelf),
    notes: "verified 2026-12-05: 0 diffs on spec corpus, 5 repos (default + src), full spec suite, -a/-A on repos + mini corpus, adversarial set (CRLF, Shift_JIS, binary, heredocs, &., numbered/it blocks) at Ruby 2.6/2.7/3.3/3.4 and parser_prism",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantSelf;

impl super::NativeCop for RedundantSelf {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner.
        let target = config.target_ruby_version();
        Ok(Box::new(Config {
            numblock: target >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(root: &Node<'_>, cfg: &Config) -> Vec<Offense> {
    let mut v = Checker {
        cfg,
        depth: 0,
        frames: vec![],
        ctx_root: None,
        pending: HashMap::new(),
        blocks: vec![],
        in_mlhs: false,
        offenses: vec![],
        seen: HashSet::new(),
    };
    v.visit(root);
    v.offenses
}

/// A node's identity: Prism nodes have no accessible pointer, but no two
/// nodes of one kind share a location.
type Key<'pr> = (usize, usize, Discriminant<Node<'pr>>);

fn key<'pr>(node: &Node<'pr>) -> Key<'pr> {
    let loc = node.location();
    (
        loc.start() as usize,
        loc.end() as usize,
        std::mem::discriminant(node),
    )
}

/// Frames that are not tied to a node's enter/leave; popped explicitly.
const MANUAL: usize = usize::MAX;

/// One of upstream's name arrays, owned by a node on the current path.
struct Frame<'pr> {
    /// Depth of the owning node (popped when it is left), or [`MANUAL`].
    depth: usize,
    names: Vec<&'pr [u8]>,
}

struct Checker<'c, 'pr> {
    cfg: &'c Config,
    /// Depth of the branch node being visited.
    depth: usize,
    frames: Vec<Frame<'pr>>,
    /// The frame names pushed at the current position land in: the nearest
    /// `def`, else the outermost block. `None` at the top level, where a
    /// node's array is its own.
    ctx_root: Option<usize>,
    /// Names pushed to a node's own array before it is visited.
    pending: HashMap<Key<'pr>, Vec<&'pr [u8]>>,
    /// Enclosing Parser blocks, innermost last: `Some(args empty without
    /// delimiters)` for a `block`, `None` for a `numblock`/`itblock`.
    blocks: Vec<Option<bool>>,
    /// Visiting the targets of a multiple assignment (`mlhs`).
    in_mlhs: bool,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

/// What `on_send` needs to know about a send with a receiver.
struct Send<'pr> {
    name: &'pr [u8],
    receiver: Node<'pr>,
    dot: Option<Location<'pr>>,
    setter: bool,
    implicit_call: bool,
    args_empty: bool,
    block_literal: bool,
}

impl<'pr> Checker<'_, 'pr> {
    /// Pushes `names` to node `target`'s array.
    fn push_names(&mut self, target: &Node<'pr>, names: &[&'pr [u8]]) {
        if names.is_empty() {
            return;
        }
        match self.ctx_root {
            Some(i) => self.frames[i].names.extend_from_slice(names),
            None => self
                .pending
                .entry(key(target))
                .or_default()
                .extend_from_slice(names),
        }
    }

    /// `add_lhs_to_local_variables_scopes(rhs, lhs)` for each name.
    fn push_to_rhs(&mut self, rhs: &Node<'pr>, names: &[&'pr [u8]]) {
        if names.is_empty() {
            return;
        }
        let args = send_arguments(rhs);
        if args.is_empty() {
            self.push_names(rhs, names);
        } else {
            for arg in &args {
                self.push_names(arg, names);
            }
        }
    }

    /// Pushes names to the current node's own array (`resbody`,
    /// `in_pattern`): returns whether a manual frame was opened.
    fn push_here(&mut self, names: Vec<&'pr [u8]>) -> bool {
        if names.is_empty() {
            return false;
        }
        match self.ctx_root {
            Some(i) => {
                self.frames[i].names.extend(names);
                false
            }
            None => {
                self.frames.push(Frame {
                    depth: MANUAL,
                    names,
                });
                true
            }
        }
    }

    fn pop_manual(&mut self, opened: bool) {
        if opened {
            let f = self.frames.pop();
            debug_assert!(f.is_some_and(|f| f.depth == MANUAL));
        }
    }

    /// `on_def`: a new array for every descendant.
    fn enter_def(&mut self) -> Option<usize> {
        self.frames.push(Frame {
            depth: self.depth,
            names: vec![],
        });
        self.ctx_root.replace(self.frames.len() - 1)
    }

    /// `on_block`: descendants share the block's own array, which is the
    /// enclosing `def`'s or outermost block's when there is one.
    fn enter_block(&mut self, kind: Option<bool>) -> Option<usize> {
        self.blocks.push(kind);
        let saved = self.ctx_root;
        if saved.is_none() {
            self.frames.push(Frame {
                depth: self.depth,
                names: vec![],
            });
            self.ctx_root = Some(self.frames.len() - 1);
        }
        saved
    }

    fn leave_block(&mut self, saved: Option<usize>) {
        self.blocks.pop();
        self.ctx_root = saved;
    }

    /// The Parser block type of a Prism block's parameters.
    fn block_kind(&self, params: Option<Node<'pr>>) -> Option<bool> {
        match params {
            None => Some(true),
            Some(p) if p.as_numbered_parameters_node().is_some() => {
                (!self.cfg.numblock).then_some(true)
            }
            Some(p) if p.as_it_parameters_node().is_some() => (!self.cfg.itblock).then_some(true),
            Some(_) => Some(false),
        }
    }

    fn allowed(&self, name: &[u8]) -> bool {
        self.frames.iter().any(|f| f.names.contains(&name)) || listed(KERNEL_METHODS, name)
    }

    /// `it_method_in_block?`
    fn it_method_in_block(&self, send: &Send<'pr>) -> bool {
        if send.name != b"it" {
            return false;
        }
        // `each_ancestor(:block).first`: numblocks and itblocks are skipped.
        match self.blocks.iter().rev().find_map(|b| *b) {
            Some(true) => send.args_empty && !send.block_literal,
            _ => false,
        }
    }

    /// `on_send` for a send whose receiver might be `self`.
    fn on_send(&mut self, send: Send<'pr>) {
        if send.receiver.as_self_node().is_none() {
            return;
        }
        let name = send.name;
        let regular = !(listed(OPERATOR_METHODS, name)
            || listed(KEYWORDS, name)
            || name.first().is_some_and(u8::is_ascii_uppercase)
            || send.setter
            || send.implicit_call);
        if !regular || self.allowed(name) || self.it_method_in_block(&send) {
            return;
        }
        let recv = send.receiver.location();
        let (begin, end) = (recv.start() as usize, recv.end() as usize);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let mut edits = vec![Edit {
            begin,
            end,
            replacement: vec![],
            replacement_json: None,
        }];
        if let Some(dot) = send.dot {
            edits.push(Edit {
                begin: dot.start() as usize,
                end: dot.end() as usize,
                replacement: vec![],
                replacement_json: None,
            });
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits,
            ..Default::default()
        });
    }

    /// `on_if` (also `while`/`until`): every `lvasgn` below the node makes
    /// its name visible to the condition.
    fn on_conditional(&mut self, node: &Node<'pr>, condition: &Node<'pr>) {
        let mut c = Collector::default();
        c.visit(node);
        self.push_to_rhs(condition, &c.lvasgn);
    }

    fn with_mlhs(&mut self, value: bool, f: impl FnOnce(&mut Self)) {
        let saved = std::mem::replace(&mut self.in_mlhs, value);
        f(self);
        self.in_mlhs = saved;
    }
}

/// The arguments of `node` if it is a Parser `send` (`rhs.send_type?`):
/// a call without a literal block and without safe navigation. The block
/// pass (`&blk`) is an argument.
fn send_arguments<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    let Some(call) = node.as_call_node() else {
        return vec![];
    };
    if call.is_safe_navigation() {
        return vec![];
    }
    let block = call.block();
    if block.as_ref().is_some_and(|b| b.as_block_node().is_some()) {
        return vec![];
    }
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    args.extend(block);
    args
}

/// Names of the parameters an `args` node declares (`on_args`, recursing
/// into `mlhs`).
fn parameter_names<'pr>(params: &ParametersNode<'pr>, out: &mut Vec<&'pr [u8]>) {
    for n in params.requireds().iter().chain(params.posts().iter()) {
        param_name(&n, out);
    }
    for n in params
        .optionals()
        .iter()
        .chain(params.rest())
        .chain(params.keywords().iter())
        .chain(params.keyword_rest())
        .chain(params.block())
    {
        param_name(&n, out);
    }
}

fn param_name<'pr>(n: &Node<'pr>, out: &mut Vec<&'pr [u8]>) {
    if let Some(p) = n.as_required_parameter_node() {
        out.push(p.name().as_slice());
    } else if let Some(m) = n.as_multi_target_node() {
        for c in m.lefts().iter().chain(m.rest()).chain(m.rights().iter()) {
            param_name(&c, out);
        }
    } else if let Some(s) = n.as_splat_node() {
        if let Some(e) = s.expression() {
            param_name(&e, out);
        }
    } else if let Some(p) = n.as_optional_parameter_node() {
        out.push(p.name().as_slice());
    } else if let Some(p) = n.as_rest_parameter_node() {
        out.extend(p.name().map(|c| c.as_slice()));
    } else if let Some(p) = n.as_required_keyword_parameter_node() {
        out.push(p.name().as_slice());
    } else if let Some(p) = n.as_optional_keyword_parameter_node() {
        out.push(p.name().as_slice());
    } else if let Some(p) = n.as_keyword_rest_parameter_node() {
        out.extend(p.name().map(|c| c.as_slice()));
    } else if let Some(p) = n.as_block_parameter_node() {
        out.extend(p.name().map(|c| c.as_slice()));
    } else if let Some(p) = n.as_block_local_variable_node() {
        out.push(p.name().as_slice());
    }
}

impl<'pr> Visit<'pr> for Checker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.depth += 1;
        if !self.pending.is_empty()
            && let Some(names) = self.pending.remove(&key(&node))
        {
            self.frames.push(Frame {
                depth: self.depth,
                names,
            });
        }
    }

    fn visit_branch_node_leave(&mut self) {
        while self.frames.last().is_some_and(|f| f.depth == self.depth) {
            self.frames.pop();
        }
        self.depth -= 1;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let block = node.block();
        let literal = block.as_ref().and_then(|b| b.as_block_node());
        let saved = literal
            .as_ref()
            .map(|b| self.enter_block(self.block_kind(b.parameters())));
        if let Some(receiver) = node.receiver()
            && !node.is_safe_navigation()
        {
            // A block pass (`&blk`) is an argument; a literal block is not.
            let args_empty = node.arguments().is_none() && (block.is_none() || literal.is_some());
            self.on_send(Send {
                name: node.name().as_slice(),
                receiver,
                dot: node.call_operator_loc(),
                setter: node.is_attribute_write(),
                implicit_call: node.name().as_slice() == b"call" && node.message_loc().is_none(),
                args_empty,
                block_literal: literal.is_some(),
            });
        }
        let in_mlhs = self.in_mlhs;
        self.in_mlhs = false;
        ruby_prism::visit_call_node(self, node);
        self.in_mlhs = in_mlhs;
        if let Some(saved) = saved {
            self.leave_block(saved);
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let saved = self.enter_block(self.block_kind(node.parameters()));
        ruby_prism::visit_lambda_node(self, node);
        self.leave_block(saved);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let literal = node.block().and_then(|b| b.as_block_node());
        let saved = literal
            .as_ref()
            .map(|b| self.enter_block(self.block_kind(b.parameters())));
        ruby_prism::visit_super_node(self, node);
        if let Some(saved) = saved {
            self.leave_block(saved);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        let saved = node
            .block()
            .map(|b| self.enter_block(self.block_kind(b.parameters())));
        ruby_prism::visit_forwarding_super_node(self, node);
        if let Some(saved) = saved {
            self.leave_block(saved);
        }
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        let saved = self.enter_def();
        ruby_prism::visit_def_node(self, node);
        self.ctx_root = saved;
    }

    fn visit_parameters_node(&mut self, node: &ParametersNode<'pr>) {
        let mut names = vec![];
        parameter_names(node, &mut names);
        if let Some(i) = self.ctx_root {
            self.frames[i].names.extend(names);
        }
        ruby_prism::visit_parameters_node(self, node);
    }

    fn visit_block_parameters_node(&mut self, node: &BlockParametersNode<'pr>) {
        let mut names = vec![];
        if let Some(p) = node.parameters() {
            parameter_names(&p, &mut names);
        }
        for l in &node.locals() {
            param_name(&l, &mut names);
        }
        if let Some(i) = self.ctx_root {
            self.frames[i].names.extend(names);
        }
        ruby_prism::visit_block_parameters_node(self, node);
    }

    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        self.push_to_rhs(&node.value(), &[node.name().as_slice()]);
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        self.push_to_rhs(&node.value(), &[node.name().as_slice()]);
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        self.push_to_rhs(&node.value(), &[node.name().as_slice()]);
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        // `add_masgn_lhs_variables`: `child.to_a.first` is a name only for
        // the `lvasgn` children of the `mlhs`.
        let names: Vec<&'pr [u8]> = node
            .lefts()
            .iter()
            .chain(node.rights().iter())
            .filter_map(|n| n.as_local_variable_target_node())
            .map(|n| n.name().as_slice())
            .collect();
        self.push_to_rhs(&node.value(), &names);
        self.with_mlhs(true, |v| {
            for n in node
                .lefts()
                .iter()
                .chain(node.rest())
                .chain(node.rights().iter())
            {
                v.visit(&n);
            }
        });
        self.with_mlhs(false, |v| v.visit(&node.value()));
    }

    fn visit_multi_target_node(&mut self, node: &MultiTargetNode<'pr>) {
        self.with_mlhs(true, |v| ruby_prism::visit_multi_target_node(v, node));
    }

    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        // A target's send has no `loc.operator`, so it is not a setter.
        if !self.in_mlhs && !node.is_safe_navigation() {
            self.on_send(Send {
                name: node.name().as_slice(),
                receiver: node.receiver(),
                dot: Some(node.call_operator_loc()),
                setter: false,
                implicit_call: false,
                args_empty: true,
                block_literal: false,
            });
        }
        self.with_mlhs(false, |v| ruby_prism::visit_call_target_node(v, node));
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        self.with_mlhs(false, |v| ruby_prism::visit_index_target_node(v, node));
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.on_conditional(&node.as_node(), &node.predicate());
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_conditional(&node.as_node(), &node.predicate());
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        // `begin ... end while x` is a `while_post`, which has no callback.
        if !node.is_begin_modifier() {
            self.on_conditional(&node.as_node(), &node.predicate());
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        if !node.is_begin_modifier() {
            self.on_conditional(&node.as_node(), &node.predicate());
        }
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        // `on_resbody`; the next clause is a sibling `resbody` in Parser.
        let names: Vec<&'pr [u8]> = node
            .reference()
            .and_then(|r| r.as_local_variable_target_node())
            .map(|r| r.name().as_slice())
            .into_iter()
            .collect();
        let opened = self.push_here(names);
        for n in &node.exceptions() {
            self.visit(&n);
        }
        if let Some(r) = node.reference() {
            self.visit(&r);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        self.pop_manual(opened);
        if let Some(sub) = node.subsequent() {
            self.visit_rescue_node(&sub);
        }
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        // `on_in_pattern`: every `match_var` below the node.
        let mut c = Collector::default();
        c.visit_in_node(node);
        let opened = self.push_here(c.match_vars);
        visit_pattern_with_guard(self, &node.pattern());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        self.pop_manual(opened);
    }
}

/// Visits an `InNode`'s pattern in Parser order: the pattern, then the
/// `if_guard`/`unless_guard`, which is not an `if` node.
fn visit_pattern_with_guard<'pr, V: Visit<'pr>>(v: &mut V, pattern: &Node<'pr>) {
    if let Some(guard) = pattern.as_if_node() {
        if let Some(s) = guard.statements() {
            v.visit_statements_node(&s);
        }
        v.visit(&guard.predicate());
    } else if let Some(guard) = pattern.as_unless_node() {
        if let Some(s) = guard.statements() {
            v.visit_statements_node(&s);
        }
        v.visit(&guard.predicate());
    } else {
        v.visit(pattern);
    }
}

/// Collects the names of the Parser `lvasgn` and `match_var` nodes in a
/// subtree (`each_descendant(:lvasgn, :masgn)`, `each_descendant(:match_var)`).
#[derive(Default)]
struct Collector<'pr> {
    in_pattern: bool,
    lvasgn: Vec<&'pr [u8]>,
    match_vars: Vec<&'pr [u8]>,
}

impl<'pr> Collector<'pr> {
    fn with_pattern(&mut self, value: bool, f: impl FnOnce(&mut Self)) {
        let saved = std::mem::replace(&mut self.in_pattern, value);
        f(self);
        self.in_pattern = saved;
    }
}

impl<'pr> Visit<'pr> for Collector<'pr> {
    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        self.lvasgn.push(node.name().as_slice());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        self.lvasgn.push(node.name().as_slice());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        self.lvasgn.push(node.name().as_slice());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.lvasgn.push(node.name().as_slice());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_target_node(&mut self, node: &LocalVariableTargetNode<'pr>) {
        if self.in_pattern {
            self.match_vars.push(node.name().as_slice());
        } else {
            self.lvasgn.push(node.name().as_slice());
        }
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // `match_with_lvasgn` has no `lvasgn` children.
        self.visit_call_node(&node.call());
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        self.with_pattern(true, |c| {
            let pattern = node.pattern();
            if let Some(guard) = pattern.as_if_node() {
                if let Some(s) = guard.statements() {
                    c.visit_statements_node(&s);
                }
                c.with_pattern(false, |c| c.visit(&guard.predicate()));
            } else if let Some(guard) = pattern.as_unless_node() {
                if let Some(s) = guard.statements() {
                    c.visit_statements_node(&s);
                }
                c.with_pattern(false, |c| c.visit(&guard.predicate()));
            } else {
                c.visit(&pattern);
            }
        });
        if let Some(s) = node.statements() {
            self.with_pattern(false, |c| c.visit_statements_node(&s));
        }
    }

    fn visit_match_predicate_node(&mut self, node: &MatchPredicateNode<'pr>) {
        self.with_pattern(false, |c| c.visit(&node.value()));
        self.with_pattern(true, |c| c.visit(&node.pattern()));
    }

    fn visit_match_required_node(&mut self, node: &MatchRequiredNode<'pr>) {
        self.with_pattern(false, |c| c.visit(&node.value()));
        self.with_pattern(true, |c| c.visit(&node.pattern()));
    }

    fn visit_pinned_expression_node(&mut self, node: &PinnedExpressionNode<'pr>) {
        self.with_pattern(false, |c| c.visit(&node.expression()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, cfg: &Config) -> Vec<(usize, usize)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&result.node(), cfg);
        crate::offense::sort(&mut offs);
        offs.iter().map(|o| (o.begin, o.end)).collect()
    }

    fn offending_lines(src: &str) -> Vec<usize> {
        let cfg = Config::default();
        run(src, &cfg)
            .into_iter()
            .map(|(b, _)| src[..b].matches('\n').count() + 1)
            .collect()
    }

    #[test]
    fn basic() {
        assert_eq!(offending_lines("a = self.b\n"), vec![1]);
        assert_eq!(offending_lines("a = self.a\n"), Vec::<usize>::new());
        assert_eq!(offending_lines("a = self.a + 1\n"), vec![1]);
        assert_eq!(offending_lines("a = 1 + self.a\n"), Vec::<usize>::new());
        assert_eq!(offending_lines("self.open\nself.call\nself.()\n"), vec![2]);
    }

    #[test]
    fn scopes() {
        let src = "def f(x)\n  self.y\n  y = 1\n  self.y\n  self.x\nend\nself.x\n";
        assert_eq!(offending_lines(src), vec![2, 7]);
        let src = "foo(self.x) { |x| self.x }\nfoo { |x| }\nself.x\n";
        assert_eq!(offending_lines(src), vec![1, 3]);
        let src = "begin\nrescue A => e\n  self.e\nrescue B\n  self.e\nend\n";
        assert_eq!(offending_lines(src), vec![5]);
    }

    #[test]
    fn targets() {
        assert_eq!(
            offending_lines("a, self.b = 1, 2\n*self.c, d = 1\n"),
            Vec::<usize>::new()
        );
        assert_eq!(
            offending_lines("begin\nrescue => self.e\nend\nfor self.a in b; end\n"),
            vec![2, 4]
        );
        assert_eq!(
            offending_lines("self.a ||= 1\nself.a += 1\n"),
            Vec::<usize>::new()
        );
    }

    #[test]
    fn it_calls() {
        assert_eq!(
            offending_lines("0.times { self.it }\n"),
            Vec::<usize>::new()
        );
        assert_eq!(offending_lines("0.times { || self.it }\n"), vec![1]);
        assert_eq!(offending_lines("def f\n  self.it\nend\n"), vec![2]);
    }
}
