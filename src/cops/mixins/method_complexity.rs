//! The `MethodComplexity` mixin shared by `Metrics/AbcSize`,
//! `Metrics/CyclomaticComplexity` and `Metrics/PerceivedComplexity`
//! (`lib/rubocop/cop/mixin/method_complexity.rb` and
//! `lib/rubocop/cop/metrics/utils/*.rb` in rubocop 1.92.3).
//!
//! Upstream scores a method's body on the Parser gem's AST: the cyclomatic
//! cops count nodes in a pre-order `each_node`, `AbcSizeCalculator` in a
//! post-order walk. Counts only depend on which Parser nodes exist, but
//! two pieces of state depend on the order nodes are seen in: the
//! repeated-`&.` discount (reset by a local variable assignment) and
//! AbcSize's repeated-attribute discount. So [`Walker`] walks Prism's AST
//! in Parser's child order and reports each Parser node it reconstructs to
//! a [`Sink`] on entry (pre-order) and exit (post-order). Where the two
//! trees differ:
//!
//! * `foo(a) { |x| b }` is `(block (send nil :foo a) (args (arg :x)) b)`:
//!   the send is complete before the block's parameters and body. A block
//!   whose parameters are numbered is a `numblock`, an `it` block an
//!   `itblock` (from Ruby 3.4; before that `it` is `(send nil :it)` and its
//!   block a plain `block`). Only `block` nodes count. A lambda (`->`) is a
//!   `block` around `(send nil :lambda)`.
//! * `unless c then a else b end` is `(if c b a)`: the else branch first.
//! * `a.b += 1` is `(op_asgn (send (send nil :a) :b) :+ (int 1))` and
//!   `x ||= 1` is `(or_asgn (lvasgn :x) (int 1))`: the target is a node of
//!   its own, visited before the value.
//! * `a.b, c = 1, 2` has `(send (send nil :a) :b=)` and `(lvasgn :c)`
//!   targets; masgn target sends have no operator, so they are not setters.
//! * A pattern guard (`in x if y`) is `(in_pattern x (if_guard y) body)`,
//!   not an `if`. Variables bound by patterns (`match_var`) and by
//!   `/(?<x>.)/ =~ s` (`match_with_lvasgn`) are not `lvasgn` nodes, and
//!   the latter's `=~` is not a send.
//! * `/re/ =~ s` is `match_with_lvasgn` for any regexp literal without
//!   interpolation, named captures or not (Prism only has a
//!   `MatchWriteNode` with captures). Under the Parser gem (target Ruby
//!   below 3.3) interpolations of string literals still count as static,
//!   and a unary sign joins a numeric literal across whitespace:
//!   `- 1.second` is `(send (int -1) :second)`, not a `-@` send.
//! * A `def`'s name is its token: `def ~@` is named `~@` (Prism: `~`).
//! * `begin ... end while c` is `while_post`, which does not count.
//! * A `rescue` (one per `begin`/body, however many clauses) and a rescue
//!   modifier are `rescue` nodes.

use super::allowed_methods::AllowedMethods;
use crate::config::value::Regexp;
use crate::config::{Config, CopConfig};
use crate::cops::util::static_regexp;
use crate::offense::{Offense, Severity};
use ruby_prism::*;
use std::collections::{HashMap, HashSet};

/// `Utils::IteratingBlock::KNOWN_ITERATING_METHODS`.
const KNOWN_ITERATING_METHODS: &[&str] = &[
    // Enumerable
    "all?",
    "any?",
    "chain",
    "chunk",
    "chunk_while",
    "collect",
    "collect_concat",
    "count",
    "cycle",
    "detect",
    "drop",
    "drop_while",
    "each",
    "each_cons",
    "each_entry",
    "each_slice",
    "each_with_index",
    "each_with_object",
    "entries",
    "filter",
    "filter_map",
    "find",
    "find_all",
    "find_index",
    "flat_map",
    "grep",
    "grep_v",
    "group_by",
    "inject",
    "lazy",
    "map",
    "max",
    "max_by",
    "min",
    "min_by",
    "minmax",
    "minmax_by",
    "none?",
    "one?",
    "partition",
    "reduce",
    "reject",
    "reverse_each",
    "select",
    "slice_after",
    "slice_before",
    "slice_when",
    "sort",
    "sort_by",
    "sum",
    "take",
    "take_while",
    "tally",
    "to_h",
    "uniq",
    "zip",
    // Enumerator
    "with_index",
    "with_object",
    // Array
    "bsearch",
    "bsearch_index",
    "collect!",
    "combination",
    "d_permutation",
    "delete_if",
    "each_index",
    "keep_if",
    "map!",
    "permutation",
    "product",
    "reject!",
    "repeat",
    "repeated_combination",
    "select!",
    "sort!",
    // Hash
    "each_key",
    "each_pair",
    "each_value",
    "fetch",
    "fetch_values",
    "has_key?",
    "merge",
    "merge!",
    "transform_keys",
    "transform_keys!",
    "transform_values",
    "transform_values!",
];

fn iterating(name: &[u8]) -> bool {
    KNOWN_ITERATING_METHODS.iter().any(|m| m.as_bytes() == name)
}

/// `Node::COMPARISON_OPERATORS`.
fn comparison(name: &[u8]) -> bool {
    matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=" | b">" | b"<")
}

/// A name that `capturing_variable?` accepts.
fn capturing(name: &[u8]) -> bool {
    !name.is_empty() && name[0] != b'_'
}

/// What the scorers need to know about the file.
pub struct Ctx<'a> {
    pub src: &'a [u8],
    /// `Config#it_block` (target Ruby 3.4+ under a Prism engine): `it` is a
    /// local variable of an `itblock`.
    pub ruby34: bool,
    /// Parsed with `parser_prism` (Prism's Parser translation) rather than
    /// the Parser gem.
    pub prism: bool,
    legacy_static_regexp: bool,
    /// The file's path: Parser's `__FILE__` is a `str` holding it.
    pub path: &'a [u8],
}

/// A Parser `send`/`csend`.
pub struct SendEv<'e, 'pr> {
    pub csend: bool,
    pub name: &'pr [u8],
    /// `None` for an absent receiver.
    pub recv: Option<&'e Node<'pr>>,
    /// Any argument, a `block_pass` included.
    pub has_args: bool,
    /// `setter_method?`: the send has an `=` operator (`a.b = 1`, `a[i] = 1`).
    pub setter: bool,
}

/// A Parser node the scorers look at.
pub enum Ev<'e, 'pr> {
    /// `if` (also `elsif`, `unless`, ternaries and modifiers).
    If {
        /// PerceivedComplexity's score: 2 with an `else`/`elsif` branch.
        perceived: u32,
        /// `loc.else` is the `else` keyword (AbcSize counts it).
        else_kw: bool,
    },
    /// `while` / `until` (not their `begin ... end` forms).
    Loop,
    For,
    /// A Parser `block` (not `numblock`/`itblock`).
    Block {
        iterating: bool,
    },
    BlockPass {
        iterating: bool,
    },
    Rescue,
    When,
    InPattern,
    AndOr,
    /// `case` with PerceivedComplexity's score.
    Case {
        score: u32,
    },
    CaseMatch {
        score: u32,
    },
    Lvasgn {
        name: &'pr [u8],
    },
    /// `ivasgn`/`cvasgn`/`gvasgn`, with the root key of the variable.
    VarAsgn {
        key: Vec<u8>,
    },
    Casgn,
    Send(SendEv<'e, 'pr>),
    Yield,
    Arg {
        capturing: bool,
    },
    /// `masgn`, with the targets AbcSize counts as assignments.
    Masgn {
        miscount: u32,
    },
    /// `op_asgn` / `or_asgn` / `and_asgn`.
    Shorthand {
        /// `or_asgn` / `and_asgn` (conditions), not `op_asgn`.
        cond: bool,
        miscount: u32,
        /// The repeated-attribute update: the receiver (`None` for an
        /// absent one) and the attribute deleted under it.
        update: Option<(Option<&'e Node<'pr>>, &'pr [u8])>,
    },
}

pub trait Sink<'pr> {
    fn enter(&mut self, ev: &Ev<'_, 'pr>);
    fn leave(&mut self, ev: &Ev<'_, 'pr>);
}

/// Walks a method body in Parser's order, reporting [`Ev`]s.
pub struct Walker<'s, S> {
    pub sink: &'s mut S,
    pub ruby34: bool,
    pub prism: bool,
    legacy_static_regexp: bool,
    /// Inside a pattern, where local variable targets are `match_var`.
    pattern: u32,
}

impl<'s, 'pr, S: Sink<'pr>> Walker<'s, S> {
    pub fn new(sink: &'s mut S, ctx: &Ctx<'_>) -> Self {
        Walker {
            sink,
            ruby34: ctx.ruby34,
            prism: ctx.prism,
            legacy_static_regexp: ctx.legacy_static_regexp,
            pattern: 0,
        }
    }

    /// Whether the value of a shorthand assignment is a node that responds to
    /// `setter_method?` without being a setter (`MethodDispatchNode`: send,
    /// csend, super, zsuper, yield, defined?), which AbcSize counts as an
    /// assignment.
    fn rhs_dispatch(&self, value: &Node<'_>) -> bool {
        match value {
            Node::CallNode { .. } => {
                let c = value.as_call_node().unwrap();
                let name = c.name().as_slice();
                let plain = c.call_operator_loc().is_none() && c.block().is_none();
                if c.is_attribute_write() || matches!(c.block(), Some(Node::BlockNode { .. })) {
                    false
                } else if name == b"=~"
                    && plain
                    && c.receiver()
                        .as_ref()
                        .is_some_and(|r| static_regexp(r, self.legacy_static_regexp))
                {
                    // `/re/ =~ s` is `match_with_lvasgn`, not a send.
                    false
                } else if !self.prism
                    && (name == b"-@" || name == b"+@")
                    && plain
                    && c.arguments().is_none()
                    && matches!(
                        c.receiver(),
                        Some(
                            Node::IntegerNode { .. }
                                | Node::FloatNode { .. }
                                | Node::RationalNode { .. }
                                | Node::ImaginaryNode { .. }
                        )
                    )
                {
                    // The Parser gem folds `- 1` into `(int -1)`.
                    false
                } else {
                    true
                }
            }
            Node::SuperNode { .. } => !matches!(
                value.as_super_node().unwrap().block(),
                Some(Node::BlockNode { .. })
            ),
            Node::ForwardingSuperNode { .. } => {
                value.as_forwarding_super_node().unwrap().block().is_none()
            }
            Node::YieldNode { .. } | Node::DefinedNode { .. } => true,
            Node::ItLocalVariableReadNode { .. } => !self.ruby34,
            _ => false,
        }
    }

    fn leaf(&mut self, ev: Ev<'_, 'pr>) {
        self.sink.enter(&ev);
        self.sink.leave(&ev);
    }

    /// Whether a block with these parameters is a Parser `block`.
    fn plain_block(&self, params: &Option<Node<'pr>>) -> bool {
        match params {
            Some(Node::NumberedParametersNode { .. }) => false,
            Some(Node::ItParametersNode { .. }) => !self.ruby34,
            _ => true,
        }
    }

    fn visit_args(&mut self, args: &Option<ArgumentsNode<'pr>>) {
        if let Some(a) = args {
            self.visit_arguments_node(a);
        }
    }

    fn block_pass(&mut self, ba: &BlockArgumentNode<'pr>, iterating: bool) {
        let ev = Ev::BlockPass { iterating };
        self.sink.enter(&ev);
        if let Some(e) = ba.expression() {
            self.visit(&e);
        }
        self.sink.leave(&ev);
    }

    /// A shorthand assignment to a variable: the target, then the value.
    fn var_shorthand(&mut self, cond: bool, target: Ev<'_, 'pr>, value: &Node<'pr>) {
        let ev = Ev::Shorthand {
            cond,
            miscount: self.rhs_dispatch(value) as u32,
            update: None,
        };
        self.sink.enter(&ev);
        self.leaf(target);
        self.visit(value);
        self.sink.leave(&ev);
    }

    /// `a.b op= v` (Call*WriteNode).
    fn call_shorthand(
        &mut self,
        cond: bool,
        recv: Option<Node<'pr>>,
        csend: bool,
        name: &'pr [u8],
        value: &Node<'pr>,
    ) {
        let ev = Ev::Shorthand {
            cond,
            miscount: 1 + self.rhs_dispatch(value) as u32,
            update: Some((recv.as_ref(), name)),
        };
        self.sink.enter(&ev);
        let send = Ev::Send(SendEv {
            csend,
            name,
            recv: recv.as_ref(),
            has_args: false,
            setter: false,
        });
        self.sink.enter(&send);
        if let Some(r) = &recv {
            self.visit(r);
        }
        self.sink.leave(&send);
        self.visit(value);
        self.sink.leave(&ev);
    }

    /// `a[i] op= v` (Index*WriteNode).
    fn index_shorthand(
        &mut self,
        cond: bool,
        recv: Option<Node<'pr>>,
        csend: bool,
        args: Option<ArgumentsNode<'pr>>,
        block: Option<BlockArgumentNode<'pr>>,
        value: &Node<'pr>,
    ) {
        let ev = Ev::Shorthand {
            cond,
            miscount: 1 + self.rhs_dispatch(value) as u32,
            update: Some((recv.as_ref(), b"[]")),
        };
        self.sink.enter(&ev);
        let has_args = args.as_ref().is_some_and(|a| !a.arguments().is_empty()) || block.is_some();
        let send = Ev::Send(SendEv {
            csend,
            name: b"[]",
            recv: recv.as_ref(),
            has_args,
            setter: false,
        });
        self.sink.enter(&send);
        if let Some(r) = &recv {
            self.visit(r);
        }
        self.visit_args(&args);
        if let Some(b) = &block {
            self.block_pass(b, false);
        }
        self.sink.leave(&send);
        self.visit(value);
        self.sink.leave(&ev);
    }

    /// `X op= v`.
    fn const_shorthand(&mut self, cond: bool, name: &'pr [u8], value: &Node<'pr>) {
        let ev = Ev::Shorthand {
            cond,
            miscount: self.rhs_dispatch(value) as u32,
            update: Some((None, name)),
        };
        self.sink.enter(&ev);
        self.leaf(Ev::Casgn);
        self.visit(value);
        self.sink.leave(&ev);
    }

    /// `A::X op= v`.
    fn const_path_shorthand(
        &mut self,
        cond: bool,
        target: &ConstantPathNode<'pr>,
        value: &Node<'pr>,
    ) {
        let parent = target.parent();
        let name = target.name().map(|n| n.as_slice()).unwrap_or(b"");
        let ev = Ev::Shorthand {
            cond,
            miscount: self.rhs_dispatch(value) as u32,
            // `::X ||= v`: a `cbase` receiver is not a root, so no update.
            update: parent.as_ref().map(|p| (Some(p), name)),
        };
        self.sink.enter(&ev);
        self.sink.enter(&Ev::Casgn);
        if let Some(p) = &parent {
            self.visit(p);
        }
        self.sink.leave(&Ev::Casgn);
        self.visit(value);
        self.sink.leave(&ev);
    }

    fn param(&mut self, name: Option<ConstantId<'pr>>) {
        let capturing = name.is_some_and(|n| capturing(n.as_slice()));
        self.leaf(Ev::Arg { capturing });
    }

    /// Visits a pattern (`match_var`s are not assignments).
    fn visit_pattern(&mut self, node: &Node<'pr>) {
        self.pattern += 1;
        self.visit(node);
        self.pattern -= 1;
    }

    /// Visits code nested in a pattern (a pin, a lambda).
    fn outside_pattern(&mut self, f: impl FnOnce(&mut Self)) {
        let saved = self.pattern;
        self.pattern = 0;
        f(self);
        self.pattern = saved;
    }
}

/// Whether an expression starts with a numeric literal that a unary sign
/// before it joins (through method calls on it, not through operators:
/// `- 2 ** 2` stays `-@`).
fn leading_numeric(node: &Node<'_>) -> bool {
    match node {
        Node::IntegerNode { .. }
        | Node::FloatNode { .. }
        | Node::RationalNode { .. }
        | Node::ImaginaryNode { .. } => true,
        Node::CallNode { .. } => {
            let c = node.as_call_node().unwrap();
            c.call_operator_loc().is_some() && c.receiver().as_ref().is_some_and(leading_numeric)
        }
        _ => false,
    }
}

/// `MasgnNode#assignments` that respond to `setter_method?` (the target
/// sends, which are not setters).
fn masgn_miscount<'pr>(
    lefts: &NodeList<'pr>,
    rest: &Option<Node<'pr>>,
    rights: &NodeList<'pr>,
) -> u32 {
    fn target(n: &Node<'_>) -> u32 {
        match n {
            Node::CallTargetNode { .. } | Node::IndexTargetNode { .. } => 1,
            Node::MultiTargetNode { .. } => {
                let m = n.as_multi_target_node().unwrap();
                masgn_miscount(&m.lefts(), &m.rest(), &m.rights())
            }
            Node::SplatNode { .. } => match n.as_splat_node().unwrap().expression() {
                Some(Node::CallTargetNode { .. } | Node::IndexTargetNode { .. }) => 1,
                _ => 0,
            },
            _ => 0,
        }
    }
    let mut n = 0;
    for l in lefts.iter() {
        n += target(&l);
    }
    if let Some(r) = rest {
        n += target(r);
    }
    for r in rights.iter() {
        n += target(&r);
    }
    n
}

impl<'s, 'pr, S: Sink<'pr>> Visit<'pr> for Walker<'s, S> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let name = node.name().as_slice();
        let recv = node.receiver();
        let args = node.arguments();
        let block = node.block();
        if name == b"=~"
            && node.call_operator_loc().is_none()
            && block.is_none()
            && recv
                .as_ref()
                .is_some_and(|r| static_regexp(r, self.legacy_static_regexp))
        {
            // `/re/ =~ s` is (match_with_lvasgn (regexp ...) s), not a send,
            // whether or not the regexp has named captures.
            self.visit(recv.as_ref().unwrap());
            self.visit_args(&args);
            return;
        }
        if !self.prism
            && (name == b"-@" || name == b"+@")
            && node.call_operator_loc().is_none()
            && args.is_none()
            && block.is_none()
            && recv.as_ref().is_some_and(leading_numeric)
        {
            // The Parser gem folds a unary sign into a numeric literal even
            // across whitespace: `- 1.second` is (send (int -1) :second),
            // where Prism has `-@` applied to `1.second`.
            self.visit(recv.as_ref().unwrap());
            return;
        }
        let has_args = args.as_ref().is_some_and(|a| !a.arguments().is_empty())
            || matches!(block, Some(Node::BlockArgumentNode { .. }));
        let send = Ev::Send(SendEv {
            csend: node.is_safe_navigation(),
            name,
            recv: recv.as_ref(),
            has_args,
            setter: node.is_attribute_write(),
        });
        match &block {
            Some(Node::BlockNode { .. }) => {
                let b = block.as_ref().unwrap().as_block_node().unwrap();
                let plain = self.plain_block(&b.parameters());
                let bev = Ev::Block {
                    iterating: iterating(name),
                };
                if plain {
                    self.sink.enter(&bev);
                }
                self.sink.enter(&send);
                if let Some(r) = &recv {
                    self.visit(r);
                }
                self.visit_args(&args);
                self.sink.leave(&send);
                visit_block_node(self, &b);
                if plain {
                    self.sink.leave(&bev);
                }
            }
            _ => {
                self.sink.enter(&send);
                if let Some(r) = &recv {
                    self.visit(r);
                }
                self.visit_args(&args);
                if let Some(Node::BlockArgumentNode { .. }) = &block {
                    let ba = block.as_ref().unwrap().as_block_argument_node().unwrap();
                    self.block_pass(&ba, iterating(name));
                }
                self.sink.leave(&send);
            }
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let plain = self.plain_block(&node.parameters());
        let bev = Ev::Block { iterating: false };
        if plain {
            self.sink.enter(&bev);
        }
        self.leaf(Ev::Send(SendEv {
            csend: false,
            name: b"lambda",
            recv: None,
            has_args: false,
            setter: false,
        }));
        self.outside_pattern(|w| visit_lambda_node(w, node));
        if plain {
            self.sink.leave(&bev);
        }
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let block = node.block();
        let blk = block.as_ref().and_then(|b| b.as_block_node());
        let plain = blk
            .as_ref()
            .is_some_and(|b| self.plain_block(&b.parameters()));
        let bev = Ev::Block { iterating: false };
        if plain {
            self.sink.enter(&bev);
        }
        self.visit_args(&node.arguments());
        if let Some(ba) = block.as_ref().and_then(|b| b.as_block_argument_node()) {
            self.block_pass(&ba, false);
        }
        if let Some(b) = &blk {
            visit_block_node(self, b);
        }
        if plain {
            self.sink.leave(&bev);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            let plain = self.plain_block(&b.parameters());
            let bev = Ev::Block { iterating: false };
            if plain {
                self.sink.enter(&bev);
            }
            visit_block_node(self, &b);
            if plain {
                self.sink.leave(&bev);
            }
        }
    }

    fn visit_yield_node(&mut self, node: &YieldNode<'pr>) {
        self.sink.enter(&Ev::Yield);
        visit_yield_node(self, node);
        self.sink.leave(&Ev::Yield);
    }

    fn visit_it_local_variable_read_node(&mut self, _node: &ItLocalVariableReadNode<'pr>) {
        if !self.ruby34 {
            self.leaf(Ev::Send(SendEv {
                csend: false,
                name: b"it",
                recv: None,
                has_args: false,
                setter: false,
            }));
        }
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // (match_with_lvasgn (regexp ...) value): no send, no lvasgn.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        self.visit_args(&call.arguments());
    }

    // Conditions.

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        let kw = node.if_keyword_loc();
        let ternary = kw.is_none();
        let elsif = kw.is_some_and(|k| k.as_slice() == b"elsif");
        let sub = node.subsequent();
        let else_kw = sub
            .as_ref()
            .and_then(|s| s.as_else_node())
            .is_some_and(|e| e.else_keyword_loc().as_slice() == b"else");
        let ev = Ev::If {
            perceived: if !ternary && !elsif && sub.is_some() {
                2
            } else {
                1
            },
            else_kw,
        };
        self.sink.enter(&ev);
        visit_if_node(self, node);
        self.sink.leave(&ev);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        let els = node.else_clause();
        let ev = Ev::If {
            perceived: if els.is_some() { 2 } else { 1 },
            else_kw: els.is_some(),
        };
        self.sink.enter(&ev);
        self.visit(&node.predicate());
        if let Some(e) = &els {
            self.visit_else_node(e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        self.sink.leave(&ev);
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        let counted = !node.is_begin_modifier();
        if counted {
            self.sink.enter(&Ev::Loop);
        }
        visit_while_node(self, node);
        if counted {
            self.sink.leave(&Ev::Loop);
        }
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        let counted = !node.is_begin_modifier();
        if counted {
            self.sink.enter(&Ev::Loop);
        }
        visit_until_node(self, node);
        if counted {
            self.sink.leave(&Ev::Loop);
        }
    }

    fn visit_for_node(&mut self, node: &ForNode<'pr>) {
        self.sink.enter(&Ev::For);
        visit_for_node(self, node);
        self.sink.leave(&Ev::For);
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if node.rescue_clause().is_none() {
            return visit_begin_node(self, node);
        }
        // (ensure (rescue body resbody... else) ensure_body)
        self.sink.enter(&Ev::Rescue);
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(r) = node.rescue_clause() {
            self.visit_rescue_node(&r);
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        self.sink.leave(&Ev::Rescue);
        if let Some(e) = node.ensure_clause() {
            self.visit_ensure_node(&e);
        }
    }

    fn visit_rescue_modifier_node(&mut self, node: &RescueModifierNode<'pr>) {
        self.sink.enter(&Ev::Rescue);
        visit_rescue_modifier_node(self, node);
        self.sink.leave(&Ev::Rescue);
    }

    fn visit_and_node(&mut self, node: &AndNode<'pr>) {
        self.sink.enter(&Ev::AndOr);
        visit_and_node(self, node);
        self.sink.leave(&Ev::AndOr);
    }

    fn visit_or_node(&mut self, node: &OrNode<'pr>) {
        self.sink.enter(&Ev::AndOr);
        visit_or_node(self, node);
        self.sink.leave(&Ev::AndOr);
    }

    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        let has_else = node.else_clause().is_some_and(|e| e.statements().is_some());
        let branches = node.conditions().len() as u32 + has_else as u32;
        let score = if node.predicate().is_none() {
            branches
        } else {
            ((branches as f64 * 0.2) + 0.8).round() as u32
        };
        let ev = Ev::Case { score };
        self.sink.enter(&ev);
        visit_case_node(self, node);
        self.sink.leave(&ev);
    }

    fn visit_when_node(&mut self, node: &WhenNode<'pr>) {
        self.sink.enter(&Ev::When);
        visit_when_node(self, node);
        self.sink.leave(&Ev::When);
    }

    fn visit_case_match_node(&mut self, node: &CaseMatchNode<'pr>) {
        // In tenths: 2 for a simple `in`, 10 for another, 2 for any
        // `else` (an empty one is an `empty_else` node, which counts).
        // The total is even, so it never rounds from a tie.
        let mut tenths: u32 = 0;
        for c in node.conditions().iter() {
            tenths += match c.as_in_node() {
                Some(i) if simple_in_pattern(&i.pattern()) => 2,
                _ => 10,
            };
        }
        if node.else_clause().is_some() {
            tenths += 2;
        }
        let ev = Ev::CaseMatch {
            score: (tenths + 5) / 10,
        };
        self.sink.enter(&ev);
        visit_case_match_node(self, node);
        self.sink.leave(&ev);
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        self.sink.enter(&Ev::InPattern);
        let pattern = node.pattern();
        match &pattern {
            Node::IfNode { .. } => {
                let g = pattern.as_if_node().unwrap();
                if let Some(s) = g.statements() {
                    self.pattern += 1;
                    self.visit_statements_node(&s);
                    self.pattern -= 1;
                }
                self.visit(&g.predicate());
            }
            Node::UnlessNode { .. } => {
                let g = pattern.as_unless_node().unwrap();
                if let Some(s) = g.statements() {
                    self.pattern += 1;
                    self.visit_statements_node(&s);
                    self.pattern -= 1;
                }
                self.visit(&g.predicate());
            }
            _ => self.visit_pattern(&pattern),
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        self.sink.leave(&Ev::InPattern);
    }

    fn visit_match_predicate_node(&mut self, node: &MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }

    fn visit_pinned_expression_node(&mut self, node: &PinnedExpressionNode<'pr>) {
        self.outside_pattern(|w| visit_pinned_expression_node(w, node));
    }

    fn visit_pinned_variable_node(&mut self, node: &PinnedVariableNode<'pr>) {
        self.outside_pattern(|w| visit_pinned_variable_node(w, node));
    }

    // Assignments.

    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        let ev = Ev::Lvasgn {
            name: node.name().as_slice(),
        };
        self.sink.enter(&ev);
        self.visit(&node.value());
        self.sink.leave(&ev);
    }

    fn visit_local_variable_target_node(&mut self, node: &LocalVariableTargetNode<'pr>) {
        if self.pattern == 0 {
            self.leaf(Ev::Lvasgn {
                name: node.name().as_slice(),
            });
        }
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        let t = Ev::Lvasgn {
            name: node.name().as_slice(),
        };
        self.var_shorthand(false, t, &node.value());
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        let t = Ev::Lvasgn {
            name: node.name().as_slice(),
        };
        self.var_shorthand(true, t, &node.value());
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        let t = Ev::Lvasgn {
            name: node.name().as_slice(),
        };
        self.var_shorthand(true, t, &node.value());
    }

    fn visit_instance_variable_write_node(&mut self, node: &InstanceVariableWriteNode<'pr>) {
        let ev = var_asgn(b"i", node.name().as_slice());
        self.sink.enter(&ev);
        self.visit(&node.value());
        self.sink.leave(&ev);
    }

    fn visit_instance_variable_target_node(&mut self, node: &InstanceVariableTargetNode<'pr>) {
        self.leaf(var_asgn(b"i", node.name().as_slice()));
    }

    fn visit_instance_variable_operator_write_node(
        &mut self,
        node: &InstanceVariableOperatorWriteNode<'pr>,
    ) {
        let t = var_asgn(b"i", node.name().as_slice());
        self.var_shorthand(false, t, &node.value());
    }

    fn visit_instance_variable_or_write_node(&mut self, node: &InstanceVariableOrWriteNode<'pr>) {
        let t = var_asgn(b"i", node.name().as_slice());
        self.var_shorthand(true, t, &node.value());
    }

    fn visit_instance_variable_and_write_node(&mut self, node: &InstanceVariableAndWriteNode<'pr>) {
        let t = var_asgn(b"i", node.name().as_slice());
        self.var_shorthand(true, t, &node.value());
    }

    fn visit_class_variable_write_node(&mut self, node: &ClassVariableWriteNode<'pr>) {
        let ev = var_asgn(b"c", node.name().as_slice());
        self.sink.enter(&ev);
        self.visit(&node.value());
        self.sink.leave(&ev);
    }

    fn visit_class_variable_target_node(&mut self, node: &ClassVariableTargetNode<'pr>) {
        self.leaf(var_asgn(b"c", node.name().as_slice()));
    }

    fn visit_class_variable_operator_write_node(
        &mut self,
        node: &ClassVariableOperatorWriteNode<'pr>,
    ) {
        let t = var_asgn(b"c", node.name().as_slice());
        self.var_shorthand(false, t, &node.value());
    }

    fn visit_class_variable_or_write_node(&mut self, node: &ClassVariableOrWriteNode<'pr>) {
        let t = var_asgn(b"c", node.name().as_slice());
        self.var_shorthand(true, t, &node.value());
    }

    fn visit_class_variable_and_write_node(&mut self, node: &ClassVariableAndWriteNode<'pr>) {
        let t = var_asgn(b"c", node.name().as_slice());
        self.var_shorthand(true, t, &node.value());
    }

    fn visit_global_variable_write_node(&mut self, node: &GlobalVariableWriteNode<'pr>) {
        let ev = var_asgn(b"g", node.name().as_slice());
        self.sink.enter(&ev);
        self.visit(&node.value());
        self.sink.leave(&ev);
    }

    fn visit_global_variable_target_node(&mut self, node: &GlobalVariableTargetNode<'pr>) {
        self.leaf(var_asgn(b"g", node.name().as_slice()));
    }

    fn visit_global_variable_operator_write_node(
        &mut self,
        node: &GlobalVariableOperatorWriteNode<'pr>,
    ) {
        let t = var_asgn(b"g", node.name().as_slice());
        self.var_shorthand(false, t, &node.value());
    }

    fn visit_global_variable_or_write_node(&mut self, node: &GlobalVariableOrWriteNode<'pr>) {
        let t = var_asgn(b"g", node.name().as_slice());
        self.var_shorthand(true, t, &node.value());
    }

    fn visit_global_variable_and_write_node(&mut self, node: &GlobalVariableAndWriteNode<'pr>) {
        let t = var_asgn(b"g", node.name().as_slice());
        self.var_shorthand(true, t, &node.value());
    }

    fn visit_constant_write_node(&mut self, node: &ConstantWriteNode<'pr>) {
        self.sink.enter(&Ev::Casgn);
        self.visit(&node.value());
        self.sink.leave(&Ev::Casgn);
    }

    fn visit_constant_target_node(&mut self, _node: &ConstantTargetNode<'pr>) {
        self.leaf(Ev::Casgn);
    }

    fn visit_constant_path_write_node(&mut self, node: &ConstantPathWriteNode<'pr>) {
        self.sink.enter(&Ev::Casgn);
        if let Some(p) = node.target().parent() {
            self.visit(&p);
        }
        self.visit(&node.value());
        self.sink.leave(&Ev::Casgn);
    }

    fn visit_constant_path_target_node(&mut self, node: &ConstantPathTargetNode<'pr>) {
        self.sink.enter(&Ev::Casgn);
        if let Some(p) = node.parent() {
            self.visit(&p);
        }
        self.sink.leave(&Ev::Casgn);
    }

    fn visit_constant_operator_write_node(&mut self, node: &ConstantOperatorWriteNode<'pr>) {
        self.const_shorthand(false, node.name().as_slice(), &node.value());
    }

    fn visit_constant_or_write_node(&mut self, node: &ConstantOrWriteNode<'pr>) {
        self.const_shorthand(true, node.name().as_slice(), &node.value());
    }

    fn visit_constant_and_write_node(&mut self, node: &ConstantAndWriteNode<'pr>) {
        self.const_shorthand(true, node.name().as_slice(), &node.value());
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        self.const_path_shorthand(false, &node.target(), &node.value());
    }

    fn visit_constant_path_or_write_node(&mut self, node: &ConstantPathOrWriteNode<'pr>) {
        self.const_path_shorthand(true, &node.target(), &node.value());
    }

    fn visit_constant_path_and_write_node(&mut self, node: &ConstantPathAndWriteNode<'pr>) {
        self.const_path_shorthand(true, &node.target(), &node.value());
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        let csend = node.is_safe_navigation();
        self.call_shorthand(
            false,
            node.receiver(),
            csend,
            node.read_name().as_slice(),
            &node.value(),
        );
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        let csend = node.is_safe_navigation();
        self.call_shorthand(
            true,
            node.receiver(),
            csend,
            node.read_name().as_slice(),
            &node.value(),
        );
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        let csend = node.is_safe_navigation();
        self.call_shorthand(
            true,
            node.receiver(),
            csend,
            node.read_name().as_slice(),
            &node.value(),
        );
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        let csend = node.is_safe_navigation();
        self.index_shorthand(
            false,
            node.receiver(),
            csend,
            node.arguments(),
            node.block(),
            &node.value(),
        );
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        let csend = node.is_safe_navigation();
        self.index_shorthand(
            true,
            node.receiver(),
            csend,
            node.arguments(),
            node.block(),
            &node.value(),
        );
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        let csend = node.is_safe_navigation();
        self.index_shorthand(
            true,
            node.receiver(),
            csend,
            node.arguments(),
            node.block(),
            &node.value(),
        );
    }

    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        let ev = Ev::Masgn {
            miscount: masgn_miscount(&node.lefts(), &node.rest(), &node.rights()),
        };
        self.sink.enter(&ev);
        visit_multi_write_node(self, node);
        self.sink.leave(&ev);
    }

    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        let recv = node.receiver();
        let send = Ev::Send(SendEv {
            csend: node.is_safe_navigation(),
            name: node.name().as_slice(),
            recv: Some(&recv),
            has_args: false,
            setter: false,
        });
        self.sink.enter(&send);
        self.visit(&recv);
        self.sink.leave(&send);
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        let recv = node.receiver();
        let args = node.arguments();
        let block = node.block();
        let has_args = args.as_ref().is_some_and(|a| !a.arguments().is_empty()) || block.is_some();
        let send = Ev::Send(SendEv {
            csend: node.is_safe_navigation(),
            name: b"[]=",
            recv: Some(&recv),
            has_args,
            setter: false,
        });
        self.sink.enter(&send);
        self.visit(&recv);
        self.visit_args(&args);
        if let Some(b) = &block {
            self.block_pass(b, false);
        }
        self.sink.leave(&send);
    }

    // Parameters.

    fn visit_required_parameter_node(&mut self, node: &RequiredParameterNode<'pr>) {
        self.param(Some(node.name()));
    }

    fn visit_optional_parameter_node(&mut self, node: &OptionalParameterNode<'pr>) {
        self.visit(&node.value());
        self.param(Some(node.name()));
    }

    fn visit_rest_parameter_node(&mut self, node: &RestParameterNode<'pr>) {
        self.param(node.name());
    }

    fn visit_required_keyword_parameter_node(&mut self, node: &RequiredKeywordParameterNode<'pr>) {
        self.param(Some(node.name()));
    }

    fn visit_optional_keyword_parameter_node(&mut self, node: &OptionalKeywordParameterNode<'pr>) {
        self.visit(&node.value());
        self.param(Some(node.name()));
    }

    fn visit_keyword_rest_parameter_node(&mut self, node: &KeywordRestParameterNode<'pr>) {
        self.param(node.name());
    }

    fn visit_block_parameter_node(&mut self, node: &BlockParameterNode<'pr>) {
        self.param(node.name());
    }

    fn visit_block_local_variable_node(&mut self, node: &BlockLocalVariableNode<'pr>) {
        self.param(Some(node.name()));
    }
}

fn var_asgn(kind: &[u8], name: &[u8]) -> Ev<'static, 'static> {
    let mut key = kind.to_vec();
    key.push(b':');
    key.extend_from_slice(name);
    Ev::VarAsgn { key }
}

/// `PerceivedComplexity#simple_in_pattern?`: no guard, and the pattern is
/// a literal or a constant.
fn simple_in_pattern(pattern: &Node<'_>) -> bool {
    matches!(
        pattern,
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
            // Parser has `__ENCODING__` as (const (const nil :Encoding) :UTF_8).
            | Node::SourceEncodingNode { .. }
            | Node::ConstantReadNode { .. }
            | Node::ConstantPathNode { .. }
    )
}

/// `RepeatedCsendDiscount`: the first `&.` on a local variable counts, later
/// ones on the same variable do not until it is assigned again.
#[derive(Default)]
pub struct CsendMemo {
    seen: HashSet<Vec<u8>>,
}

impl CsendMemo {
    /// `discount_for_repeated_csend?` for a csend with this receiver.
    pub fn repeated(&mut self, recv: Option<&Node<'_>>, ruby34: bool) -> bool {
        let name: &[u8] = match recv {
            Some(Node::LocalVariableReadNode { .. }) => recv
                .unwrap()
                .as_local_variable_read_node()
                .unwrap()
                .name()
                .as_slice(),
            Some(Node::ItLocalVariableReadNode { .. }) if ruby34 => b"it",
            _ => return false,
        };
        !self.seen.insert(name.to_vec())
    }

    /// `reset_on_lvasgn`.
    pub fn reset(&mut self, name: &[u8]) {
        self.seen.remove(name);
    }
}

// Scoring.

/// CyclomaticComplexity (`perceived: false`) or PerceivedComplexity.
pub struct CyclomaticScore {
    pub perceived: bool,
    pub ruby34: bool,
    pub score: u32,
    csend: CsendMemo,
}

impl<'pr> Sink<'pr> for CyclomaticScore {
    fn enter(&mut self, ev: &Ev<'_, 'pr>) {
        let p = self.perceived;
        self.score += match ev {
            Ev::Lvasgn { name } => {
                self.csend.reset(name);
                0
            }
            Ev::If { perceived, .. } => {
                if p {
                    *perceived
                } else {
                    1
                }
            }
            Ev::Loop | Ev::For | Ev::Rescue | Ev::AndOr => 1,
            Ev::Block { iterating } | Ev::BlockPass { iterating } => *iterating as u32,
            Ev::When | Ev::InPattern => !p as u32,
            Ev::Case { score } | Ev::CaseMatch { score } => {
                if p {
                    *score
                } else {
                    0
                }
            }
            Ev::Shorthand { cond, .. } => *cond as u32,
            Ev::Send(s) if s.csend => !self.csend.repeated(s.recv, self.ruby34) as u32,
            _ => 0,
        };
    }

    fn leave(&mut self, _ev: &Ev<'_, 'pr>) {}
}

/// The attributes `RepeatedAttributeDiscount` has seen: a tree of method
/// names under root keys (`self`, which an absent receiver shares, a
/// variable, or a constant).
#[derive(Default)]
struct Tree(HashMap<Vec<u8>, Tree>);

/// `AbcSizeCalculator` (with `RepeatedAttributeDiscount` when `discount`).
pub struct AbcScore<'c> {
    ctx: &'c Ctx<'c>,
    discount: bool,
    known: Tree,
    csend: CsendMemo,
    pub a: u64,
    pub b: u64,
    pub c: u64,
}

impl<'c> AbcScore<'c> {
    pub fn new(ctx: &'c Ctx<'c>, discount: bool) -> Self {
        let mut known = Tree::default();
        known.0.insert(b"self".to_vec(), Tree::default());
        AbcScore {
            ctx,
            discount,
            known,
            csend: CsendMemo::default(),
            a: 0,
            b: 0,
            c: 0,
        }
    }

    /// `find_attributes` for an expression: its root key and the
    /// attribute names from the root outwards, or `None` when it does not
    /// end in a root.
    fn path(&self, node: Option<&Node<'_>>) -> Option<Vec<Vec<u8>>> {
        let Some(node) = node else {
            return Some(vec![b"self".to_vec()]);
        };
        let key = |kind: &[u8], name: &[u8]| {
            let mut k = kind.to_vec();
            k.push(b':');
            k.extend_from_slice(name);
            Some(vec![k])
        };
        match node {
            Node::CallNode { .. } => {
                let c = node.as_call_node().unwrap();
                // A call with arguments is not an attribute; one with a
                // block is a `block` node.
                if c.block().is_some() || c.arguments().is_some_and(|a| !a.arguments().is_empty()) {
                    return None;
                }
                let mut p = self.path(c.receiver().as_ref())?;
                p.push(c.name().as_slice().to_vec());
                Some(p)
            }
            Node::SelfNode { .. } => Some(vec![b"self".to_vec()]),
            Node::ItLocalVariableReadNode { .. } => {
                if self.ctx.ruby34 {
                    key(b"l", b"it")
                } else {
                    Some(vec![b"self".to_vec(), b"it".to_vec()])
                }
            }
            Node::LocalVariableReadNode { .. } => key(
                b"l",
                node.as_local_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice(),
            ),
            Node::InstanceVariableReadNode { .. } => key(
                b"i",
                node.as_instance_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice(),
            ),
            Node::ClassVariableReadNode { .. } => key(
                b"c",
                node.as_class_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice(),
            ),
            Node::GlobalVariableReadNode { .. } => key(
                b"g",
                node.as_global_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice(),
            ),
            Node::ConstantReadNode { .. } | Node::ConstantPathNode { .. } => {
                let mut k = b"k:".to_vec();
                self.const_key(node, &mut k);
                Some(vec![k])
            }
            _ => None,
        }
    }

    /// A structural key for a `const` node (constants are compared with
    /// `eql?`, i.e. by structure); a scope that is not a constant is keyed
    /// by its source.
    fn const_key(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        match node {
            Node::ConstantReadNode { .. } => {
                out.extend_from_slice(b"(nil)::");
                out.extend_from_slice(node.as_constant_read_node().unwrap().name().as_slice());
            }
            Node::ConstantPathNode { .. } => {
                let c = node.as_constant_path_node().unwrap();
                out.push(b'(');
                match c.parent() {
                    None => out.extend_from_slice(b"cbase"),
                    Some(p) => self.const_key(&p, out),
                }
                out.extend_from_slice(b")::");
                out.extend_from_slice(c.name().map(|n| n.as_slice()).unwrap_or(b""));
            }
            _ => {
                let loc = node.location();
                out.extend_from_slice(b"expr:");
                out.extend_from_slice(&self.ctx.src[loc.start() as usize..loc.end() as usize]);
            }
        }
    }

    fn lookup(&mut self, path: &[Vec<u8>]) -> Option<&mut Tree> {
        let mut cur = &mut self.known;
        for k in path {
            cur = cur.0.get_mut(k)?;
        }
        Some(cur)
    }

    /// `discount_repeated_attribute?` for an attribute call at `path`.
    fn repeated_attribute(&mut self, path: Vec<Vec<u8>>) -> bool {
        let mut cur = &mut self.known;
        let mut repeated = true;
        for k in path {
            if !cur.0.contains_key(&k) {
                repeated = false;
            }
            cur = cur.0.entry(k).or_default();
        }
        repeated
    }

    /// Deletes `name` under the receiver's attributes, if they are known.
    fn forget(&mut self, recv: Option<&Node<'_>>, name: &[u8]) {
        if let Some(p) = self.path(recv)
            && let Some(t) = self.lookup(&p)
        {
            t.0.remove(name);
        }
    }

    fn send(&mut self, s: &SendEv<'_, '_>) {
        if self.discount && s.setter {
            // `a.b = v` / `a[i] = v`: forget `b` / `[]` under `a`.
            let name = &s.name[..s.name.len().saturating_sub(1)];
            self.forget(s.recv, name);
        }
        if s.setter {
            self.a += 1;
        }
        if self.discount
            && !s.has_args
            && let Some(mut p) = self.path(s.recv)
        {
            p.push(s.name.to_vec());
            if self.repeated_attribute(p) {
                return;
            }
        }
        if comparison(s.name) {
            self.c += 1;
        } else {
            self.b += 1;
            if s.csend && !self.csend.repeated(s.recv, self.ctx.ruby34) {
                self.c += 1;
            }
        }
    }
}

impl<'c, 'pr> Sink<'pr> for AbcScore<'c> {
    fn enter(&mut self, _ev: &Ev<'_, 'pr>) {}

    fn leave(&mut self, ev: &Ev<'_, 'pr>) {
        match ev {
            Ev::Send(s) => self.send(s),
            Ev::Yield => self.b += 1,
            Ev::Lvasgn { name } => {
                if self.discount {
                    let mut k = b"l:".to_vec();
                    k.extend_from_slice(name);
                    if let Some(t) = self.known.0.get_mut(&k) {
                        t.0.clear();
                    }
                }
                self.csend.reset(name);
                if capturing(name) {
                    self.a += 1;
                }
            }
            Ev::VarAsgn { key } => {
                if self.discount
                    && let Some(t) = self.known.0.get_mut(key)
                {
                    t.0.clear();
                }
                self.a += 1;
            }
            Ev::Casgn => self.a += 1,
            Ev::Arg { capturing } => self.a += *capturing as u64,
            Ev::Masgn { miscount } => self.a += *miscount as u64,
            Ev::Shorthand {
                cond,
                miscount,
                update,
            } => {
                if self.discount
                    && let Some((recv, name)) = update
                {
                    self.forget(*recv, name);
                }
                self.a += *miscount as u64;
                self.c += *cond as u64;
            }
            Ev::For => {
                self.a += 1;
                self.c += 1;
            }
            Ev::If { else_kw, .. } => self.c += 1 + *else_kw as u64,
            Ev::Loop | Ev::Rescue | Ev::When | Ev::InPattern | Ev::AndOr => self.c += 1,
            Ev::Block { iterating } | Ev::BlockPass { iterating } => self.c += *iterating as u64,
            Ev::Case { .. } | Ev::CaseMatch { .. } => {}
        }
    }
}

// The cops.

/// Which of the three cops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    AbcSize,
    Cyclomatic,
    Perceived,
}

/// The `Max` of a cop: an Integer or a Float, or a value `complexity >
/// max` raises on (`ArgumentError`, named as its message names it).
#[derive(Clone, Copy, Debug)]
enum Max {
    Int(i64),
    Float(f64),
    Bad(&'static str),
}

impl Max {
    fn as_f64(self) -> f64 {
        match self {
            Max::Int(i) => i as f64,
            Max::Float(f) => f,
            Max::Bad(_) => unreachable!("checked before scoring"),
        }
    }
}

pub struct Configured {
    kind: Kind,
    name: &'static str,
    max: Max,
    allowed: AllowedMethods,
    /// AbcSize: `!cop_config['CountRepeatedAttributes']`.
    discount: bool,
}

pub fn configure(
    kind: Kind,
    name: &'static str,
    cop_config: &CopConfig,
    _config: &Config,
) -> Result<Box<dyn crate::cops::ConfiguredCop>, String> {
    use crate::config::value::Value;
    let max = match cop_config.get("Max") {
        Some(Value::Int(i)) => Max::Int(*i),
        Some(Value::Float(f)) if kind == Kind::AbcSize && f.is_finite() => Max::Float(*f),
        // The cyclomatic cops print a Float `Max` with `%d` (truncated).
        Some(Value::Float(f)) if f.is_finite() && f.abs() < 1e15 => Max::Float(*f),
        None | Some(Value::Nil) => Max::Bad("nil"),
        Some(Value::Bool(true)) => Max::Bad("true"),
        Some(Value::Bool(false)) => Max::Bad("false"),
        Some(Value::Str(_)) => Max::Bad("String"),
        Some(Value::Array(_)) => Max::Bad("Array"),
        Some(Value::Hash(_)) => Max::Bad("Hash"),
        other => return Err(format!("unsupported Max {other:?}")),
    };
    let allowed = AllowedMethods::from_config(cop_config)?;
    let discount = !cop_config
        .get("CountRepeatedAttributes")
        .is_some_and(|v| v.truthy());
    Ok(Box::new(Configured {
        kind,
        name,
        max,
        allowed,
        discount,
    }))
}

impl crate::cops::ConfiguredCop for Configured {
    fn investigate(&self, file: &crate::cops::FileContext<'_>) -> Vec<Offense> {
        let ctx = Ctx {
            src: &file.source.raw,
            ruby34: file.config.it_block(),
            prism: file.config.parser_engine() == "parser_prism",
            legacy_static_regexp: file.config.parser_engine() == "parser_whitequark"
                && file.config.target_ruby_version() < 3.3,
            path: file.path.as_os_str().as_encoded_bytes(),
        };
        let mut finder = Finder {
            cop: self,
            ctx: &ctx,
            source: file.source,
            offenses: vec![],
            seen: HashSet::new(),
            errors: vec![],
        };
        finder.visit(&file.parse.node());
        let idx = file.source.line_index();
        for (at, class, message) in finder.errors {
            let (line, column) = idx.line_col(at);
            file.cop_error(crate::cops::CopError {
                cop: self.name,
                line: Some(line as u64),
                column: Some(column as u64),
                class: class.into(),
                message,
            });
        }
        finder.offenses
    }
}

/// Finds the methods (`def`, `defs`, `define_method` blocks) and scores them.
struct Finder<'a> {
    cop: &'a Configured,
    ctx: &'a Ctx<'a>,
    /// Decodes method names: Parser's buffer is UTF-8 whatever the source
    /// encoding (`def laté` in a Latin-1 file is named `laté`).
    source: &'a crate::source::SourceFile,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
    /// Upstream's exceptions from `on_def`/`on_block`: the node's offset,
    /// the exception class and message.
    errors: Vec<(usize, &'static str, String)>,
}

/// A method name as upstream's Ruby string: Parser's value, and whether it
/// is `ASCII-8BIT` (else UTF-8, possibly broken: an escape such as
/// `"\xE9"` keeps its byte in a transcoded or UTF-8 file).
struct Name {
    bytes: Vec<u8>,
    binary: bool,
}

/// What `allowed_method?(name) || matches_allowed_pattern?(name)` gives.
enum Allowed {
    Yes,
    No,
    Raises(&'static str, &'static str),
}

impl Name {
    /// `allowed_method?(name) || matches_allowed_pattern?(name)` with
    /// Ruby's string semantics: a binary or broken name with non-ASCII bytes
    /// equals no (UTF-8) entry; matching a broken UTF-8 name raises, and so
    /// does matching a binary one against a fixed-encoding (non-ASCII)
    /// pattern, while an ASCII pattern matches a binary name byte by byte.
    fn allowed(&self, allowed: &AllowedMethods) -> Allowed {
        let yes = |b: bool| if b { Allowed::Yes } else { Allowed::No };
        if self.bytes.is_ascii() {
            let text = std::str::from_utf8(&self.bytes).expect("ASCII");
            return yes(allowed.allowed(text));
        }
        if !self.binary {
            return match std::str::from_utf8(&self.bytes) {
                Ok(text) => yes(allowed.allowed(text)),
                Err(_) if allowed.has_patterns() => {
                    Allowed::Raises("ArgumentError", "invalid byte sequence in UTF-8")
                }
                Err(_) => Allowed::No,
            };
        }
        // Each non-ASCII byte is its own character (a distinct private-use
        // code point, U+F780 + byte) that no ASCII pattern names, so `.`
        // and backreferences see one character per byte, as Ruby does on
        // an ASCII-8BIT string.
        let text: String = self
            .bytes
            .iter()
            .map(|&b| {
                if b < 0x80 {
                    b as char
                } else {
                    char::from_u32(0xF700 + b as u32).expect("private use")
                }
            })
            .collect();
        for re in allowed.patterns() {
            // A UTF-8 fixed-encoding regexp; a `/n` one is binary itself.
            let utf8_fixed = re.options & Regexp::NOENCODING == 0
                && (re.options & Regexp::FIXEDENCODING != 0
                    || Regexp::fixed_encoding(&re.source, re.options));
            if utf8_fixed {
                return Allowed::Raises(
                    "Encoding::CompatibilityError",
                    "incompatible encoding regexp match (UTF-8 regexp with ASCII-8BIT string)",
                );
            }
            if re.is_match(&text) {
                return Allowed::Yes;
            }
        }
        Allowed::No
    }

    /// The name as the message quotes it, with the message's state.
    fn quote(&self) -> (String, Option<crate::rstring::State>) {
        if self.binary && !self.bytes.is_ascii() {
            return (
                crate::rstring::spell(&self.bytes),
                Some(crate::rstring::State::FORMATTED_BINARY),
            );
        }
        match std::str::from_utf8(&self.bytes) {
            Ok(text) => (text.to_string(), None),
            Err(_) => (
                crate::rstring::spell(&self.bytes),
                Some(crate::rstring::State {
                    enc: crate::rstring::Enc::Utf8,
                    cr: None,
                }),
            ),
        }
    }
}

impl Finder<'_> {
    /// `on_def` / `on_block`: the allowed check comes first (it can raise,
    /// for an empty method too), then `check_complexity`.
    fn check(&mut self, name: Name, body: Option<Node<'_>>, begin: usize, end: usize) {
        match name.allowed(&self.cop.allowed) {
            Allowed::Yes => return,
            Allowed::No => {}
            Allowed::Raises(class, message) => {
                self.errors.push((begin, class, message.to_string()));
                return;
            }
        }
        let Some(body) = body else {
            return;
        };
        if let Max::Bad(other) = self.cop.max {
            // AbcSize's score is a Float, the cyclomatic cops' an Integer.
            let class = if self.cop.kind == Kind::AbcSize {
                "Float"
            } else {
                "Integer"
            };
            self.errors.push((
                begin,
                "ArgumentError",
                format!("comparison of {class} with {other} failed"),
            ));
            return;
        }
        let body = &body;
        let (name, message_state) = name.quote();
        let name = &name;
        let ruby34 = self.ctx.ruby34;
        let message = match self.cop.kind {
            Kind::AbcSize => {
                let mut score = AbcScore::new(self.ctx, self.cop.discount);
                Walker::new(&mut score, self.ctx).visit(body);
                let (a, b, c) = (score.a, score.b, score.c);
                let complexity = round2(((a * a + b * b + c * c) as f64).sqrt());
                if complexity <= self.cop.max.as_f64() {
                    return;
                }
                format!(
                    "Assignment Branch Condition size for `{name}` is too high. [<{a}, {b}, {c}> {}/{}]",
                    format_g4(complexity),
                    format_g4(self.cop.max.as_f64())
                )
            }
            Kind::Cyclomatic | Kind::Perceived => {
                let perceived = self.cop.kind == Kind::Perceived;
                let mut score = CyclomaticScore {
                    perceived,
                    ruby34,
                    score: 1,
                    csend: CsendMemo::default(),
                };
                Walker::new(&mut score, self.ctx).visit(body);
                let max = match self.cop.max {
                    Max::Int(max) if (score.score as i64) <= max => return,
                    Max::Int(max) => max,
                    Max::Float(max) if score.score as f64 <= max => return,
                    Max::Float(max) => max.trunc() as i64,
                    Max::Bad(_) => unreachable!("checked before scoring"),
                };
                let label = if perceived { "Perceived" } else { "Cyclomatic" };
                format!(
                    "{label} complexity for `{name}` is too high. [{}/{max}]",
                    score.score
                )
            }
        };
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: self.cop.name.to_string(),
            severity: Severity::Refactor,
            message,
            message_state,
            begin,
            end,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Finder<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        let loc = node.location();
        // Parser's name is the token (`def ~@` is `:~@`, not `:~`), in
        // its UTF-8 buffer; a binary source's bytes stay as they are.
        let token = node.name_loc().as_slice();
        let binary = self.source.encoding().is_binary();
        let bytes = if binary {
            token.to_vec()
        } else {
            self.source.decode_bytes(token).into_owned().into_bytes()
        };
        self.check(
            Name { bytes, binary },
            node.body(),
            loc.start() as usize,
            loc.end() as usize,
        );
        visit_def_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(name) = define_method_name(node, self.source, self.ctx)
            && let Some(block) = node.block().and_then(|b| b.as_block_node())
        {
            let loc = node.location();
            self.check(name, block.body(), loc.start() as usize, loc.end() as usize);
        }
        visit_call_node(self, node);
    }
}

/// `(any_block (send nil? :define_method ({sym str} $_)) _ _)`: the name
/// of a `define_method` call with a block and one plain symbol or
/// single-line string argument (`__FILE__` included: Parser has it as a
/// `str` of the file's path), as Parser has it: see [`literal_value`].
/// In a binary source the value is `ASCII-8BIT`, except that the Parser
/// gem makes a literal with a `\u` escape UTF-8 (Prism's translation does
/// not).
fn define_method_name(
    node: &CallNode<'_>,
    source: &crate::source::SourceFile,
    ctx: &Ctx<'_>,
) -> Option<Name> {
    let (src, path) = (ctx.src, ctx.path);
    let binary = |forced_utf8: bool| source.encoding().is_binary() && (ctx.prism || !forced_utf8);
    if node.receiver().is_some()
        || node.name().as_slice() != b"define_method"
        || !matches!(node.block(), Some(Node::BlockNode { .. }))
    {
        return None;
    }
    let args = node.arguments()?.arguments();
    if args.len() != 1 {
        return None;
    }
    let arg = args.iter().next()?;
    match &arg {
        Node::SymbolNode { .. } => {
            let s = arg.as_symbol_node().unwrap();
            let v = s.content_loc();
            if splits_lines(
                src,
                v.start() as usize,
                v.end() as usize,
                opening_interpolates(s.opening_loc()),
            ) {
                return None;
            }
            Some(Name {
                bytes: literal_value(source, src, &arg, s.unescaped()),
                binary: binary(s.is_forced_utf8_encoding()),
            })
        }
        Node::StringNode { .. } => {
            let s = arg.as_string_node().unwrap();
            let c = s.content_loc();
            if splits_lines(
                src,
                c.start() as usize,
                c.end() as usize,
                opening_interpolates(s.opening_loc()),
            ) {
                return None;
            }
            Some(Name {
                bytes: literal_value(source, src, &arg, s.unescaped()),
                binary: binary(s.is_forced_utf8_encoding()),
            })
        }
        Node::SourceFileNode { .. } => Some(Name {
            bytes: path.to_vec(),
            binary: false,
        }),
        _ => None,
    }
}

/// A `sym`/`str` literal's value as Parser has it. In a transcoded file
/// (Latin-1, Shift_JIS, ...) Parser lexes the source transcoded to UTF-8,
/// so a source character is UTF-8 in the value while an escape keeps its
/// bytes (`"\u00e9"` is `é` either way). Prism's value keeps the source
/// encoding and cannot tell the two apart, so the literal's source is
/// transcoded and parsed again on its own (as Naming/MethodName does).
fn literal_value(
    source: &crate::source::SourceFile,
    src: &[u8],
    node: &Node<'_>,
    unescaped: &[u8],
) -> Vec<u8> {
    if !source.encoding().transcodes() {
        return unescaped.to_vec();
    }
    let slice = |l: Location<'_>| &src[l.start() as usize..l.end() as usize];
    let mut snippet: Vec<u8> = Vec::new();
    if let Some(s) = node.as_string_node()
        && let Some(opening) = s.opening_loc()
        && opening.as_slice().starts_with(b"<<")
    {
        snippet.extend_from_slice(opening.as_slice());
        snippet.push(b'\n');
        snippet.extend_from_slice(slice(s.content_loc()));
        if let Some(closing) = s.closing_loc() {
            snippet.extend_from_slice(closing.as_slice());
        }
        snippet.push(b'\n');
    } else {
        snippet.extend_from_slice(slice(node.location()));
    }
    if snippet.is_ascii() {
        return unescaped.to_vec();
    }
    let text = source.decode_bytes(&snippet).into_owned();
    let result = ruby_prism::parse(text.as_bytes());
    result
        .node()
        .as_program_node()
        .and_then(|p| p.statements().body().iter().next())
        .and_then(|n| match n.as_string_node() {
            Some(s) => Some(s.unescaped().to_vec()),
            None => n.as_symbol_node().map(|s| s.unescaped().to_vec()),
        })
        .unwrap_or_else(|| source.decode_bytes(unescaped).into_owned().into_bytes())
}

pub(crate) fn opening_interpolates(opening: Option<Location<'_>>) -> bool {
    match opening {
        None => false,
        Some(o) => {
            let o = o.as_slice();
            !(o.starts_with(b"'")
                || o.starts_with(b":'")
                || o.starts_with(b"%q")
                || o.starts_with(b"%s")
                || (o.starts_with(b"<<") && o.contains(&b'\'')))
        }
    }
}

/// Whether Parser splits a literal with this content into one `str` per
/// line (making it a `dstr`/`dsym`): a newline before the last byte, other
/// than an escaped one in an interpolating literal.
pub(crate) fn splits_lines(src: &[u8], begin: usize, end: usize, interpolating: bool) -> bool {
    let content = &src[begin..end];
    let last = content.len().saturating_sub(1);
    let mut i = 0;
    while i < content.len() {
        match content[i] {
            b'\\' if interpolating => i += 2,
            b'\n' if i < last => return true,
            _ => i += 1,
        }
    }
    false
}

/// Ruby's `Float#round(2)` (`round_half_up` with the correction for
/// representation error).
fn round2(x: f64) -> f64 {
    let s = 100.0;
    let mut f = (x * s).round();
    if x > 0.0 && (f + 0.5) / s <= x {
        f += 1.0;
    }
    f / s
}

/// Ruby's `format('%.4g', v)` for a finite value.
///
/// Ruby's `BSD__dtoa` (missing/dtoa.c) first generates digits in floating
/// point. When what is left is within its error estimate of one half, it
/// sets `half` and rounds the last digit half-to-even: an odd digit is
/// bumped up there, an even one is redone exactly, where `half` keeps it
/// from being bumped up even when the exact value is above the tie, and
/// that branch does not trim trailing zeros. So `156.35` (156.3499...)
/// prints as `156.4`, `156.65` (156.6500...) as `156.6` and `260.05`
/// (260.0500...) as `260.0`. The values here have short representations,
/// so "within the error estimate of one half" is "the shortest
/// representation is exactly the tie". An integer at the tie takes the
/// small-integer path, which does not trim either (`10005.0` prints as
/// `1.000e+04`).
fn format_g4(v: f64) -> String {
    // A negative `Max` (`-1` prints as `-1`, `-0.0` as `-0`).
    if v.is_sign_negative() {
        return format!("-{}", format_g4(-v));
    }
    if v == 0.0 {
        return "0".to_string();
    }
    // Shortest representation, e.g. "1.5635e2".
    let sci = format!("{v:e}");
    let (mant, exp) = sci.split_once('e').unwrap();
    let mut exp: i32 = exp.parse().unwrap();
    let mut digits: Vec<u8> = mant.bytes().filter(u8::is_ascii_digit).collect();
    let mut trim = true;
    if digits.len() > 4 {
        let half = digits.len() == 5 && digits[4] == b'5';
        let odd = (digits[3] - b'0') % 2 == 1;
        let up = if half {
            if !odd {
                // Redone exactly: above the tie, the digits stay as they
                // are, untrimmed.
                let exact = format!("{v:.80e}");
                let exact: Vec<u8> = exact
                    .split_once('e')
                    .unwrap()
                    .0
                    .bytes()
                    .filter(u8::is_ascii_digit)
                    .collect();
                let tail_zero = exact[5..].iter().all(|&d| d == b'0');
                if exact[4] == b'5' && (!tail_zero || v.fract() == 0.0) {
                    // Above the tie (the bignum path's `roundoff` branch),
                    // or an integer at the tie (the small-integer path):
                    // neither trims.
                    trim = false;
                }
            }
            odd
        } else {
            digits[4] > b'5' || (digits[4] == b'5' && digits[5..].iter().any(|&d| d != b'0'))
        };
        digits.truncate(4);
        if up {
            let mut i = 3;
            loop {
                if digits[i] == b'9' {
                    digits[i] = b'0';
                    if i == 0 {
                        digits.insert(0, b'1');
                        digits.truncate(4);
                        exp += 1;
                        break;
                    }
                    i -= 1;
                } else {
                    digits[i] += 1;
                    break;
                }
            }
        }
    }
    while trim && digits.len() > 1 && digits.last() == Some(&b'0') {
        digits.pop();
    }
    let d = String::from_utf8(digits).unwrap();
    if !(-4..4).contains(&exp) {
        let sign = if exp < 0 { '-' } else { '+' };
        let (first, rest) = d.split_at(1);
        let mant = if rest.is_empty() {
            first.to_string()
        } else {
            format!("{first}.{rest}")
        };
        format!("{mant}e{sign}{:02}", exp.abs())
    } else if exp >= 0 {
        let int_len = exp as usize + 1;
        if d.len() <= int_len {
            format!("{d}{}", "0".repeat(int_len - d.len()))
        } else {
            format!("{}.{}", &d[..int_len], &d[int_len..])
        }
    } else {
        format!("0.{}{d}", "0".repeat((-exp - 1) as usize))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn g4_like_c() {
        assert_eq!(format_g4(17.0), "17");
        assert_eq!(format_g4(17.35), "17.35");
        assert_eq!(format_g4(123.25), "123.2");
        assert_eq!(format_g4(123.35), "123.4");
        assert_eq!(format_g4(1234.5), "1234");
        assert_eq!(format_g4(12345.0), "1.234e+04");
        assert_eq!(format_g4(0.5), "0.5");
        assert_eq!(format_g4(2.24), "2.24");
        assert_eq!(format_g4(9999.6), "1e+04");
        assert_eq!(format_g4(156.35), "156.4");
        assert_eq!(format_g4(156.65), "156.6");
        assert_eq!(format_g4(173.35), "173.4");
        assert_eq!(format_g4(0.45), "0.45");
        assert_eq!(format_g4(0.00012345), "0.0001234");
        assert_eq!(format_g4(0.00001), "1e-05");
        assert_eq!(format_g4(100.0), "100");
        assert_eq!(format_g4(17.5), "17.5");
        assert_eq!(format_g4(260.05), "260.0");
        assert_eq!(format_g4(260.45), "260.4");
        assert_eq!(format_g4(1000.5), "1000");
        assert_eq!(format_g4(123.75), "123.8");
        assert_eq!(format_g4(0.15), "0.15");
        assert_eq!(format_g4(10005.0), "1.000e+04");
        assert_eq!(format_g4(10004.0), "1e+04");
    }

    #[test]
    fn g4_keeps_the_sign() {
        assert_eq!(format_g4(-1.0), "-1");
        assert_eq!(format_g4(-0.5), "-0.5");
        assert_eq!(format_g4(-0.0), "-0");
        assert_eq!(format_g4(0.0), "0");
    }

    /// The messages of `kind` under `yml` for `src`.
    fn messages(kind: Kind, name: &'static str, yml: &str, src: &[u8]) -> Vec<String> {
        use crate::config::{ConfigOptions, ConfigStore};
        use crate::cops::{ConfiguredCop, FileContext};
        use std::sync::atomic::{AtomicUsize, Ordering};
        static N: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-method-complexity-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop = configure(kind, name, &config.for_badge_owned(name), &config).unwrap();
        let path = dir.join("t.rb");
        let source = crate::source::SourceFile::from_bytes(path.clone(), src.to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let offenses = cop.investigate(&file);
        let _ = std::fs::remove_dir_all(&dir);
        offenses.into_iter().map(|o| o.message).collect()
    }

    #[test]
    fn static_regexp_matches_in_abc_size() {
        let src = br#"def f(s); /#{"a"}/ =~ s; x ||= /#{("b")}/ =~ s; end"#;
        for (version, engine, expected) in [
            ("3.2", "parser_whitequark", "<1, 0, 1> 1.41"),
            ("3.3", "parser_whitequark", "<2, 2, 1> 3"),
            ("3.3", "parser_prism", "<2, 2, 1> 3"),
        ] {
            let yml = format!(
                "AllCops:\n  TargetRubyVersion: {version}\n  ParserEngine: {engine}\nMetrics/AbcSize:\n  Max: 0\n"
            );
            assert_eq!(
                messages(Kind::AbcSize, "Metrics/AbcSize", &yml, src),
                [format!(
                    "Assignment Branch Condition size for `f` is too high. [{expected}/0]"
                )],
                "{engine} {version}"
            );
        }
    }

    /// Parser's buffer is UTF-8 whatever the source encoding: `def lat\xE9`
    /// in a Latin-1 file is named `laté` (upstream 1.92.3's messages).
    #[test]
    fn latin1_method_names() {
        let src = b"# encoding: iso-8859-1\ndef lat\xe9\n  a if b\nend\n";
        let cases = [
            (
                Kind::AbcSize,
                "Metrics/AbcSize",
                "0",
                "Assignment Branch Condition size for `laté` is too high. [<0, 2, 1> 2.24/0]",
            ),
            (
                Kind::AbcSize,
                "Metrics/AbcSize",
                "-1",
                "Assignment Branch Condition size for `laté` is too high. [<0, 2, 1> 2.24/-1]",
            ),
            (
                Kind::AbcSize,
                "Metrics/AbcSize",
                "-0.0",
                "Assignment Branch Condition size for `laté` is too high. [<0, 2, 1> 2.24/-0]",
            ),
            (
                Kind::Cyclomatic,
                "Metrics/CyclomaticComplexity",
                "0",
                "Cyclomatic complexity for `laté` is too high. [2/0]",
            ),
            (
                Kind::Cyclomatic,
                "Metrics/CyclomaticComplexity",
                "-1",
                "Cyclomatic complexity for `laté` is too high. [2/-1]",
            ),
            (
                Kind::Perceived,
                "Metrics/PerceivedComplexity",
                "0",
                "Perceived complexity for `laté` is too high. [2/0]",
            ),
            (
                Kind::Perceived,
                "Metrics/PerceivedComplexity",
                "-1",
                "Perceived complexity for `laté` is too high. [2/-1]",
            ),
        ];
        for (kind, name, max, want) in cases {
            let yml = format!("AllCops:\n  NewCops: disable\n{name}:\n  Max: {max}\n");
            assert_eq!(messages(kind, name, &yml, src), [want], "{name} Max {max}");
        }
    }

    /// A `define_method` name is a literal's value: its source characters
    /// are transcoded, its escapes are not decoded again (`"\u00e9"` is
    /// `é`, not `Ã©`), and `AllowedMethods` sees the same name.
    #[test]
    fn latin1_define_method_names() {
        let src = b"# encoding: iso-8859-1\n\
            define_method(\"\\u00e9\") { a if b }\n\
            define_method(:\xe9x) { a if b }\n\
            define_method(\"\\u00e9y\") { a if b }\n\
            define_method('\xe9z') { a if b }\n";
        let name = "Metrics/CyclomaticComplexity";
        let yml = format!("AllCops:\n  NewCops: disable\n{name}:\n  Max: 0\n");
        assert_eq!(
            messages(Kind::Cyclomatic, name, &yml, src),
            [
                "Cyclomatic complexity for `é` is too high. [2/0]",
                "Cyclomatic complexity for `éx` is too high. [2/0]",
                "Cyclomatic complexity for `éy` is too high. [2/0]",
                "Cyclomatic complexity for `éz` is too high. [2/0]",
            ]
        );
        let yml = format!("{yml}  AllowedMethods: ['é', 'éx']\n");
        assert_eq!(
            messages(Kind::Cyclomatic, name, &yml, src),
            [
                "Cyclomatic complexity for `éy` is too high. [2/0]",
                "Cyclomatic complexity for `éz` is too high. [2/0]",
            ]
        );
    }

    #[test]
    fn round2_like_ruby() {
        assert_eq!(round2(5f64.sqrt()), 2.24);
        assert_eq!(round2(153f64.sqrt()), 12.37);
    }
}
