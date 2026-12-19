//! `Style/IdenticalConditionalBranches`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has `on_if`, `on_case` and `on_case_match` on
//! the Parser gem's AST. The Parser shapes it relies on, rebuilt from Prism:
//!
//! * Branches. `if`/`unless`/ternaries are Parser `if` nodes (`unless` with
//!   its bodies swapped in the raw children, which `expand_elses` reads with
//!   `*branch`), an `elsif` is an `if` in the else slot, and an `else` whose
//!   only statement is any `if`/`unless`/ternary/modifier is expanded too. A
//!   branch with several statements is an implicit `begin`, a parenthesized
//!   one (`(a; b)`, `(a)`, `()`) an explicit one: heads and tails are their
//!   first and last children (`nil` for `()`). A `case ... in` with an empty
//!   `else` has an `empty_else` branch, which matches nothing.
//! * Equality. `expressions.uniq` groups by `hash`/`eql?`: Parser `==`
//!   ([`parser_eq`]), stricter on complex literals, and for
//!   `parser_whitequark` the stale hash of a dedented `<<~` heredoc
//!   (`util::ParserEq`'s `stale_heredoc_hash`). `last_child_of_parent?` uses
//!   `==`, so a later sibling equal to the conditional counts as last.
//! * Parents. The Prism ancestors (kept by the visitor) are turned into the
//!   Parser ancestors (`frames`): implicit and explicit `begin`s, `kwbegin`,
//!   `rescue`/`resbody`/`ensure`, `block` around a call, assignments, ...,
//!   with each child's slot index, for `statement?`, `inline_form?`,
//!   `value_used?` and `last_child_of_parent?`.
//! * Assignments. `child_nodes.first` of an assignment is its value for
//!   `x = v` (not the variable), its target for `x += v`; `node_parts[0].to_s`
//!   is the name of a variable write, the S-expression of an op-assignment's
//!   target. A `case` without a subject raises `NoMethodError` (`nil.call_type?`
//!   / `nil.child_nodes`) once its heads are identical (or its identical
//!   expressions are assignments); reproduced as a cop error.
//!
//! The correction (unsafe) removes each expression (its whole lines, else
//! with a `;` separator or the spaces after it) and inserts the first one
//! before or after the conditional (or its assignment), unless the
//! conditional is not a statement or the hoisted expression would jump out
//! of a used value.

use super::nodes::{Id, Kind, NodeIndex};
use super::style_redundant_self_assignment::parser_eq;
use super::util::{ParserEq, literal_block, parser_args, whole_lines_removal};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, BlockNode, Node, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/IdenticalConditionalBranches";
pub const COP: super::Cop = super::Cop {
    native: Some(&IdenticalConditionalBranches),
    status: super::Status::Verified,
    notes: "zero diffs (offenses, -a, -A): spec corpus, 5 repos src/default, rubocop spec suite (-a/-A on its minicorpus); no options of its own, Safe/SafeAutoCorrect/AutoCorrect and TargetRubyVersion 3.4 on rails/discourse; adversarial inputs at 2.7 and 3.4 (if/elsif/else, unless, ternary, case/when, case/in, subject-less case, heads/tails, var/ivar/setter/index/op/multi/constant assignments in branches, assigned conditionals, heredocs, comments, `;` separators, directives, jump hoisting, blocks/numblock/it, rescue/ensure, CRLF, BOM, Latin-1, Shift_JIS, binary, __END__); subject-less `case` NoMethodError and whitequark stale `<<~` hash reproduced",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct IdenticalConditionalBranches;

impl super::NativeCop for IdenticalConditionalBranches {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters of its own. `Offense#correction_safe` is
        // `safe_autocorrect?` (`SafeAutoCorrect: false` by default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            engine: parser_eq::Engine::from_config(config),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
    engine: parser_eq::Engine,
    whitequark: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let path = file.path.as_os_str().as_bytes();
        let enc = file.source.encoding();
        let mut c = Checker {
            file,
            src: &file.source.raw,
            stack: vec![],
            eq: parser_eq::Options {
                source: &file.source.raw,
                path,
                engine: self.engine,
                forwarding: 0,
            },
            stale: self.whitequark.then(|| ParserEq {
                src: &file.source.raw,
                file_path: Some(path),
                fold_signed_numeric: true,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: true,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            }),
            seen: HashSet::new(),
            offenses: vec![],
        };
        c.walk(file.nodes());
        for o in &mut c.offenses {
            o.correction_safe = self.safe;
        }
        c.offenses
    }
}

const MSG_PREFIX: &str = "Move `";
const MSG_SUFFIX: &str = "` out of the conditional.";

/// A copy of a Prism node handle (Prism's node types are plain pointers
/// into the parse result, without `Clone`).
fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the
    // parse result's lifetime, and has no `Drop` impl; a bitwise copy is
    // just another handle to the same node.
    unsafe { std::ptr::read(n) }
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// The same Prism node (kind and location).
fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b) && range(a) == range(b)
}

fn within(b: &Node<'_>, outer: (usize, usize)) -> bool {
    let r = range(b);
    r.0 >= outer.0 && r.1 <= outer.1
}

fn stmts<'pr>(s: Option<StatementsNode<'pr>>) -> Vec<Node<'pr>> {
    s.map(|s| s.body().iter().collect()).unwrap_or_default()
}

/// The children of the Parser `begin` of a parenthesized expression.
fn paren_children<'pr>(p: &ruby_prism::ParenthesesNode<'pr>) -> Vec<Node<'pr>> {
    match p.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    }
}

/// A conditional branch as a Parser node.
enum Body<'pr> {
    /// One statement (a parenthesized one is an explicit `begin`).
    One(Node<'pr>),
    /// An implicit `begin` of two or more statements.
    Many(Vec<Node<'pr>>),
    /// `case ... in` with an empty `else`: `(empty_else)`.
    EmptyElse,
}

fn body<'pr>(s: Option<StatementsNode<'pr>>) -> Option<Body<'pr>> {
    let mut v = stmts(s);
    match v.len() {
        0 => None,
        1 => v.pop().map(Body::One),
        _ => Some(Body::Many(v)),
    }
}

impl<'pr> Body<'pr> {
    /// `begin_type?` children, or `None` when the branch is not a `begin`.
    fn begin_children(&self) -> Option<Vec<Node<'pr>>> {
        match self {
            Body::Many(v) => Some(v.iter().map(dup).collect()),
            Body::One(n) => n.as_parentheses_node().map(|p| paren_children(&p)),
            Body::EmptyElse => None,
        }
    }

    /// `head`/`tail`; `Err(())` stands for the `empty_else` node itself.
    fn end(&self, last: bool) -> Result<Option<Node<'pr>>, ()> {
        if let Body::EmptyElse = self {
            return Err(());
        }
        Ok(match self.begin_children() {
            Some(mut v) => {
                if last {
                    v.pop()
                } else if v.is_empty() {
                    None
                } else {
                    Some(v.swap_remove(0))
                }
            }
            None => match self {
                Body::One(n) => Some(dup(n)),
                _ => None,
            },
        })
    }

    fn single_child(&self) -> bool {
        self.begin_children().is_none_or(|v| v.len() == 1)
    }

    /// An `if` node (`elsif`, `unless`, ternary, modifier) standing alone.
    fn as_if(&self) -> Option<&Node<'pr>> {
        match self {
            Body::One(n) if n.as_if_node().is_some() || n.as_unless_node().is_some() => Some(n),
            _ => None,
        }
    }
}

/// `IfNode#else_branch` of a Prism `if`'s `subsequent`.
fn if_else<'pr>(sub: Option<Node<'pr>>) -> Option<Body<'pr>> {
    let sub = sub?;
    if sub.as_if_node().is_some() {
        return Some(Body::One(sub));
    }
    body(sub.as_else_node()?.statements())
}

/// `expand_elses`: `elsif` (and any `if` alone in an `else`) branches,
/// read as raw children (`_condition, elsif_branch, else_branch = *branch`).
fn expand_elses<'pr>(branch: Option<Body<'pr>>, out: &mut Vec<Option<Body<'pr>>>) {
    let Some(b) = branch else {
        out.push(None);
        return;
    };
    let Some(n) = b.as_if() else {
        out.push(Some(b));
        return;
    };
    if let Some(i) = n.as_if_node() {
        out.push(body(i.statements()));
        expand_elses(if_else(i.subsequent()), out);
    } else if let Some(u) = n.as_unless_node() {
        out.push(u.else_clause().and_then(|e| body(e.statements())));
        expand_elses(body(u.statements()), out);
    }
}

// ---------------------------------------------------------------------------
// Parser ancestors

/// The Parser type of an ancestor, as far as the cop distinguishes them.
#[derive(Clone, Copy, PartialEq, Debug)]
enum K {
    Begin {
        explicit: bool,
    },
    Kwbegin,
    Ensure,
    Rescue {
        modifier: bool,
    },
    Resbody {
        modifier: bool,
    },
    /// `block`, `numblock`, `itblock`.
    Block,
    /// `def`, `defs`.
    Def {
        endless: bool,
    },
    If {
        ternary: bool,
        modifier: bool,
    },
    /// `while`, `until`.
    While {
        modifier: bool,
    },
    /// `while_post`, `until_post`.
    WhilePost,
    Class,
    /// `module`, `sclass` (body at index 1).
    Module,
    When,
    InPattern,
    For,
    Case,
    CaseMatch,
    /// `ASSIGNMENTS`.
    Assign,
    /// The types `value_used?` looks through: `array`, `defined?`, `dstr`,
    /// `dsym`, `eflipflop`, `erange`, `hash`, `iflipflop`, `irange`, `pair`,
    /// `regexp`, `xstr`.
    Pass,
    Other,
}

/// A Parser child slot.
enum Slot<'pr> {
    Nil,
    /// A Parser node that is this Prism node.
    Node(Node<'pr>),
    /// A Parser node without a Prism node of its own (never a conditional).
    Synth,
}

fn slot_of<'pr>(v: &[Node<'pr>]) -> Slot<'pr> {
    match v.len() {
        0 => Slot::Nil,
        1 => Slot::Node(dup(&v[0])),
        _ => Slot::Synth,
    }
}

fn node_slots<'pr>(v: &[Node<'pr>]) -> Vec<Slot<'pr>> {
    v.iter().map(|n| Slot::Node(dup(n))).collect()
}

fn opt_slot<'pr>(n: Option<Node<'pr>>) -> Slot<'pr> {
    n.map_or(Slot::Nil, Slot::Node)
}

/// A body field (`def`, `class`, block): statements, or an implicit
/// `BeginNode` (a Parser `rescue`/`ensure`).
fn generic_body_slot<'pr>(b: &Option<Node<'pr>>) -> Slot<'pr> {
    match b {
        None => Slot::Nil,
        Some(n) => match n.as_statements_node() {
            Some(s) => slot_of(&stmts(Some(s))),
            None => Slot::Synth,
        },
    }
}

/// A Parser ancestor: its type, its Prism range (for assignments), its
/// child slots and the slot holding the path's next node.
struct Frame<'pr> {
    k: K,
    range: (usize, usize),
    slots: Vec<Slot<'pr>>,
    idx: usize,
}

/// Prism nodes with no Parser node of their own between a node and its
/// children.
fn wrapper(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::StatementsNode { .. }
            | Node::ElseNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::BlockNode { .. }
            | Node::RescueNode { .. }
            | Node::EnsureNode { .. }
    )
}

/// Direct Prism children of `a` with wrappers flattened.
fn kids<'pr>(a: &Node<'pr>) -> Vec<Node<'pr>> {
    struct Kids<'pr> {
        depth: usize,
        out: Vec<Node<'pr>>,
    }
    impl<'pr> Visit<'pr> for Kids<'pr> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.depth += 1;
            if self.depth == 2 {
                self.out.push(node);
            }
        }
        fn visit_branch_node_leave(&mut self) {
            self.depth -= 1;
        }
        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            if self.depth == 1 {
                self.out.push(node);
            }
        }
    }
    let mut k = Kids {
        depth: 0,
        out: vec![],
    };
    k.visit(a);
    let mut out = vec![];
    for n in k.out {
        if wrapper(&n) {
            out.extend(kids(&n));
        } else {
            out.push(n);
        }
    }
    out
}

/// The value of an assignment (`ASSIGNMENTS`), and whether it is one.
fn write_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! v {
        ($($m:ident),*) => {
            $(if let Some(x) = n.$m() { return Some(x.value()); })*
        };
    }
    v!(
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
        as_index_and_write_node
    );
    None
}

fn pass_kind(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::KeywordHashNode { .. }
            | Node::AssocNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::DefinedNode { .. }
            | Node::RangeNode { .. }
            | Node::FlipFlopNode { .. }
    )
}

/// Pushes `k` with `slots`, pointing at `b` (appended when not found).
fn push_at<'pr>(
    out: &mut Vec<Frame<'pr>>,
    k: K,
    range: (usize, usize),
    mut slots: Vec<Slot<'pr>>,
    b: &Node<'pr>,
) {
    let idx = slots
        .iter()
        .position(|s| matches!(s, Slot::Node(n) if same(n, b)))
        .unwrap_or_else(|| {
            slots.push(Slot::Node(dup(b)));
            slots.len() - 1
        });
    out.push(Frame {
        k,
        range,
        slots,
        idx,
    });
}

/// Whether `b` is one of `v`; pushes the implicit `begin` of two or more.
fn push_stmts<'pr>(out: &mut Vec<Frame<'pr>>, v: &[Node<'pr>], b: &Node<'pr>) -> bool {
    let Some(pos) = v.iter().position(|n| same(n, b)) else {
        return false;
    };
    if v.len() >= 2 {
        out.push(Frame {
            k: K::Begin { explicit: false },
            range: (0, 0),
            slots: node_slots(v),
            idx: pos,
        });
    }
    true
}

/// A body field holding `b`: statements (maybe an implicit `begin`) or
/// the `BeginNode` itself.
fn push_generic_body<'pr>(out: &mut Vec<Frame<'pr>>, body: &Option<Node<'pr>>, b: &Node<'pr>) {
    if let Some(s) = body.as_ref().and_then(|n| n.as_statements_node()) {
        push_stmts(out, &stmts(Some(s)), b);
    }
}

fn in_body(body: &Option<Node<'_>>, b: &Node<'_>) -> bool {
    body.as_ref().is_some_and(|n| within(b, range(n)))
}

fn src_range(s: &Option<StatementsNode<'_>>) -> Option<(usize, usize)> {
    s.as_ref()
        .map(|s| (s.location().start() as usize, s.location().end() as usize))
}

fn in_stmts(s: &Option<StatementsNode<'_>>, b: &Node<'_>) -> bool {
    src_range(s).is_some_and(|r| within(b, r))
}

/// The `block` frames of a call-like node with a literal block, when `b`
/// is inside the block (its parameters or body). `false` when it is not.
fn push_block<'pr>(
    out: &mut Vec<Frame<'pr>>,
    a: &Node<'pr>,
    blk: &BlockNode<'pr>,
    b: &Node<'pr>,
) -> bool {
    let bl = blk.location();
    if !within(b, (bl.start() as usize, bl.end() as usize)) {
        return false;
    }
    let body = blk.body();
    let slots = vec![Slot::Synth, Slot::Synth, generic_body_slot(&body)];
    let idx = if in_body(&body, b) { 2 } else { 1 };
    out.push(Frame {
        k: K::Block,
        range: range(a),
        slots,
        idx,
    });
    if idx == 2 {
        push_generic_body(out, &body, b);
    }
    true
}

/// The Parser frames between the Prism node `a` and its descendant `b`
/// (with only wrappers between them). `prev` is `a`'s Prism parent.
fn pair_frames<'pr>(
    a: &Node<'pr>,
    b: &Node<'pr>,
    prev: Option<&Node<'pr>>,
    out: &mut Vec<Frame<'pr>>,
) {
    let ra = range(a);
    match a {
        Node::ProgramNode { .. } => {
            let p = a.as_program_node().expect("program");
            push_stmts(out, &stmts(Some(p.statements())), b);
        }
        Node::ParenthesesNode { .. } => {
            let p = a.as_parentheses_node().expect("parens");
            let v = paren_children(&p);
            push_at(out, K::Begin { explicit: true }, ra, node_slots(&v), b);
        }
        Node::EmbeddedStatementsNode { .. } => {
            let e = a.as_embedded_statements_node().expect("embedded");
            let v = stmts(e.statements());
            push_at(out, K::Begin { explicit: true }, ra, node_slots(&v), b);
        }
        Node::BeginNode { .. } => {
            begin_frames(&a.as_begin_node().expect("begin"), ra, b, out);
        }
        Node::RescueModifierNode { .. } => {
            let r = a.as_rescue_modifier_node().expect("rescue mod");
            let k = K::Rescue { modifier: true };
            let slots = vec![Slot::Node(r.expression()), Slot::Synth, Slot::Nil];
            if same(&r.expression(), b) {
                out.push(Frame {
                    k,
                    range: ra,
                    slots,
                    idx: 0,
                });
            } else {
                out.push(Frame {
                    k,
                    range: ra,
                    slots,
                    idx: 1,
                });
                out.push(Frame {
                    k: K::Resbody { modifier: true },
                    range: (0, 0),
                    slots: vec![Slot::Nil, Slot::Nil, Slot::Node(r.rescue_expression())],
                    idx: 2,
                });
            }
        }
        Node::IfNode { .. } | Node::UnlessNode { .. }
            if prev
                .and_then(|p| p.as_in_node())
                .is_some_and(|i| same(&i.pattern(), a)) =>
        {
            // A pattern guard: Parser's `if_guard`.
            out.push(Frame {
                k: K::Other,
                range: ra,
                slots: vec![Slot::Synth],
                idx: 0,
            });
        }
        Node::IfNode { .. } => {
            let i = a.as_if_node().expect("if");
            let ternary = i.if_keyword_loc().is_none();
            let modifier = i
                .if_keyword_loc()
                .is_some_and(|l| l.as_slice() == b"if" && i.end_keyword_loc().is_none());
            let k = K::If { ternary, modifier };
            let then_v = stmts(i.statements());
            let sub = i.subsequent();
            let (else_slot, else_v) = match &sub {
                None => (Slot::Nil, vec![]),
                Some(s) if s.as_if_node().is_some() => (Slot::Node(dup(s)), vec![]),
                Some(s) => {
                    let v = stmts(s.as_else_node().and_then(|e| e.statements()));
                    (slot_of(&v), v)
                }
            };
            let pred = i.predicate();
            let slots = vec![Slot::Node(dup(&pred)), slot_of(&then_v), else_slot];
            let idx = if same(&pred, b) {
                0
            } else if in_stmts(&i.statements(), b) {
                1
            } else {
                2
            };
            out.push(Frame {
                k,
                range: ra,
                slots,
                idx,
            });
            match idx {
                1 => {
                    push_stmts(out, &then_v, b);
                }
                2 => {
                    push_stmts(out, &else_v, b);
                }
                _ => {}
            }
        }
        Node::UnlessNode { .. } => {
            let u = a.as_unless_node().expect("unless");
            let modifier = u.end_keyword_loc().is_none();
            let k = K::If {
                ternary: false,
                modifier,
            };
            let body_v = stmts(u.statements());
            let else_v = stmts(u.else_clause().and_then(|e| e.statements()));
            let pred = u.predicate();
            let slots = vec![Slot::Node(dup(&pred)), slot_of(&else_v), slot_of(&body_v)];
            let idx = if same(&pred, b) {
                0
            } else if in_stmts(&u.statements(), b) {
                2
            } else {
                1
            };
            out.push(Frame {
                k,
                range: ra,
                slots,
                idx,
            });
            match idx {
                2 => {
                    push_stmts(out, &body_v, b);
                }
                1 => {
                    push_stmts(out, &else_v, b);
                }
                _ => {}
            }
        }
        Node::CaseNode { .. } | Node::CaseMatchNode { .. } => {
            let (pred, conds, else_clause, k) = match a.as_case_node() {
                Some(c) => (c.predicate(), c.conditions(), c.else_clause(), K::Case),
                None => {
                    let c = a.as_case_match_node().expect("case_match");
                    (c.predicate(), c.conditions(), c.else_clause(), K::CaseMatch)
                }
            };
            let mut slots = vec![];
            let mut idx = None;
            match &pred {
                Some(p) if same(p, b) => {
                    idx = Some(0);
                    slots.push(Slot::Node(dup(p)));
                }
                p => slots.push(p.as_ref().map_or(Slot::Nil, |p| Slot::Node(dup(p)))),
            }
            for c in conds.iter() {
                if same(&c, b) {
                    idx = Some(slots.len());
                }
                slots.push(Slot::Synth);
            }
            let else_v = stmts(else_clause.as_ref().and_then(|e| e.statements()));
            slots.push(match (&else_clause, k) {
                (Some(_), K::CaseMatch) if else_v.is_empty() => Slot::Synth,
                _ => slot_of(&else_v),
            });
            let last = slots.len() - 1;
            let idx = idx.unwrap_or(last);
            out.push(Frame {
                k,
                range: ra,
                slots,
                idx,
            });
            if idx == last {
                push_stmts(out, &else_v, b);
            }
        }
        Node::WhenNode { .. } => {
            let w = a.as_when_node().expect("when");
            let v = stmts(w.statements());
            let mut slots: Vec<Slot<'pr>> = w.conditions().iter().map(Slot::Node).collect();
            slots.push(slot_of(&v));
            let idx = if in_stmts(&w.statements(), b) {
                slots.len() - 1
            } else {
                w.conditions().iter().position(|c| same(&c, b)).unwrap_or(0)
            };
            let last = slots.len() - 1;
            out.push(Frame {
                k: K::When,
                range: ra,
                slots,
                idx,
            });
            if idx == last {
                push_stmts(out, &v, b);
            }
        }
        Node::InNode { .. } => {
            let i = a.as_in_node().expect("in");
            let v = stmts(i.statements());
            let pat = i.pattern();
            let guard = pat.as_if_node().is_some() || pat.as_unless_node().is_some();
            let slots = vec![
                Slot::Synth,
                if guard { Slot::Synth } else { Slot::Nil },
                slot_of(&v),
            ];
            let idx = if in_stmts(&i.statements(), b) {
                2
            } else if guard && same(&pat, b) {
                1
            } else {
                0
            };
            out.push(Frame {
                k: K::InPattern,
                range: ra,
                slots,
                idx,
            });
            if idx == 2 {
                push_stmts(out, &v, b);
            }
        }
        Node::WhileNode { .. } | Node::UntilNode { .. } => {
            let (pred, st, post, modifier) = match a.as_while_node() {
                Some(w) => (
                    w.predicate(),
                    w.statements(),
                    w.is_begin_modifier(),
                    w.end_keyword_loc().is_none(),
                ),
                None => {
                    let u = a.as_until_node().expect("until");
                    (
                        u.predicate(),
                        u.statements(),
                        u.is_begin_modifier(),
                        u.end_keyword_loc().is_none(),
                    )
                }
            };
            let k = if post {
                K::WhilePost
            } else {
                K::While { modifier }
            };
            let v = stmts(st);
            let slots = vec![Slot::Node(dup(&pred)), slot_of(&v)];
            let idx = if same(&pred, b) { 0 } else { 1 };
            out.push(Frame {
                k,
                range: ra,
                slots,
                idx,
            });
            if idx == 1 {
                push_stmts(out, &v, b);
            }
        }
        Node::ForNode { .. } => {
            let f = a.as_for_node().expect("for");
            let v = stmts(f.statements());
            let slots = vec![Slot::Synth, Slot::Node(f.collection()), slot_of(&v)];
            let idx = if same(&f.collection(), b) {
                1
            } else if in_stmts(&f.statements(), b) {
                2
            } else {
                0
            };
            out.push(Frame {
                k: K::For,
                range: ra,
                slots,
                idx,
            });
            if idx == 2 {
                push_stmts(out, &v, b);
            }
        }
        Node::DefNode { .. } => {
            let d = a.as_def_node().expect("def");
            let body = d.body();
            let mut slots = vec![];
            let mut idx = 0;
            if let Some(r) = d.receiver() {
                slots.push(Slot::Node(r));
            }
            if d.parameters()
                .is_some_and(|p| within(b, range(&p.as_node())))
            {
                idx = slots.len();
            }
            slots.push(Slot::Synth);
            if in_body(&body, b) {
                idx = slots.len();
            }
            slots.push(generic_body_slot(&body));
            let body_idx = slots.len() - 1;
            out.push(Frame {
                k: K::Def {
                    endless: d.equal_loc().is_some(),
                },
                range: ra,
                slots,
                idx,
            });
            if idx == body_idx {
                push_generic_body(out, &body, b);
            }
        }
        Node::ClassNode { .. } | Node::ModuleNode { .. } | Node::SingletonClassNode { .. } => {
            let (head, sup, body, k) = if let Some(c) = a.as_class_node() {
                (c.constant_path(), Some(c.superclass()), c.body(), K::Class)
            } else if let Some(m) = a.as_module_node() {
                (m.constant_path(), None, m.body(), K::Module)
            } else {
                let s = a.as_singleton_class_node().expect("sclass");
                (s.expression(), None, s.body(), K::Module)
            };
            let mut slots = vec![Slot::Node(dup(&head))];
            let mut idx = 0;
            if let Some(s) = sup {
                if s.as_ref().is_some_and(|s| same(s, b)) {
                    idx = 1;
                }
                slots.push(opt_slot(s));
            }
            if in_body(&body, b) {
                idx = slots.len();
            }
            slots.push(generic_body_slot(&body));
            let body_idx = slots.len() - 1;
            out.push(Frame {
                k,
                range: ra,
                slots,
                idx,
            });
            if idx == body_idx {
                push_generic_body(out, &body, b);
            }
        }
        Node::CallNode { .. } => {
            let c = a.as_call_node().expect("call");
            if let Some(blk) = literal_block(&c) {
                if push_block(out, a, &blk, b) {
                    return;
                }
                out.push(Frame {
                    k: K::Block,
                    range: ra,
                    slots: vec![Slot::Synth, Slot::Synth, Slot::Synth],
                    idx: 0,
                });
            }
            let mut v: Vec<Node<'pr>> = c.receiver().into_iter().collect();
            v.extend(parser_args(c.arguments(), c.block()));
            // A setter (`loc.operator`) is `assignment?`.
            let k = if c.equal_loc().is_some() && literal_block(&c).is_none() {
                K::Assign
            } else {
                K::Other
            };
            push_at(out, k, ra, node_slots(&v), b);
        }
        Node::SuperNode { .. } => {
            let s = a.as_super_node().expect("super");
            if let Some(blk) = s.block().and_then(|n| n.as_block_node()) {
                if push_block(out, a, &blk, b) {
                    return;
                }
                out.push(Frame {
                    k: K::Block,
                    range: ra,
                    slots: vec![Slot::Synth, Slot::Synth, Slot::Synth],
                    idx: 0,
                });
            }
            let v = parser_args(s.arguments(), s.block());
            push_at(out, K::Other, ra, node_slots(&v), b);
        }
        Node::ForwardingSuperNode { .. } => {
            let s = a.as_forwarding_super_node().expect("zsuper");
            if let Some(blk) = s.block()
                && push_block(out, a, &blk, b)
            {
                return;
            }
            push_at(out, K::Other, ra, vec![], b);
        }
        Node::LambdaNode { .. } => {
            let l = a.as_lambda_node().expect("lambda");
            let body = l.body();
            let idx = if in_body(&body, b) { 2 } else { 1 };
            out.push(Frame {
                k: K::Block,
                range: ra,
                slots: vec![Slot::Synth, Slot::Synth, generic_body_slot(&body)],
                idx,
            });
            if idx == 2 {
                push_generic_body(out, &body, b);
            }
        }
        _ => {
            if let Some(v) = write_value(a) {
                if same(&v, b) {
                    out.push(Frame {
                        k: K::Assign,
                        range: ra,
                        slots: vec![Slot::Synth, Slot::Node(v)],
                        idx: 1,
                    });
                } else {
                    // In the target (`foo[if ...] += 1`): `(op_asgn (send ...) ...)`.
                    out.push(Frame {
                        k: K::Assign,
                        range: ra,
                        slots: vec![Slot::Synth, Slot::Node(v)],
                        idx: 0,
                    });
                    let mut k = kids(a);
                    k.pop();
                    push_at(out, K::Other, (0, 0), node_slots(&k), b);
                }
                return;
            }
            let k = if pass_kind(a) { K::Pass } else { K::Other };
            push_at(out, k, ra, node_slots(&kids(a)), b);
        }
    }
}

/// The Parser frames of a `BeginNode` (`kwbegin`, `ensure`, `rescue`,
/// `resbody`) down to `b`.
fn begin_frames<'pr>(
    bn: &BeginNode<'pr>,
    ra: (usize, usize),
    b: &Node<'pr>,
    out: &mut Vec<Frame<'pr>>,
) {
    let body_v = stmts(bn.statements());
    let rescue = bn.rescue_clause();
    let ensure = bn.ensure_clause();
    let wrapped = rescue.is_some() || ensure.is_some();
    if bn.begin_keyword_loc().is_some() {
        if !wrapped {
            push_at(out, K::Kwbegin, ra, node_slots(&body_v), b);
            return;
        }
        out.push(Frame {
            k: K::Kwbegin,
            range: ra,
            slots: vec![Slot::Synth],
            idx: 0,
        });
    }
    if let Some(e) = &ensure {
        let ens_v = stmts(e.statements());
        let body_slot = if rescue.is_some() {
            Slot::Synth
        } else {
            slot_of(&body_v)
        };
        let in_ensure = in_stmts(&e.statements(), b);
        out.push(Frame {
            k: K::Ensure,
            range: (0, 0),
            slots: vec![body_slot, slot_of(&ens_v)],
            idx: if in_ensure { 1 } else { 0 },
        });
        if in_ensure {
            push_stmts(out, &ens_v, b);
            return;
        }
        if rescue.is_none() {
            push_stmts(out, &body_v, b);
            return;
        }
    }
    let Some(first) = rescue else {
        push_stmts(out, &body_v, b);
        return;
    };
    let mut clauses = vec![];
    let mut cur = Some(first);
    while let Some(r) = cur {
        cur = r.subsequent();
        clauses.push(r);
    }
    let else_v = stmts(bn.else_clause().and_then(|e| e.statements()));
    let mut slots = vec![slot_of(&body_v)];
    slots.extend(clauses.iter().map(|_| Slot::Synth));
    slots.push(slot_of(&else_v));
    let last = slots.len() - 1;
    let k = K::Rescue { modifier: false };
    if in_stmts(&bn.statements(), b) {
        out.push(Frame {
            k,
            range: (0, 0),
            slots,
            idx: 0,
        });
        push_stmts(out, &body_v, b);
        return;
    }
    for (i, r) in clauses.iter().enumerate() {
        let excs: Vec<Node<'pr>> = r.exceptions().iter().collect();
        let in_excs = excs.iter().any(|x| within(b, range(x)));
        let is_ref = r.reference().is_some_and(|x| same(&x, b));
        let in_body = in_stmts(&r.statements(), b);
        if !(in_excs || is_ref || in_body) {
            continue;
        }
        out.push(Frame {
            k,
            range: (0, 0),
            slots,
            idx: 1 + i,
        });
        let rb_v = stmts(r.statements());
        let rslots = vec![
            if excs.is_empty() {
                Slot::Nil
            } else {
                Slot::Synth
            },
            opt_slot(r.reference()),
            slot_of(&rb_v),
        ];
        let idx = if in_body {
            2
        } else if is_ref {
            1
        } else {
            0
        };
        out.push(Frame {
            k: K::Resbody { modifier: false },
            range: (0, 0),
            slots: rslots,
            idx,
        });
        if in_body {
            push_stmts(out, &rb_v, b);
        } else if in_excs {
            push_at(out, K::Pass, (0, 0), node_slots(&excs), b);
        }
        return;
    }
    out.push(Frame {
        k,
        range: (0, 0),
        slots,
        idx: last,
    });
    push_stmts(out, &else_v, b);
}

// ---------------------------------------------------------------------------
// Node helpers

/// `variable?`: `lvar`, `ivar`, `cvar`, `gvar`.
fn variable(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::LocalVariableReadNode { .. }
            | Node::InstanceVariableReadNode { .. }
            | Node::ClassVariableReadNode { .. }
            | Node::GlobalVariableReadNode { .. }
            | Node::ItLocalVariableReadNode { .. }
    )
}

/// The Parser child nodes of `n` that have a Prism node of their own
/// (enough to find its `variable?` children).
fn parser_child_nodes<'pr>(n: &Node<'pr>) -> Vec<Node<'pr>> {
    let single = |b: Option<Node<'pr>>| -> Vec<Node<'pr>> {
        match b.as_ref().and_then(|b| b.as_statements_node()) {
            Some(s) => {
                let v = stmts(Some(s));
                if v.len() == 1 { v } else { vec![] }
            }
            None => vec![],
        }
    };
    match n {
        Node::CallNode { .. } => {
            let c = n.as_call_node().expect("call");
            if let Some(blk) = literal_block(&c) {
                return single(blk.body());
            }
            let mut v: Vec<Node<'pr>> = c.receiver().into_iter().collect();
            v.extend(parser_args(c.arguments(), c.block()));
            v
        }
        Node::SuperNode { .. } => {
            let s = n.as_super_node().expect("super");
            if let Some(blk) = s.block().and_then(|b| b.as_block_node()) {
                return single(blk.body());
            }
            parser_args(s.arguments(), s.block())
        }
        Node::ForwardingSuperNode { .. } => {
            let s = n.as_forwarding_super_node().expect("zsuper");
            s.block().map_or(vec![], |blk| single(blk.body()))
        }
        Node::LambdaNode { .. } => single(n.as_lambda_node().expect("lambda").body()),
        Node::ParenthesesNode { .. } => paren_children(&n.as_parentheses_node().expect("parens")),
        Node::IfNode { .. } => {
            let i = n.as_if_node().expect("if");
            let mut v = vec![i.predicate()];
            v.extend(single(i.statements().map(|s| s.as_node())));
            match i.subsequent() {
                Some(s) if s.as_if_node().is_some() => v.push(s),
                Some(s) => {
                    v.extend(single(
                        s.as_else_node()
                            .and_then(|e| e.statements())
                            .map(|s| s.as_node()),
                    ));
                }
                None => {}
            }
            v
        }
        Node::UnlessNode { .. } => {
            let u = n.as_unless_node().expect("unless");
            let mut v = vec![u.predicate()];
            v.extend(single(
                u.else_clause()
                    .and_then(|e| e.statements())
                    .map(|s| s.as_node()),
            ));
            v.extend(single(u.statements().map(|s| s.as_node())));
            v
        }
        Node::MatchWriteNode { .. } => {
            let c = n.as_match_write_node().expect("match").call();
            let mut v: Vec<Node<'pr>> = c.receiver().into_iter().collect();
            v.extend(parser_args(c.arguments(), c.block()));
            v
        }
        Node::InterpolatedStringNode { .. }
        | Node::InterpolatedSymbolNode { .. }
        | Node::InterpolatedXStringNode { .. }
        | Node::InterpolatedRegularExpressionNode { .. } => kids(n)
            .into_iter()
            .map(|k| match k.as_embedded_variable_node() {
                Some(e) => e.variable(),
                None => k,
            })
            .collect(),
        _ => kids(n),
    }
}

/// What `check_branches` and `duplicated_expressions?` read of an
/// assignment: `child_nodes.first.source` (`None`: a text no variable's
/// source can equal), and for a setter `send` (not `csend`)
/// `head.receiver.source`; any other assignment compares
/// `node_parts[0].to_s` ([`Checker::node_parts0`]).
struct Asgn {
    lhs_source: Option<Vec<u8>>,
    send_receiver: Option<Option<Vec<u8>>>,
}

fn assignment<'pr>(n: &Node<'pr>, text: &dyn Fn(usize, usize) -> Vec<u8>) -> Option<Asgn> {
    let node_text = |n: &Node<'_>| {
        let (b, e) = range(n);
        text(b, e)
    };
    // A setter `send` (`loc.operator`: `a.b = v`, `a[k] = v`) is an
    // assignment too: `child_nodes.first` is its receiver.
    if let Some(c) = n.as_call_node() {
        if c.equal_loc().is_none() || literal_block(&c).is_some() {
            return None;
        }
        let recv = c.receiver().map(|r| node_text(&r));
        let first = recv
            .clone()
            .or_else(|| parser_args(c.arguments(), c.block()).first().map(node_text));
        return Some(Asgn {
            lhs_source: first,
            send_receiver: (!c.is_safe_navigation()).then_some(recv),
        });
    }
    write_value(n)?;
    let lhs = |lhs_source| {
        Some(Asgn {
            lhs_source,
            send_receiver: None,
        })
    };
    macro_rules! value_first {
        ($($m:ident),*) => {
            $(if let Some(w) = n.$m() {
                return lhs(Some(node_text(&w.value())));
            })*
        };
    }
    // `(lvasgn :x value)`, `(casgn nil :X value)`: the value.
    value_first!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node
    );
    if let Some(w) = n.as_constant_path_write_node() {
        let t = w.target();
        return lhs(Some(match t.parent() {
            Some(p) => node_text(&p),
            // `(cbase)`.
            None => node_text(&t.as_node())[..2].to_vec(),
        }));
    }
    if let Some(m) = n.as_multi_write_node() {
        // The `mlhs`: its parentheses, else its targets.
        let mut ends: Vec<(usize, usize)> = m.lefts().iter().map(|t| range(&t)).collect();
        ends.extend(m.rest().map(|t| range(&t)));
        ends.extend(m.rights().iter().map(|t| range(&t)));
        let b = m
            .lparen_loc()
            .map(|l| l.start() as usize)
            .or_else(|| ends.iter().map(|r| r.0).min())
            .unwrap_or(0);
        let e = m
            .rparen_loc()
            .map(|l| l.end() as usize)
            .or_else(|| ends.iter().map(|r| r.1).max())
            .unwrap_or(b);
        return lhs(Some(text(b, e.max(b))));
    }
    macro_rules! name_first {
        ($($m:ident),*) => {
            $(if let Some(w) = n.$m() {
                let l = w.name_loc();
                return lhs(Some(text(l.start() as usize, l.end() as usize)));
            })*
        };
    }
    // `(op_asgn (lvasgn :x) :+ value)`: the target, just its name.
    name_first!(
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
        as_constant_and_write_node
    );
    // Constant path, call and index targets (`A::B`, `a.b`, `a[1]`): a
    // `::`, `.` or `[` is in the source, so it never equals a variable's.
    lhs(None)
}

/// The targets of a multiple assignment (or a parenthesized group) that
/// are `mlhs` children: `*x` is a `splat`, a trailing comma nothing.
fn mlhs_elements<'pr>(
    lefts: ruby_prism::NodeList<'pr>,
    rest: Option<Node<'pr>>,
    rights: ruby_prism::NodeList<'pr>,
) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = lefts.iter().collect();
    v.extend(rest.filter(|r| r.as_implicit_rest_node().is_none()));
    v.extend(rights.iter());
    v
}

/// A group `(x)` holding only another group: `((a, b))`.
fn sole_group<'pr>(
    lefts: &ruby_prism::NodeList<'pr>,
    rest: &Option<Node<'pr>>,
    rights: &ruby_prism::NodeList<'pr>,
) -> Option<ruby_prism::MultiTargetNode<'pr>> {
    if rest.is_some() || !rights.is_empty() || lefts.len() != 1 {
        return None;
    }
    lefts.iter().next()?.as_multi_target_node()
}

/// The lowering builds `mlhs` nesting as `Prism::Translation::Parser`
/// does; the Parser gem drops the `mlhs` of a group that only holds another
/// group (`((a, b)), c` is `(mlhs (mlhs a b) c)`, not three levels), and
/// for `(((a, b))) = v` every level, where the translation drops one.
fn whitequark_mlhs(m: &ruby_prism::MultiWriteNode<'_>, top: &mut parser_eq::Val) {
    let parser_eq::Val::Node(p) = top else {
        return;
    };
    let (lefts, rest, rights) = (m.lefts(), m.rest(), m.rights());
    if m.lparen_loc().is_some()
        && let Some(g) = sole_group(&lefts, &rest, &rights)
    {
        // The translation's top `mlhs` stands for `g` itself.
        let mut as_group = parser_eq::Val::Node(p.clone());
        collapse_group(&g, &mut as_group);
        if let parser_eq::Val::Node(q) = as_group {
            p.children = q.children;
        }
        return;
    }
    let elems = mlhs_elements(lefts, rest, rights);
    if elems.len() == p.children.len() {
        for (e, c) in elems.iter().zip(p.children.iter_mut()) {
            if let Some(g) = e.as_multi_target_node() {
                collapse_group(&g, c);
            }
        }
    }
}

/// `v` is the translation's `mlhs` for the group `g`: rewrite its nested
/// groups, then replace it by its only child when that is a group too.
fn collapse_group(g: &ruby_prism::MultiTargetNode<'_>, v: &mut parser_eq::Val) {
    let parser_eq::Val::Node(p) = v else {
        return;
    };
    let (lefts, rest, rights) = (g.lefts(), g.rest(), g.rights());
    let sole = sole_group(&lefts, &rest, &rights).is_some();
    let elems = mlhs_elements(lefts, rest, rights);
    if elems.len() != p.children.len() {
        return;
    }
    for (e, c) in elems.iter().zip(p.children.iter_mut()) {
        if let Some(inner) = e.as_multi_target_node() {
            collapse_group(&inner, c);
        }
    }
    if sole {
        let inner = p.children.remove(0);
        *v = inner;
    }
}

/// `AST::Node#to_s` (`to_sexp`) of a lowered Parser node, with
/// `Encoding.default_external` US-ASCII (no locale), as `inspect` escapes
/// non-ASCII text then.
fn to_sexp(v: &parser_eq::Val, indent: usize, out: &mut Vec<u8>) {
    use parser_eq::Val;
    match v {
        Val::Node(p) => {
            out.extend(std::iter::repeat_n(b' ', indent * 2));
            out.push(b'(');
            out.extend(p.ty.bytes().map(|b| if b == b'_' { b'-' } else { b }));
            for c in &p.children {
                if let Val::Node(_) = c {
                    out.push(b'\n');
                    to_sexp(c, indent + 1, out);
                } else {
                    out.push(b' ');
                    inspect(c, out);
                }
            }
            out.push(b')');
        }
        other => inspect(other, out),
    }
}

/// `inspect` of a non-node child.
fn inspect(v: &parser_eq::Val, out: &mut Vec<u8>) {
    use parser_eq::{Num, Val};
    match v {
        Val::Nil => out.extend_from_slice(b"nil"),
        Val::Node(_) => to_sexp(v, 0, out),
        Val::Sym(s) => {
            out.push(b':');
            if simple_symbol(s) {
                out.extend_from_slice(s);
            } else {
                inspect_str(s, out);
            }
        }
        Val::Str(s) => inspect_str(s, out),
        Val::Int(i) => out.extend_from_slice(i.to_string().as_bytes()),
        Val::Float(f) => out.extend_from_slice(float_to_s(*f).as_bytes()),
        Val::Rational(n, d) => out.extend_from_slice(format!("({n}/{d})").as_bytes()),
        Val::Complex(im) => {
            let (neg, body) = match im {
                Num::Int(i) => {
                    let s = i.to_string();
                    match s.strip_prefix('-') {
                        Some(r) => (true, r.to_string()),
                        None => (false, s),
                    }
                }
                Num::Float(f) => (f.is_sign_negative(), float_to_s(f.abs())),
                Num::Rational(n, d) => {
                    let s = n.to_string();
                    let (neg, n) = match s.strip_prefix('-') {
                        Some(r) => (true, r.to_string()),
                        None => (false, s),
                    };
                    (neg, format!("({n}/{d})*"))
                }
            };
            let sign = if neg { '-' } else { '+' };
            out.extend_from_slice(format!("(0{sign}{body}i)").as_bytes());
        }
    }
}

/// Symbols `Symbol#inspect` prints without quotes (ASCII only: with a
/// US-ASCII `default_external` other characters are escaped).
fn simple_symbol(s: &[u8]) -> bool {
    const OPS: &[&[u8]] = &[
        b"+", b"-", b"*", b"/", b"%", b"**", b"==", b"===", b"!=", b"=~", b"!~", b"!", b"~", b"+@",
        b"-@", b"[]", b"[]=", b"<<", b">>", b"<", b"<=", b">", b">=", b"<=>", b"&", b"|", b"^",
        b"`",
    ];
    if OPS.contains(&s) {
        return true;
    }
    let ident_start = |b: u8| b.is_ascii_alphabetic() || b == b'_';
    let ident = |s: &[u8]| {
        !s.is_empty()
            && ident_start(s[0])
            && s.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    };
    if let Some(r) = s.strip_prefix(b"@@") {
        return ident(r);
    }
    if let Some(r) = s.strip_prefix(b"@") {
        return ident(r);
    }
    if let Some(r) = s.strip_prefix(b"$") {
        return ident(r)
            || (!r.is_empty() && r.iter().all(u8::is_ascii_digit))
            || (r.len() == 1 && b"~*$?!@/\\;,.=:<>\"&`'+0_".contains(&r[0]))
            || (r.len() == 2 && r[0] == b'-' && (r[1].is_ascii_alphanumeric() || r[1] == b'_'));
    }
    match s.last() {
        Some(b'?' | b'!') => ident(&s[..s.len() - 1]),
        Some(b'=') => ident(&s[..s.len() - 1]),
        _ => ident(s),
    }
}

/// `String#inspect` of UTF-8 text with a US-ASCII `default_external`.
fn inspect_str(s: &[u8], out: &mut Vec<u8>) {
    out.push(b'"');
    let mut i = 0;
    while i < s.len() {
        let b = s[i];
        if b >= 0x80 {
            let len = match b {
                0xC2..=0xDF => 2,
                0xE0..=0xEF => 3,
                0xF0..=0xF4 => 4,
                _ => 0,
            };
            match s
                .get(i..i + len.max(1))
                .and_then(|c| std::str::from_utf8(c).ok())
                .and_then(|c| c.chars().next())
            {
                Some(c) if len > 0 => {
                    let cp = c as u32;
                    let esc = if cp > 0xFFFF {
                        format!("\\u{{{cp:X}}}")
                    } else {
                        format!("\\u{cp:04X}")
                    };
                    out.extend_from_slice(esc.as_bytes());
                    i += len;
                }
                _ => {
                    out.extend_from_slice(format!("\\x{b:02X}").as_bytes());
                    i += 1;
                }
            }
            continue;
        }
        match b {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            b'\t' => out.extend_from_slice(b"\\t"),
            0x0c => out.extend_from_slice(b"\\f"),
            0x0b => out.extend_from_slice(b"\\v"),
            0x08 => out.extend_from_slice(b"\\b"),
            0x07 => out.extend_from_slice(b"\\a"),
            0x1b => out.extend_from_slice(b"\\e"),
            b'#' if matches!(s.get(i + 1), Some(b'{' | b'$' | b'@')) => {
                out.extend_from_slice(b"\\#")
            }
            0..=0x1f | 0x7f => out.extend_from_slice(format!("\\u{b:04X}").as_bytes()),
            _ => out.push(b),
        }
        i += 1;
    }
    out.push(b'"');
}

/// `Float#to_s`.
fn float_to_s(f: f64) -> String {
    if f.is_nan() {
        return "NaN".into();
    }
    if f.is_infinite() {
        return if f > 0.0 { "Infinity" } else { "-Infinity" }.into();
    }
    if f == 0.0 {
        return if f.is_sign_negative() { "-0.0" } else { "0.0" }.into();
    }
    let sign = if f < 0.0 { "-" } else { "" };
    // Shortest round-trip digits and decimal exponent.
    let e = format!("{:e}", f.abs());
    let (mant, exp) = e.split_once('e').expect("exponent");
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let exp: i32 = exp.parse().expect("exponent");
    let decpt = exp + 1;
    let n = digits.len() as i32;
    let fixed = if decpt > 0 {
        decpt < n || decpt <= 15
    } else {
        decpt > -4
    };
    let body = if fixed {
        if decpt <= 0 {
            format!("0.{}{}", "0".repeat((-decpt) as usize), digits)
        } else if decpt >= n {
            format!("{}{}.0", digits, "0".repeat((decpt - n) as usize))
        } else {
            format!(
                "{}.{}",
                &digits[..decpt as usize],
                &digits[decpt as usize..]
            )
        }
    } else {
        let rest = if n > 1 { &digits[1..] } else { "0" };
        format!(
            "{}.{}e{}{:02}",
            &digits[..1],
            rest,
            if exp < 0 { '-' } else { '+' },
            exp.abs()
        )
    };
    format!("{sign}{body}")
}

/// `jump?`: a `return`/`break`/`next`/`redo`/`retry` outside blocks and
/// method definitions.
fn jump(n: &Node<'_>) -> bool {
    struct J {
        found: bool,
    }
    impl<'pr> Visit<'pr> for J {
        fn visit_return_node(&mut self, _: &ruby_prism::ReturnNode<'pr>) {
            self.found = true;
        }
        fn visit_break_node(&mut self, _: &ruby_prism::BreakNode<'pr>) {
            self.found = true;
        }
        fn visit_next_node(&mut self, _: &ruby_prism::NextNode<'pr>) {
            self.found = true;
        }
        fn visit_redo_node(&mut self, _: &ruby_prism::RedoNode<'pr>) {
            self.found = true;
        }
        fn visit_retry_node(&mut self, _: &ruby_prism::RetryNode<'pr>) {
            self.found = true;
        }
        fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
            if literal_block(node).is_none() && !self.found {
                ruby_prism::visit_call_node(self, node);
            }
        }
        fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
            if !node.block().is_some_and(|b| b.as_block_node().is_some()) && !self.found {
                ruby_prism::visit_super_node(self, node);
            }
        }
        fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
            if node.block().is_none() && !self.found {
                ruby_prism::visit_forwarding_super_node(self, node);
            }
        }
        fn visit_lambda_node(&mut self, _: &ruby_prism::LambdaNode<'pr>) {}
        fn visit_def_node(&mut self, _: &ruby_prism::DefNode<'pr>) {}
    }
    let mut j = J { found: false };
    j.visit(n);
    j.found
}

/// The `<<~` heredocs in `n`, in source order.
fn squiggly_heredocs<'pr>(n: &Node<'pr>) -> Vec<Node<'pr>> {
    struct H<'pr> {
        out: Vec<Node<'pr>>,
    }
    impl<'pr> Visit<'pr> for H<'pr> {
        fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
            if node
                .opening_loc()
                .is_some_and(|l| l.as_slice().starts_with(b"<<~"))
            {
                self.out.push(node.as_node());
            }
        }
        fn visit_interpolated_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedStringNode<'pr>,
        ) {
            if node
                .opening_loc()
                .is_some_and(|l| l.as_slice().starts_with(b"<<~"))
            {
                self.out.push(node.as_node());
            }
            ruby_prism::visit_interpolated_string_node(self, node);
        }
    }
    let mut h = H { out: vec![] };
    h.visit(n);
    h.out
}

/// Ruby's `String#strip`.
fn strip(s: &[u8]) -> &[u8] {
    let ws = |b: &u8| matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ');
    let start = s.iter().position(|b| !ws(b)).unwrap_or(s.len());
    let end = s.iter().rposition(|b| !ws(b)).map_or(start, |i| i + 1);
    &s[start..end.max(start)]
}

/// Stricter than Parser `==` where `hash` differs: complex literals with
/// imaginary parts of different classes.
fn strict_eq(a: &parser_eq::Val, b: &parser_eq::Val) -> bool {
    use parser_eq::{Num, Val};
    match (a, b) {
        (Val::Node(x), Val::Node(y)) => {
            x.ty == y.ty
                && x.children.len() == y.children.len()
                && x.children
                    .iter()
                    .zip(&y.children)
                    .all(|(p, q)| strict_eq(p, q))
        }
        (Val::Complex(x), Val::Complex(y)) => match (x, y) {
            (Num::Int(_), Num::Int(_))
            | (Num::Float(_), Num::Float(_))
            | (Num::Rational(..), Num::Rational(..)) => x == y,
            _ => false,
        },
        _ => a == b,
    }
}

// ---------------------------------------------------------------------------
// The checker

struct Checker<'f, 't, 'pr> {
    file: &'f super::FileContext<'t>,
    src: &'f [u8],
    /// The Prism ancestors visited through `visit` (the current node last).
    stack: Vec<Node<'pr>>,
    eq: parser_eq::Options<'f>,
    /// parser_whitequark: `uniq` sees stale hashes of `<<~` heredocs.
    stale: Option<ParserEq<'f>>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// Which callback, for the conditional's Parser shape.
enum Cond<'pr> {
    /// `if`/`unless`/ternary: `ternary?`, `then?`.
    If {
        node: Node<'pr>,
        ternary: bool,
        then: bool,
        condition: Node<'pr>,
    },
    /// `case`/`case ... in`, with its subject.
    Case {
        node: Node<'pr>,
        condition: Option<Node<'pr>>,
    },
}

impl<'pr> Cond<'pr> {
    fn node(&self) -> &Node<'pr> {
        match self {
            Cond::If { node, .. } | Cond::Case { node, .. } => node,
        }
    }

    fn condition(&self) -> Option<&Node<'pr>> {
        match self {
            Cond::If { condition, .. } => Some(condition),
            Cond::Case { condition, .. } => condition.as_ref(),
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Pos {
    After,
    Before,
}

/// An upstream exception: `NoMethodError` on `nil`.
struct NilError(&'static str);

impl<'f, 't, 'pr> Checker<'f, 't, 'pr> {
    /// `Range#source` as Parser's buffer holds it (transcoded from the
    /// magic-comment encoding, CRLF as LF, a binary file's raw bytes): for
    /// insertions, and for comparisons, where a lossy decoding would make
    /// different non-UTF-8 bytes equal.
    fn text(&self, b: usize, e: usize) -> Vec<u8> {
        let mut out = vec![];
        self.file.source.buffer_bytes(b, e, &mut out);
        out
    }

    fn node_text(&self, n: &Node<'_>) -> Vec<u8> {
        let (b, e) = range(n);
        self.text(b, e)
    }

    /// `node_parts[0].to_s` of an assignment: a variable's name (`Symbol`),
    /// "" for `nil` (`X = v`), else the node's S-expression (`(mlhs ...)`,
    /// `(lvasgn :x)` of `x += v`, `(const nil :A)` of `A::B = v`, ...).
    fn node_parts0(&self, head: &Node<'pr>) -> Vec<u8> {
        // A variable's name as the buffer holds it (Parser's `Symbol` is
        // transcoded like the source it is compared with), not Prism's raw
        // name bytes.
        let name_loc = head
            .as_local_variable_write_node()
            .map(|w| w.name_loc())
            .or_else(|| head.as_instance_variable_write_node().map(|w| w.name_loc()))
            .or_else(|| head.as_class_variable_write_node().map(|w| w.name_loc()))
            .or_else(|| head.as_global_variable_write_node().map(|w| w.name_loc()));
        if let Some(l) = name_loc {
            return self.text(l.start() as usize, l.end() as usize);
        }
        let parser_eq::Val::Node(mut p) = parser_eq::lower(&self.eq, head) else {
            return vec![];
        };
        if let (Some(m), true, Some(first)) = (
            head.as_multi_write_node(),
            self.stale.is_some(),
            p.children.first_mut(),
        ) {
            whitequark_mlhs(&m, first);
        }
        let mut out = vec![];
        match p.children.first() {
            None | Some(parser_eq::Val::Nil) => {}
            Some(parser_eq::Val::Sym(s)) => out.extend_from_slice(s),
            Some(parser_eq::Val::Str(s)) => out.extend_from_slice(s),
            Some(v) => to_sexp(v, 0, &mut out),
        }
        out
    }

    fn on_if(&mut self, node: &Node<'pr>) {
        let mut branches = vec![];
        let cond = if let Some(i) = node.as_if_node() {
            if i.if_keyword_loc().is_some_and(|l| l.as_slice() == b"elsif") {
                return;
            }
            branches.push(body(i.statements()));
            expand_elses(if_else(i.subsequent()), &mut branches);
            Cond::If {
                node: dup(node),
                ternary: i.if_keyword_loc().is_none(),
                then: i
                    .then_keyword_loc()
                    .is_some_and(|l| l.as_slice() == b"then"),
                condition: i.predicate(),
            }
        } else {
            let u = node.as_unless_node().expect("unless");
            branches.push(body(u.statements()));
            expand_elses(
                u.else_clause().and_then(|e| body(e.statements())),
                &mut branches,
            );
            Cond::If {
                node: dup(node),
                ternary: false,
                then: u
                    .then_keyword_loc()
                    .is_some_and(|l| l.as_slice() == b"then"),
                condition: u.predicate(),
            }
        };
        self.check_branches(&cond, branches);
    }

    fn on_case(&mut self, node: &Node<'pr>) {
        let (pred, conds, else_clause, matching) = match node.as_case_node() {
            Some(c) => (c.predicate(), c.conditions(), c.else_clause(), false),
            None => {
                let c = node.as_case_match_node().expect("case_match");
                (c.predicate(), c.conditions(), c.else_clause(), true)
            }
        };
        // `node.else? && node.else_branch`: an empty `else` is `nil` for
        // `case`, `(empty_else)` for `case ... in`.
        let Some(else_clause) = else_clause else {
            return;
        };
        let else_body = match body(else_clause.statements()) {
            Some(b) => b,
            None if matching => Body::EmptyElse,
            None => return,
        };
        let mut branches: Vec<Option<Body<'pr>>> = conds
            .iter()
            .map(|c| match c.as_when_node() {
                Some(w) => body(w.statements()),
                None => c.as_in_node().and_then(|i| body(i.statements())),
            })
            .collect();
        branches.push(Some(else_body));
        let cond = Cond::Case {
            node: dup(node),
            condition: pred,
        };
        self.check_branches(&cond, branches);
    }

    fn cop_error(&self, node: &Node<'_>, method: &str) {
        let (line, column) = self.file.source.line_index().line_col(range(node).0);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: "NoMethodError".into(),
            message: format!("undefined method `{method}' for nil"),
        });
    }

    fn check_branches(&mut self, cond: &Cond<'pr>, branches: Vec<Option<Body<'pr>>>) {
        if branches.iter().any(|b| b.is_none()) {
            return;
        }
        let branches: Vec<Body<'pr>> = branches.into_iter().flatten().collect();
        let tails: Vec<Result<Option<Node<'pr>>, ()>> =
            branches.iter().map(|b| b.end(true)).collect();
        match self.duplicated(cond, &tails) {
            Err(NilError(m)) => return self.cop_error(cond.node(), m),
            Ok(true) => self.check_expressions(cond, &tails, Pos::After),
            Ok(false) => {}
        }

        if branches.iter().any(|b| b.single_child()) && self.last_child_of_parent(cond.node()) {
            return;
        }

        let heads: Vec<Result<Option<Node<'pr>>, ()>> =
            branches.iter().map(|b| b.end(false)).collect();
        match self.duplicated(cond, &heads) {
            Err(NilError(m)) => return self.cop_error(cond.node(), m),
            Ok(false) => return,
            Ok(true) => {}
        }

        // `assignable_condition_value`.
        let Some(c) = cond.condition() else {
            return self.cop_error(cond.node(), "call_type?");
        };
        let condition_variable =
            if let Some(call) = c.as_call_node().filter(|c| literal_block(c).is_none()) {
                Some(match call.receiver() {
                    Some(r) => self.node_text(&r),
                    None => self.node_text(c),
                })
            } else if variable(c) {
                Some(self.node_text(c))
            } else {
                None
            };

        if let Ok(Some(head)) = &heads[0]
            && let Some(cv) = &condition_variable
        {
            let text = |b: usize, e: usize| self.text(b, e);
            if let Some(a) = assignment(head, &text) {
                // `head.send_type? ? head.receiver.source : head.node_parts[0].to_s`
                let assigned = match a.send_receiver {
                    Some(r) => r,
                    None => Some(self.node_parts0(head)),
                };
                if assigned.as_ref() == Some(cv) {
                    return;
                }
            }
        }

        self.check_expressions(cond, &heads, Pos::Before);
    }

    /// `duplicated_expressions?`.
    fn duplicated(
        &self,
        cond: &Cond<'pr>,
        exprs: &[Result<Option<Node<'pr>>, ()>],
    ) -> Result<bool, NilError> {
        // `expressions.uniq` then `one?`: the truthy elements (an
        // `empty_else` is one too) are all `eql?`.
        let mut truthy = exprs.iter().filter(|e| !matches!(e, Ok(None)));
        let Some(first) = truthy.next() else {
            return Ok(false);
        };
        let Ok(Some(first)) = first else {
            // An `empty_else` equals only itself; no other branch is one.
            return Ok(truthy.next().is_none());
        };
        let lowered = parser_eq::lower(&self.eq, first);
        for e in truthy {
            let Ok(Some(e)) = e else {
                return Ok(false);
            };
            if !self.uniq_eq(first, &lowered, e) {
                return Ok(false);
            }
        }
        // `unique_expressions.first`: `nil` when the first branch's is.
        let Ok(Some(ue)) = &exprs[0] else {
            return Ok(true);
        };
        let text = |b: usize, e: usize| self.text(b, e);
        let Some(a) = assignment(ue, &text) else {
            return Ok(true);
        };
        let Some(c) = cond.condition() else {
            return Err(NilError("child_nodes"));
        };
        let Some(lhs) = a.lhs_source else {
            return Ok(true);
        };
        Ok(!parser_child_nodes(c)
            .iter()
            .any(|n| variable(n) && self.node_text(n) == lhs))
    }

    /// `eql?` (with `hash`) of two expressions.
    fn uniq_eq(&self, a: &Node<'pr>, la: &parser_eq::Val, b: &Node<'pr>) -> bool {
        if !strict_eq(la, &parser_eq::lower(&self.eq, b)) {
            return false;
        }
        let Some(st) = &self.stale else {
            return true;
        };
        if !self.has_squiggly(a) && !self.has_squiggly(b) {
            return true;
        }
        // The heredocs' cached hashes: their pre-dedent `str` children.
        let fresh = ParserEq {
            stale_heredoc_hash: false,
            ..*st
        };
        let (ha, hb) = (squiggly_heredocs(a), squiggly_heredocs(b));
        let stale = |v: &[Node<'_>]| v.iter().any(|h| st.sexp(h) != fresh.sexp(h));
        if !stale(&ha) && !stale(&hb) {
            return true;
        }
        ha.len() == hb.len() && ha.iter().zip(&hb).all(|(x, y)| st.sexp(x) == st.sexp(y))
    }

    fn has_squiggly(&self, n: &Node<'_>) -> bool {
        let (b, e) = range(n);
        self.src[b..e].windows(3).any(|w| w == b"<<~")
    }

    /// The Prism ancestors of the current node, wrappers removed.
    fn path(&self) -> Vec<Node<'pr>> {
        self.stack.iter().filter(|n| !wrapper(n)).map(dup).collect()
    }

    /// The Parser ancestors of the current node (outermost first); with
    /// `only_parent`, just enough to end with its parent.
    fn frames(&self, only_parent: bool) -> Vec<Frame<'pr>> {
        let path = self.path();
        let mut out = vec![];
        let n = path.len();
        if n < 2 {
            return out;
        }
        let from = if only_parent { n - 2 } else { 0 };
        for k in from..n - 1 {
            let prev = k.checked_sub(1).map(|p| &path[p]);
            pair_frames(&path[k], &path[k + 1], prev, &mut out);
        }
        out
    }

    /// `last_child_of_parent?`: no parent, or the parent's last child node
    /// `==` the conditional.
    fn last_child_of_parent(&self, node: &Node<'pr>) -> bool {
        let frames = self.frames(true);
        let Some(p) = frames.last() else {
            return true;
        };
        let Some(last) = p.slots.iter().rposition(|s| !matches!(s, Slot::Nil)) else {
            return true;
        };
        if last == p.idx {
            return true;
        }
        match &p.slots[last] {
            Slot::Node(m) => parser_eq::lower(&self.eq, m) == parser_eq::lower(&self.eq, node),
            _ => false,
        }
    }

    /// `statement?` of the node whose parent is `frames[level]` (`None`: no
    /// parent).
    fn statement(frames: &[Frame<'pr>], level: Option<usize>) -> bool {
        let Some(level) = level else {
            return true;
        };
        let q = &frames[level];
        match q.k {
            K::Kwbegin | K::Block | K::Ensure => return true,
            K::Def { endless: true }
            | K::If { modifier: true, .. }
            | K::While { modifier: true }
            | K::Rescue { modifier: true }
            | K::Resbody { modifier: true } => return false,
            _ => {}
        }
        let last = q.slots.len() - 1;
        match q.k {
            K::Begin { .. } | K::Def { .. } | K::Rescue { .. } | K::Resbody { .. } => true,
            K::If { ternary, .. } => !ternary && q.idx != 0,
            K::Class | K::InPattern | K::For => q.idx == 2,
            K::Module | K::While { .. } => q.idx == 1,
            K::When | K::Case | K::CaseMatch => q.idx == last,
            _ => false,
        }
    }

    /// `value_used?` of the node whose parent is `frames[level]`.
    fn value_used(frames: &[Frame<'pr>], level: Option<usize>) -> bool {
        let Some(level) = level else {
            return false;
        };
        let p = &frames[level];
        let parent = level.checked_sub(1);
        match p.k {
            K::Pass | K::When => Self::value_used(frames, parent),
            K::Begin { .. } | K::Kwbegin => {
                p.idx == p.slots.len() - 1 && Self::value_used(frames, parent)
            }
            K::For => p.idx != 2 || Self::value_used(frames, parent),
            K::Case | K::If { .. } => p.idx == 0 || Self::value_used(frames, parent),
            K::While { .. } | K::WhilePost => p.idx == 0,
            _ => true,
        }
    }

    fn check_expressions(
        &mut self,
        cond: &Cond<'pr>,
        exprs: &[Result<Option<Node<'pr>>, ()>],
        pos: Pos,
    ) {
        let mut nodes = vec![];
        for e in exprs {
            match e {
                Ok(Some(n)) => nodes.push(dup(n)),
                _ => return,
            }
        }
        let node = cond.node();
        let frames = self.frames(false);
        let plevel = frames.len().checked_sub(1);
        let parent = plevel.map(|l| &frames[l]);
        let parent_assign = parent.is_some_and(|p| p.k == K::Assign);

        // `hoistable?`.
        let hoistable = match cond {
            Cond::If { ternary, then, .. } if *ternary || *then => false,
            _ => {
                if parent_assign {
                    Self::statement(&frames, plevel.and_then(|l| l.checked_sub(1)))
                } else {
                    Self::statement(&frames, plevel)
                }
            }
        };
        // `value_position?` (for `void_value_position?`).
        let value_position = match parent {
            None => false,
            Some(p) if p.k == K::Assign => true,
            Some(p) if matches!(p.k, K::Kwbegin | K::Begin { explicit: true }) => {
                Self::value_used(&frames, plevel)
            }
            Some(_) => false,
        };

        let mut inserted = false;
        for e in &nodes {
            let (b, en) = range(e);
            if !self.seen.insert((b, en)) {
                continue;
            }
            let source = self.file.source.quote(b, en);
            let message = format!("{MSG_PREFIX}{}{MSG_SUFFIX}", source.text);
            let mut corrector = None;
            if self.file.enabled_lines(COP_NAME, b, en)
                && hoistable
                && !(pos == Pos::After && value_position && jump(e))
            {
                let mut c = Corrector::new(self.src.len());
                let (rb, re) = self.removal_range(e);
                let mut ok = c.remove(rb, re).is_ok();
                if !inserted {
                    ok &= self.correct(&mut c, node, parent.filter(|_| parent_assign), e, pos);
                    inserted = true;
                }
                debug_assert!(ok, "corrector error");
                corrector = Some(c);
            }
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message,
                message_state: source.state(crate::rstring::State::FORMATTED_BINARY),
                begin: b,
                end: en,
                correctable: corrector.is_some(),
                corrector,
                ..Offense::default()
            });
        }
    }

    /// `correct_assignment` / `correct_no_assignment`.
    fn correct(
        &self,
        c: &mut Corrector,
        node: &Node<'pr>,
        assign: Option<&Frame<'pr>>,
        e: &Node<'pr>,
        pos: Pos,
    ) -> bool {
        let (nb, ne) = range(node);
        let (eb, ee) = range(e);
        let indent = |at: usize| " ".repeat(super::util::column(self.file.source, at));
        match assign {
            Some(p) => {
                let ind = indent(p.range.0);
                if pos == Pos::After {
                    let mut text = b"\n".to_vec();
                    text.extend_from_slice(ind.as_bytes());
                    text.extend(self.text(p.range.0, nb));
                    text.extend(self.text(eb, ee));
                    c.remove(p.range.0, nb).is_ok() && c.insert_after(nb, ne, text).is_ok()
                } else {
                    let mut text = self.text(eb, ee);
                    text.push(b'\n');
                    text.extend_from_slice(ind.as_bytes());
                    c.insert_before(p.range.0, p.range.1, text).is_ok()
                }
            }
            None => {
                let ind = indent(nb);
                if pos == Pos::After {
                    let mut text = b"\n".to_vec();
                    text.extend_from_slice(ind.as_bytes());
                    text.extend(self.text(eb, ee));
                    c.insert_after(nb, ne, text).is_ok()
                } else {
                    let mut text = self.text(eb, ee);
                    text.push(b'\n');
                    text.extend_from_slice(ind.as_bytes());
                    c.insert_before(nb, ne, text).is_ok()
                }
            }
        }
    }

    /// `removal_range`: the expression's whole lines when nothing else is
    /// on them, else `range_with_separator`.
    fn removal_range(&self, e: &Node<'pr>) -> (usize, usize) {
        let (b, en) = range(e);
        let w = whole_lines_removal(self.src, b, en);
        if strip(&self.text(w.begin, w.end)) == self.text(b, en).as_slice() {
            return (w.begin, w.end);
        }
        let src = self.src;
        let blank = |c: u8| c == b' ' || c == b'\t';
        // `source[range.end_pos..][/\A[ \t]*;[ \t]*/]`
        let mut i = en;
        while i < src.len() && blank(src[i]) {
            i += 1;
        }
        if i < src.len() && src[i] == b';' {
            i += 1;
            while i < src.len() && blank(src[i]) {
                i += 1;
            }
            return (b, i);
        }
        // `source[0...range.begin_pos][/[ \t]*;[ \t]*\z/]`
        let mut j = b;
        while j > 0 && blank(src[j - 1]) {
            j -= 1;
        }
        if j > 0 && src[j - 1] == b';' {
            j -= 1;
            while j > 0 && blank(src[j - 1]) {
                j -= 1;
            }
            return (j, en);
        }
        // `range_with_surrounding_space(range, side: :right, newlines: false)`
        let mut k = en;
        while k < src.len() && blank(src[k]) {
            k += 1;
        }
        (b, k)
    }
}

impl<'pr> Checker<'_, '_, 'pr> {
    /// The old walk ran `on_if`/`on_case` before visiting each conditional's
    /// children; this rebuilds what it held at that point.
    fn walk(&mut self, nodes: &NodeIndex<'pr>) {
        for id in nodes.ids_of_any(&[
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::CaseNode,
            Kind::CaseMatchNode,
        ]) {
            // The stack held the nodes reached through `visit` (the enter
            // hook ran): `entered` ones, and a `def`'s parameters, which its
            // `visit_def_node` visited that way.
            let held = |a: Id| {
                nodes.entered(a)
                    || (nodes.kind(a) == Kind::ParametersNode
                        && nodes
                            .parent(a)
                            .is_some_and(|d| nodes.kind(d) == Kind::DefNode))
            };
            let mut stack: Vec<Node<'pr>> = std::iter::once(id)
                .chain(nodes.ancestors(id))
                .filter(|&a| held(a))
                .map(|a| dup(nodes.node(a)))
                .collect();
            stack.reverse();
            self.stack = stack;
            self.eq.forwarding = forwarding(nodes, id);
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::IfNode | Kind::UnlessNode => self.on_if(node),
                _ => self.on_case(node),
            }
        }
    }
}

/// `forwarding`: the anonymous parameters of the method whose body holds
/// `id`, none in a class, module or singleton class body (a `def`'s
/// receiver and parameters, a class's name and superclass and a singleton
/// class's expression belong to the scope outside).
fn forwarding(nodes: &NodeIndex<'_>, id: Id) -> u8 {
    let is = |body: Option<Node<'_>>, child: Id| {
        body.is_some_and(|b| range(&b) == range(nodes.node(child)))
    };
    let mut child = id;
    for a in nodes.ancestors(id) {
        let n = nodes.node(a);
        match nodes.kind(a) {
            Kind::DefNode => {
                let d = n.as_def_node().unwrap();
                if is(d.body(), child) {
                    return parser_eq::def_forwarding(d.parameters());
                }
            }
            Kind::ClassNode if is(n.as_class_node().unwrap().body(), child) => return 0,
            Kind::ModuleNode => return 0,
            Kind::SingletonClassNode if is(n.as_singleton_class_node().unwrap().body(), child) => {
                return 0;
            }
            _ => {}
        }
        child = a;
    }
    0
}

#[cfg(test)]
mod tests {
    //! Spot checks; expectations taken from upstream RuboCop 1.92.3.

    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense source, correctable) per offense, and the source with each
    /// offense's correction applied in turn (as one team pass would merge
    /// them).
    fn run(src: &str, ruby: &str) -> (Vec<(String, bool)>, String) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-icb-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: {ruby}\n"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = IdenticalConditionalBranches
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = super::super::FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let mut all = Corrector::new(src.len());
        for o in &offenses {
            if let Some(c) = &o.corrector {
                let _ = all.merge(c);
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
        (
            offenses
                .iter()
                .map(|o| (src[o.begin..o.end].to_string(), o.correctable))
                .collect(),
            String::from_utf8(all.rewrite(src.as_bytes())).unwrap(),
        )
    }

    #[test]
    fn trailing_and_leading() {
        let (offs, fixed) = run(
            "def m\n  if c\n    a\n    x\n  else\n    b\n    x\n  end\nend\n",
            "3.4",
        );
        assert_eq!(offs, [("x".into(), true), ("x".into(), true)]);
        assert_eq!(
            fixed,
            "def m\n  if c\n    a\n  else\n    b\n  end\n  x\nend\n"
        );
        let (_, fixed) = run("if c\n  z\n  a\nelse\n  z\n  b\nend\nq\n", "3.4");
        assert_eq!(fixed, "z\nif c\n  a\nelse\n  b\nend\nq\n");
    }

    #[test]
    fn assignment_parent() {
        let (_, fixed) = run("x = if c\n  a\n  y\nelse\n  b\n  y\nend\n", "3.4");
        assert_eq!(fixed, "if c\n  a\nelse\n  b\nend\nx = y\n");
    }

    #[test]
    fn not_hoistable() {
        let (offs, _) = run("foo(if c\n  y\nelse\n  y\nend)\n", "3.4");
        assert_eq!(offs, [("y".into(), false), ("y".into(), false)]);
        let (offs, _) = run("c ? y : y\n", "3.4");
        assert_eq!(offs, [("y".into(), false), ("y".into(), false)]);
    }

    #[test]
    fn condition_variable() {
        let (offs, _) = run(
            "if h[:k]\n  h[:k] = 1\n  a\nelse\n  h[:k] = 1\n  b\nend\nq\n",
            "3.4",
        );
        assert!(offs.is_empty());
        // `child_nodes.first` of `x = y` is `y`.
        let (offs, _) = run("if x.nil?\n  x = 1\nelse\n  x = 1\nend\n", "3.4");
        assert_eq!(offs.len(), 2);
    }

    #[test]
    fn stale_heredoc_hash() {
        let src = "if c\n  x = <<~A\n    hi\n  A\nelse\n  x = <<~A\n      hi\n  A\nend\n";
        assert_eq!(run(src, "2.7").0.len(), 0);
        assert_eq!(run(src, "3.4").0.len(), 2);
    }

    /// `node_parts[0].to_s` as upstream prints it (rubocop-ast 1.53.0, no
    /// locale).
    #[test]
    fn node_parts_sexp() {
        let cases: &[(&str, bool, &str)] = &[
            (
                "é, b = 1",
                false,
                "(mlhs\n  (lvasgn :\"\\u00E9\")\n  (lvasgn :b))",
            ),
            (
                "((a, b)), = 1",
                false,
                "(mlhs\n  (mlhs\n    (lvasgn :a)\n    (lvasgn :b)))",
            ),
            (
                "((a, b)), = 1",
                true,
                "(mlhs\n  (mlhs\n    (mlhs\n      (lvasgn :a)\n      (lvasgn :b))))",
            ),
            (
                "a, *, b = 1",
                true,
                "(mlhs\n  (lvasgn :a)\n  (splat)\n  (lvasgn :b))",
            ),
            (
                "((a, b)) = 1",
                false,
                "(mlhs\n  (lvasgn :a)\n  (lvasgn :b))",
            ),
            (
                "(((a, b))) = 1",
                false,
                "(mlhs\n  (lvasgn :a)\n  (lvasgn :b))",
            ),
            (
                "(((a, b))) = 1",
                true,
                "(mlhs\n  (mlhs\n    (lvasgn :a)\n    (lvasgn :b)))",
            ),
            (
                "(((a, b))), c = 1",
                false,
                "(mlhs\n  (mlhs\n    (lvasgn :a)\n    (lvasgn :b))\n  (lvasgn :c))",
            ),
            (
                "(((a, b))), c = 1",
                true,
                "(mlhs\n  (mlhs\n    (mlhs\n      (mlhs\n        (lvasgn :a)\n        (lvasgn :b))))\n  (lvasgn :c))",
            ),
            (
                "((a, b),), c = 1",
                false,
                "(mlhs\n  (mlhs\n    (mlhs\n      (lvasgn :a)\n      (lvasgn :b)))\n  (lvasgn :c))",
            ),
            (
                "((a, b),) = 1",
                false,
                "(mlhs\n  (mlhs\n    (lvasgn :a)\n    (lvasgn :b)))",
            ),
            (
                "(((a, b)),) = 1",
                false,
                "(mlhs\n  (mlhs\n    (lvasgn :a)\n    (lvasgn :b)))",
            ),
            (
                "(((a, b)), c), = 1",
                false,
                "(mlhs\n  (mlhs\n    (mlhs\n      (lvasgn :a)\n      (lvasgn :b))\n    (lvasgn :c)))",
            ),
            (
                "((a, *b)), = 1",
                false,
                "(mlhs\n  (mlhs\n    (lvasgn :a)\n    (splat\n      (lvasgn :b))))",
            ),
            (
                "((a, b)), ((c, d)) = 1",
                false,
                "(mlhs\n  (mlhs\n    (lvasgn :a)\n    (lvasgn :b))\n  (mlhs\n    (lvasgn :c)\n    (lvasgn :d)))",
            ),
            (
                "c[\"é\", 1.5, 2r, 3i], d = 1",
                true,
                "(mlhs\n  (send\n    (send nil :c) :[]=\n    (str \"\\u00E9\")\n    (float 1.5)\n    (rational (2/1))\n    (complex (0+3i)))\n  (lvasgn :d))",
            ),
            (
                "c.d, e = 1",
                true,
                "(mlhs\n  (send\n    (send nil :c) :d=)\n  (lvasgn :e))",
            ),
            ("x += 1", true, "(lvasgn :x)"),
            ("A::B = 1", true, "(const nil :A)"),
            ("A::B ||= 1", true, "(casgn\n  (const nil :A) :B)"),
            ("foo::B ||= 1", true, "(casgn\n  (send nil :foo) :B)"),
            ("c[1] += 2", true, "(send\n  (send nil :c) :[]\n  (int 1))"),
            ("c&.d ||= 2", true, "(csend\n  (send nil :c) :d)"),
            ("::C = 1", true, "(cbase)"),
            (
                "@@a, $b, C, D::E, ::F = 1",
                false,
                "(mlhs\n  (cvasgn :@@a)\n  (gvasgn :$b)\n  (casgn nil :C)\n  (casgn\n    (const nil :D) :E)\n  (casgn\n    (cbase) :F))",
            ),
        ];
        for &(src, prism, want) in cases {
            let result = ruby_prism::parse(src.as_bytes());
            let root = result.node();
            let stmt = root
                .as_program_node()
                .unwrap()
                .statements()
                .body()
                .iter()
                .next()
                .unwrap();
            let o = parser_eq::Options {
                source: src.as_bytes(),
                path: b"t.rb",
                engine: if prism {
                    parser_eq::Engine::Translation { it_blocks: true }
                } else {
                    parser_eq::Engine::Whitequark(2.7)
                },
                forwarding: 0,
            };
            let parser_eq::Val::Node(mut p) = parser_eq::lower(&o, &stmt) else {
                panic!("{src}");
            };
            if let (Some(m), false) = (stmt.as_multi_write_node(), prism) {
                whitequark_mlhs(&m, &mut p.children[0]);
            }
            let mut out = vec![];
            to_sexp(&p.children[0], 0, &mut out);
            assert_eq!(String::from_utf8(out).unwrap(), want, "{src}");
        }
    }

    #[test]
    fn inspect_like_ruby() {
        for (f, s) in [
            (1e14, "100000000000000.0"),
            (1e15, "1.0e+15"),
            (123456789012345.6, "123456789012345.6"),
            (1234567890123456.7, "1234567890123456.8"),
            (0.001, "0.001"),
            (0.0001, "0.0001"),
            (0.00012, "0.00012"),
            (1.5e-5, "1.5e-05"),
            (12345678901234567.0, "1.2345678901234568e+16"),
            (9.999e15, "9.999e+15"),
            (100.0, "100.0"),
            (1e20, "1.0e+20"),
        ] {
            assert_eq!(float_to_s(f), s);
        }
        for (sym, simple) in [
            ("[]=", true),
            ("b=", true),
            ("a?", true),
            ("a?=", false),
            ("$-w", true),
            ("$-ww", false),
            ("@@a", true),
            ("@1", false),
            ("=", false),
            ("!=", true),
            ("foo!=", false),
            ("a=b", false),
            ("$1", true),
            ("$~", true),
            ("$12a", false),
            ("&.", false),
            ("[]?", false),
            ("_1", true),
            ("9a", false),
            ("", false),
            ("é", false),
        ] {
            assert_eq!(simple_symbol(sym.as_bytes()), simple, "{sym}");
        }
        let mut out = vec![];
        inspect_str(
            "#{x} #$x #@x #x # é\0\u{7f}\u{200b}\u{1F600}\"\\".as_bytes(),
            &mut out,
        );
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "\"\\#{x} \\#$x \\#@x #x # \\u00E9\\u0000\\u007F\\u200B\\u{1F600}\\\"\\\\\""
        );
    }

    #[test]
    fn strip_like_ruby() {
        assert_eq!(strip(b"\0 a \t\r\n"), b"a");
        assert_eq!(strip(b"  "), b"");
    }
}
