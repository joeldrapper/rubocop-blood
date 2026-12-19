//! `Style/ConditionalAssignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) only reports an offense when its own
//! correction, applied to the file, still parses (`safe_to_correct?` via
//! `ReparsedEquivalence#correction_parses?`; any exception while building
//! the correction, including `Parser::ClobberingError`, also suppresses the
//! offense). So the port builds the exact correction with
//! [`Corrector`] (the run's corrector, which reports the same edits and
//! clobbering as upstream's) and reparses the result with Prism.
//!
//! Parser node shapes this relies on:
//!
//! * A branch body with several statements is a `begin`; so is a
//!   parenthesized expression (Prism `ParenthesesNode`). `tail` takes a
//!   `begin`'s last child. A single-statement body is the statement itself.
//! * `unless` is an `if` whose branches rubocop-ast swaps back
//!   (`if_branch` is the `unless` body).
//! * An `elsif` is an `if` node in its parent's else slot.
//! * Assignment node types: `lvasgn ivasgn cvasgn gvasgn casgn` (Prism's
//!   `*WriteNode`s), `op_asgn or_asgn and_asgn` (`*OperatorWriteNode`,
//!   `*OrWriteNode`, `*AndWriteNode`), `masgn` (`MultiWriteNode`), and the
//!   `send`s `[]= << =~ !~ <=> < >` or `...=`. A safe-navigation call is a
//!   `csend`, a call with a literal block is a `block`.

use super::nodes::{Kind, NodeIndex};
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, IfNode, Node, StatementsNode, UnlessNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/ConditionalAssignment";

const MSG: &str = "Use the return of the conditional for variable assignment and comparison.";
const ASSIGN_TO_CONDITION_MSG: &str = "Assign variables inside of conditionals.";

#[derive(Debug, Clone)]
pub struct Config {
    /// `EnforcedStyle: assign_inside_condition`.
    inside: bool,
    single_line_conditions_only: bool,
    include_ternary: bool,
    /// `Layout/LineLength` `Max` when that cop is enabled.
    max_line_length: Option<i64>,
    /// `Layout/EndAlignment` `EnforcedStyleAlignWith: keyword`.
    end_align_keyword: bool,
    /// Target Ruby below 3.3: upstream reparses with Parser's ruby27-32
    /// grammars, which accept void value expressions (`x = return`).
    void_values_ok: bool,
}

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ConditionalAssignment),
    notes: "0 diffs (offenses, -a, -A): spec corpus 959, minicorpus 938, 10 corpus variants, real repos under both styles x SingleLineConditionsOnly/IncludeTernaryExpressions/LineLength off+Max 60/EndAlignment, targets 2.7/3.3/3.4, parser_prism; CRLF, latin-1/Shift_JIS/binary, heredoc, rescue-body and void-value edge files",
};

pub struct ConditionalAssignment;

impl super::NativeCop for ConditionalAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    /// Copied text comes from `SourceFile::buffer_bytes` (names transcoded
    /// alike), so corrections are written as upstream writes them.
    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let inside = match cop_config.get("EnforcedStyle").map(|v| v.to_s()).as_deref() {
            None | Some("assign_to_condition") => false,
            Some("assign_inside_condition") => true,
            Some(s) => return Err(format!("unsupported EnforcedStyle {s}")),
        };
        let truthy = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        let max_line_length = if config.cop_enabled_in_config("Layout/LineLength") {
            let ll = config.for_cop_owned("Layout/LineLength");
            match ll.get("Max") {
                None => Some(120),
                Some(v) if *v == crate::config::Value::Nil => Some(120),
                Some(_) => match ll.int("Max") {
                    Some(m) => Some(m),
                    None => return Err("unsupported Layout/LineLength Max".into()),
                },
            }
        } else {
            None
        };
        let end_align_keyword = config
            .for_cop_owned("Layout/EndAlignment")
            .get("EnforcedStyleAlignWith")
            .is_some_and(|v| v.to_s() == "keyword" && v.as_str().is_some());
        Ok(Box::new(Config {
            inside,
            single_line_conditions_only: truthy("SingleLineConditionsOnly"),
            include_ternary: truthy("IncludeTernaryExpressions"),
            max_line_length,
            end_align_keyword,
            void_values_ok: config.target_ruby_version() < 3.3,
        }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self)
    }
}

/// The kinds `on_if`/`on_case` read (`assign_to_condition`).
const CONDITION_KINDS: &[Kind] = &[
    Kind::IfNode,
    Kind::UnlessNode,
    Kind::CaseNode,
    Kind::CaseMatchNode,
];

/// The kinds the `assign_inside_condition` walk reads: rescue clauses and
/// modifiers, and everything `on_assignment_like` can act on (`ptype`).
const INSIDE_KINDS: &[Kind] = &[
    Kind::RescueNode,
    Kind::RescueModifierNode,
    Kind::CallNode,
    Kind::LocalVariableWriteNode,
    Kind::InstanceVariableWriteNode,
    Kind::ClassVariableWriteNode,
    Kind::GlobalVariableWriteNode,
    Kind::ConstantWriteNode,
    Kind::ConstantPathWriteNode,
    Kind::LocalVariableOperatorWriteNode,
    Kind::InstanceVariableOperatorWriteNode,
    Kind::ClassVariableOperatorWriteNode,
    Kind::GlobalVariableOperatorWriteNode,
    Kind::ConstantOperatorWriteNode,
    Kind::ConstantPathOperatorWriteNode,
    Kind::CallOperatorWriteNode,
    Kind::IndexOperatorWriteNode,
    Kind::LocalVariableOrWriteNode,
    Kind::InstanceVariableOrWriteNode,
    Kind::ClassVariableOrWriteNode,
    Kind::GlobalVariableOrWriteNode,
    Kind::ConstantOrWriteNode,
    Kind::ConstantPathOrWriteNode,
    Kind::CallOrWriteNode,
    Kind::IndexOrWriteNode,
    Kind::LocalVariableAndWriteNode,
    Kind::InstanceVariableAndWriteNode,
    Kind::ClassVariableAndWriteNode,
    Kind::GlobalVariableAndWriteNode,
    Kind::ConstantAndWriteNode,
    Kind::ConstantPathAndWriteNode,
    Kind::CallAndWriteNode,
    Kind::IndexAndWriteNode,
    Kind::MultiWriteNode,
];

pub fn check(sf: &SourceFile, nodes: &NodeIndex<'_>, cfg: &Config) -> Vec<Offense> {
    let mut v = Checker {
        s: Src::new(sf),
        cfg,
        ignored: vec![],
        offenses: vec![],
        seen: HashSet::new(),
        resbody_bodies: HashSet::new(),
    };
    let kinds = if cfg.inside {
        INSIDE_KINDS
    } else {
        CONDITION_KINDS
    };
    for id in nodes.ids_of_any(kinds) {
        let node = nodes.node(id);
        // The old visitor's `visit_branch_node_enter` (only for nodes the
        // visitor enters generically), then its `visit_rescue_node`.
        if nodes.entered(id) {
            v.enter(node);
        }
        if let Some(r) = node.as_rescue_node() {
            v.rescue(&r);
        }
    }
    v.offenses
}

// ---------------------------------------------------------------------------
// Source helpers

struct Src<'a> {
    sf: &'a SourceFile,
    raw: &'a [u8],
}

impl<'a> Src<'a> {
    fn new(sf: &'a SourceFile) -> Self {
        Src { sf, raw: &sf.raw }
    }

    fn line(&self, pos: usize) -> usize {
        self.sf.line_index().line_of(pos)
    }

    /// Character column (in the file's encoding).
    fn column(&self, pos: usize) -> usize {
        self.sf.line_index().line_col(pos).1
    }

    /// The byte offset `n` characters before `pos` on its line (`None`
    /// past the line start: never needed, as upstream's sizes are bounded
    /// by the column).
    fn back_chars(&self, pos: usize, n: usize) -> Option<usize> {
        let col = self.column(pos);
        if n > col {
            return None;
        }
        Some(self.sf.byte_at(self.line(pos), col - n))
    }

    /// The range's source as Parser's buffer holds it (`Range#source`).
    fn text(&self, r: (usize, usize)) -> Vec<u8> {
        let mut out = vec![];
        self.sf.buffer_bytes(r.0, r.1, &mut out);
        out
    }

    /// A name Prism took from the source, as Parser's (UTF-8) buffer has it.
    fn name(&self, b: &[u8]) -> Vec<u8> {
        if b.is_ascii() || self.sf.encoding().is_binary() {
            b.to_vec()
        } else {
            self.sf.decode_bytes(b).into_owned().into_bytes()
        }
    }
}

/// A copy of a Prism node handle. Prism's node types are plain pointers
/// into the parse result (no `Drop`), but don't implement `Clone`.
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

fn loc(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

// ---------------------------------------------------------------------------
// The Parser view

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PType {
    Lvasgn,
    Ivasgn,
    Cvasgn,
    Gvasgn,
    Casgn,
    OpAsgn,
    OrAsgn,
    AndAsgn,
    Masgn,
    Send,
    Csend,
    Block,
    Begin,
    If,
    Case,
    CaseMatch,
    Other,
}

fn ptype(n: &Node<'_>) -> PType {
    use PType::*;
    match n {
        Node::LocalVariableWriteNode { .. } => Lvasgn,
        Node::InstanceVariableWriteNode { .. } => Ivasgn,
        Node::ClassVariableWriteNode { .. } => Cvasgn,
        Node::GlobalVariableWriteNode { .. } => Gvasgn,
        Node::ConstantWriteNode { .. } | Node::ConstantPathWriteNode { .. } => Casgn,
        Node::LocalVariableOperatorWriteNode { .. }
        | Node::InstanceVariableOperatorWriteNode { .. }
        | Node::ClassVariableOperatorWriteNode { .. }
        | Node::GlobalVariableOperatorWriteNode { .. }
        | Node::ConstantOperatorWriteNode { .. }
        | Node::ConstantPathOperatorWriteNode { .. }
        | Node::CallOperatorWriteNode { .. }
        | Node::IndexOperatorWriteNode { .. } => OpAsgn,
        Node::LocalVariableOrWriteNode { .. }
        | Node::InstanceVariableOrWriteNode { .. }
        | Node::ClassVariableOrWriteNode { .. }
        | Node::GlobalVariableOrWriteNode { .. }
        | Node::ConstantOrWriteNode { .. }
        | Node::ConstantPathOrWriteNode { .. }
        | Node::CallOrWriteNode { .. }
        | Node::IndexOrWriteNode { .. } => OrAsgn,
        Node::LocalVariableAndWriteNode { .. }
        | Node::InstanceVariableAndWriteNode { .. }
        | Node::ClassVariableAndWriteNode { .. }
        | Node::GlobalVariableAndWriteNode { .. }
        | Node::ConstantAndWriteNode { .. }
        | Node::ConstantPathAndWriteNode { .. }
        | Node::CallAndWriteNode { .. }
        | Node::IndexAndWriteNode { .. } => AndAsgn,
        Node::MultiWriteNode { .. } => Masgn,
        Node::CallNode { .. } => {
            let c = n.as_call_node().unwrap();
            if c.block().is_some_and(|b| b.as_block_node().is_some()) {
                Block
            } else if c.is_safe_navigation() {
                Csend
            } else {
                Send
            }
        }
        Node::LambdaNode { .. } => Block,
        Node::ParenthesesNode { .. } | Node::StatementsNode { .. } => Begin,
        Node::IfNode { .. } | Node::UnlessNode { .. } => If,
        Node::CaseNode { .. } => Case,
        Node::CaseMatchNode { .. } => CaseMatch,
        _ => Other,
    }
}

/// A body as a Parser node: nothing, the statement, or a `begin`.
fn body<'pr>(s: Option<StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let s = s?;
    let b = s.body();
    match b.len() {
        0 => None,
        1 => b.first(),
        _ => Some(s.as_node()),
    }
}

/// The children of a `begin`.
fn begin_children<'pr>(n: &Node<'pr>) -> Vec<Node<'pr>> {
    if let Some(s) = n.as_statements_node() {
        return s.body().iter().collect();
    }
    if let Some(p) = n.as_parentheses_node() {
        return match p.body() {
            None => vec![],
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![b],
            },
        };
    }
    vec![]
}

/// `tail`: a `begin`'s last child, else the node.
fn tail<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    if ptype(n) == PType::Begin {
        begin_children(n).pop()
    } else {
        Some(dup(n))
    }
}

fn call_name(c: &CallNode<'_>) -> Vec<u8> {
    c.name().as_slice().to_vec()
}

/// `assignment_type?`.
fn assignment_type(n: &Node<'_>) -> bool {
    use PType::*;
    match ptype(n) {
        Lvasgn | Ivasgn | Cvasgn | Gvasgn | Casgn | OpAsgn | OrAsgn | AndAsgn | Masgn => true,
        Send => {
            let name = call_name(&n.as_call_node().unwrap());
            matches!(
                name.as_slice(),
                b"[]=" | b"<<" | b"=~" | b"!~" | b"<=>" | b"<" | b">"
            ) || name.ends_with(b"=")
        }
        _ => false,
    }
}

/// The Parser `send`'s arguments (a block pass is the last one).
fn send_args<'pr>(c: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut v: Vec<Node> = c
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = c.block()
        && b.as_block_argument_node().is_some()
    {
        v.push(b);
    }
    v
}

/// The assigned value (`expression`) of an assignment node.
fn value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! v {
        ($($t:ident),*) => {
            $(if let Some(x) = n.$t() { return Some(x.value()); })*
        };
    }
    v!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_local_variable_operator_write_node,
        as_instance_variable_operator_write_node,
        as_class_variable_operator_write_node,
        as_global_variable_operator_write_node,
        as_constant_operator_write_node,
        as_constant_path_operator_write_node,
        as_call_operator_write_node,
        as_index_operator_write_node,
        as_local_variable_or_write_node,
        as_instance_variable_or_write_node,
        as_class_variable_or_write_node,
        as_global_variable_or_write_node,
        as_constant_or_write_node,
        as_constant_path_or_write_node,
        as_call_or_write_node,
        as_index_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_and_write_node,
        as_global_variable_and_write_node,
        as_constant_and_write_node,
        as_constant_path_and_write_node,
        as_call_and_write_node,
        as_index_and_write_node,
        as_multi_write_node
    );
    None
}

/// `*_, last = *node`: the node's last Parser child, for the node types the
/// corrector destructures (`None`: not a node, upstream raises).
fn last_child<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    match ptype(n) {
        PType::Send | PType::Csend => send_args(&n.as_call_node().unwrap()).pop(),
        PType::Begin => begin_children(n).pop(),
        PType::Block | PType::If | PType::Case | PType::CaseMatch | PType::Other => None,
        _ => value(n),
    }
}

impl Checker<'_, '_> {
    fn src_of(&self, n: &Node<'_>) -> Vec<u8> {
        self.s.text(range(n))
    }

    /// `ConditionalAssignmentHelper#lhs`.
    fn lhs(&self, n: &Node<'_>) -> Vec<u8> {
        let mut out = vec![];
        match ptype(n) {
            PType::Send => {
                let c = n.as_call_node().unwrap();
                let recv = c.receiver().map(|r| self.src_of(&r)).unwrap_or_default();
                let name = self.s.name(&call_name(&c));
                if name == b"[]=" {
                    let args = send_args(&c);
                    let idx: Vec<Vec<u8>> = args[..args.len().saturating_sub(1)]
                        .iter()
                        .map(|a| self.src_of(a))
                        .collect();
                    out.extend_from_slice(&recv);
                    out.push(b'[');
                    out.extend_from_slice(&idx.join(&b", "[..]));
                    out.extend_from_slice(b"] = ");
                } else if c.is_attribute_write() {
                    out.extend_from_slice(&recv);
                    out.push(b'.');
                    out.extend_from_slice(&name[..name.len() - 1]);
                    out.extend_from_slice(b" = ");
                } else {
                    out.extend_from_slice(&recv);
                    out.push(b' ');
                    out.extend_from_slice(&name);
                    out.push(b' ');
                }
            }
            PType::OpAsgn | PType::OrAsgn | PType::AndAsgn => {
                let (target, op): ((usize, usize), Vec<u8>) = self.op_asgn_parts(n);
                out.extend_from_slice(&self.s.text(target));
                out.push(b' ');
                out.extend_from_slice(&op);
                out.extend_from_slice(b"= ");
            }
            PType::Casgn => {
                if let Some(w) = n.as_constant_write_node() {
                    out.extend_from_slice(&self.s.name(w.name().as_slice()));
                } else {
                    let t = n.as_constant_path_write_node().unwrap().target();
                    match t.parent() {
                        None => out.extend_from_slice(b"::"),
                        Some(p) => {
                            if let Some(ns) = const_name(&p) {
                                out.extend_from_slice(&self.s.name(&ns));
                            }
                            out.extend_from_slice(b"::");
                        }
                    }
                    out.extend_from_slice(
                        &self.s.name(t.name().map(|n| n.as_slice()).unwrap_or(b"")),
                    );
                }
                out.extend_from_slice(b" = ");
            }
            PType::Lvasgn | PType::Ivasgn | PType::Cvasgn | PType::Gvasgn => {
                let name = n
                    .as_local_variable_write_node()
                    .map(|w| w.name())
                    .or_else(|| n.as_instance_variable_write_node().map(|w| w.name()))
                    .or_else(|| n.as_class_variable_write_node().map(|w| w.name()))
                    .or_else(|| n.as_global_variable_write_node().map(|w| w.name()))
                    .unwrap();
                out.extend_from_slice(&self.s.name(name.as_slice()));
                out.extend_from_slice(b" = ");
            }
            _ => out.extend_from_slice(&self.src_of(n)),
        }
        out
    }

    /// An op-assign's `assignment_node.source` range and operator.
    fn op_asgn_parts(&self, n: &Node<'_>) -> ((usize, usize), Vec<u8>) {
        let t = ptype(n);
        let op = |o: ruby_prism::ConstantId<'_>| o.as_slice().to_vec();
        let fixed = match t {
            PType::OrAsgn => Some(b"||".to_vec()),
            PType::AndAsgn => Some(b"&&".to_vec()),
            _ => None,
        };
        macro_rules! named {
            ($($f:ident),*) => {
                $(if let Some(w) = n.$f() {
                    return (loc(&w.name_loc()), fixed.unwrap_or_else(|| op(w.binary_operator())));
                })*
            };
        }
        macro_rules! named_fixed {
            ($($f:ident),*) => {
                $(if let Some(w) = n.$f() {
                    return (loc(&w.name_loc()), fixed.clone().unwrap());
                })*
            };
        }
        named!(
            as_local_variable_operator_write_node,
            as_instance_variable_operator_write_node,
            as_class_variable_operator_write_node,
            as_global_variable_operator_write_node,
            as_constant_operator_write_node
        );
        named_fixed!(
            as_local_variable_or_write_node,
            as_instance_variable_or_write_node,
            as_class_variable_or_write_node,
            as_global_variable_or_write_node,
            as_constant_or_write_node,
            as_local_variable_and_write_node,
            as_instance_variable_and_write_node,
            as_class_variable_and_write_node,
            as_global_variable_and_write_node,
            as_constant_and_write_node
        );
        if let Some(w) = n.as_constant_path_operator_write_node() {
            return (range(&w.target().as_node()), op(w.binary_operator()));
        }
        if let Some(w) = n.as_constant_path_or_write_node() {
            return (range(&w.target().as_node()), fixed.unwrap());
        }
        if let Some(w) = n.as_constant_path_and_write_node() {
            return (range(&w.target().as_node()), fixed.unwrap());
        }
        let start = range(n).0;
        if let Some(w) = n.as_call_operator_write_node() {
            let end = w.message_loc().map(|m| loc(&m).1).unwrap_or(start);
            return ((start, end), op(w.binary_operator()));
        }
        if let Some(w) = n.as_call_or_write_node() {
            let end = w.message_loc().map(|m| loc(&m).1).unwrap_or(start);
            return ((start, end), fixed.unwrap());
        }
        if let Some(w) = n.as_call_and_write_node() {
            let end = w.message_loc().map(|m| loc(&m).1).unwrap_or(start);
            return ((start, end), fixed.unwrap());
        }
        if let Some(w) = n.as_index_operator_write_node() {
            return ((start, loc(&w.closing_loc()).1), op(w.binary_operator()));
        }
        if let Some(w) = n.as_index_or_write_node() {
            return ((start, loc(&w.closing_loc()).1), fixed.unwrap());
        }
        if let Some(w) = n.as_index_and_write_node() {
            return ((start, loc(&w.closing_loc()).1), fixed.unwrap());
        }
        unreachable!("not an op-assign")
    }
}

/// `Node#const_name` of a casgn namespace (`nil` unless a constant).
fn const_name(n: &Node<'_>) -> Option<Vec<u8>> {
    if let Some(c) = n.as_constant_read_node() {
        return Some(c.name().as_slice().to_vec());
    }
    let p = n.as_constant_path_node()?;
    let short = p.name().map(|n| n.as_slice().to_vec()).unwrap_or_default();
    match p.parent() {
        None => Some(short),
        Some(parent) => {
            let mut v = const_name(&parent).unwrap_or_default();
            v.extend_from_slice(b"::");
            v.extend_from_slice(&short);
            Some(v)
        }
    }
}

// ---------------------------------------------------------------------------
// Conditionals

/// An `if`/`unless`/ternary as rubocop-ast's `IfNode` sees it.
enum Cond<'pr> {
    If(IfNode<'pr>),
    Unless(UnlessNode<'pr>),
}

/// A branch body and its Parser parent's `loc.else`.
type Branch<'pr> = (Option<Node<'pr>>, Option<(usize, usize)>);

/// What sits in an `if`'s else slot.
enum ElsePart<'pr> {
    None,
    /// `else` (its body, possibly empty) with the keyword range.
    Else(Option<Node<'pr>>, (usize, usize)),
    /// `elsif`.
    Elsif(IfNode<'pr>),
}

impl<'pr> Cond<'pr> {
    fn of(n: &Node<'pr>) -> Option<Cond<'pr>> {
        if let Some(i) = n.as_if_node() {
            return Some(Cond::If(i));
        }
        n.as_unless_node().map(Cond::Unless)
    }

    fn node(&self) -> Node<'pr> {
        match self {
            Cond::If(i) => i.as_node(),
            Cond::Unless(u) => u.as_node(),
        }
    }

    fn ternary(&self) -> bool {
        matches!(self, Cond::If(i) if i.if_keyword_loc().is_none())
    }

    fn elsif(&self) -> bool {
        matches!(self, Cond::If(i) if i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif"))
    }

    fn if_branch(&self) -> Option<Node<'pr>> {
        match self {
            Cond::If(i) => body(i.statements()),
            Cond::Unless(u) => body(u.statements()),
        }
    }

    fn else_part(&self) -> ElsePart<'pr> {
        match self {
            Cond::If(i) => match i.subsequent() {
                None => ElsePart::None,
                Some(s) => {
                    if let Some(e) = s.as_else_node() {
                        ElsePart::Else(body(e.statements()), loc(&e.else_keyword_loc()))
                    } else {
                        ElsePart::Elsif(s.as_if_node().unwrap())
                    }
                }
            },
            Cond::Unless(u) => match u.else_clause() {
                None => ElsePart::None,
                Some(e) => ElsePart::Else(body(e.statements()), loc(&e.else_keyword_loc())),
            },
        }
    }

    /// `else_branch`.
    fn else_branch(&self) -> Option<Node<'pr>> {
        match self.else_part() {
            ElsePart::None => None,
            ElsePart::Else(b, _) => b,
            ElsePart::Elsif(i) => Some(i.as_node()),
        }
    }

    /// `loc.else`: the `else`/`elsif` keyword.
    fn else_loc(&self) -> Option<(usize, usize)> {
        match self.else_part() {
            ElsePart::None => None,
            ElsePart::Else(_, k) => Some(k),
            ElsePart::Elsif(i) => Some(loc(&i.if_keyword_loc().unwrap())),
        }
    }

    fn end_loc(&self) -> Option<(usize, usize)> {
        match self {
            Cond::If(i) => i.end_keyword_loc().map(|l| loc(&l)),
            Cond::Unless(u) => u.end_keyword_loc().map(|l| loc(&l)),
        }
    }

    fn predicate(&self) -> Node<'pr> {
        match self {
            Cond::If(i) => i.predicate(),
            Cond::Unless(u) => u.predicate(),
        }
    }

    /// `IfNode#branches`, each with its Parser parent's `loc.else`.
    fn branches(&self, out: &mut Vec<Branch<'pr>>) {
        let else_loc = self.else_loc();
        out.push((self.if_branch(), else_loc));
        match self.else_part() {
            ElsePart::None => {}
            ElsePart::Else(b, _) => out.push((b, else_loc)),
            ElsePart::Elsif(i) => {
                if self.ternary() {
                    out.push((Some(i.as_node()), else_loc));
                } else {
                    Cond::If(i).branches(out)
                }
            }
        }
    }

    /// Parser's raw children after the condition (`_cond, *branches, else`).
    fn raw_branches(&self) -> [Option<Node<'pr>>; 2] {
        match self {
            Cond::If(_) => [self.if_branch(), self.else_branch()],
            Cond::Unless(_) => [self.else_branch(), self.if_branch()],
        }
    }
}

/// A `case`/`case ... in`.
struct Case<'pr> {
    node: Node<'pr>,
}

impl<'pr> Case<'pr> {
    fn of(n: &Node<'pr>) -> Option<Case<'pr>> {
        (n.as_case_node().is_some() || n.as_case_match_node().is_some())
            .then_some(Case { node: dup(n) })
    }

    /// The `when`/`in` nodes.
    fn clauses(&self) -> Vec<Node<'pr>> {
        match self.node.as_case_node() {
            Some(c) => c.conditions().iter().collect(),
            None => self
                .node
                .as_case_match_node()
                .unwrap()
                .conditions()
                .iter()
                .collect(),
        }
    }

    /// The bodies of the clauses, each with its keyword.
    fn bodies(&self) -> Vec<(Option<Node<'pr>>, (usize, usize))> {
        self.clauses()
            .iter()
            .map(|c| {
                if let Some(w) = c.as_when_node() {
                    (body(w.statements()), loc(&w.when_keyword_loc()))
                } else {
                    let i = c.as_in_node().unwrap();
                    (body(i.statements()), loc(&i.in_keyword_loc()))
                }
            })
            .collect()
    }

    fn else_node(&self) -> Option<ruby_prism::ElseNode<'pr>> {
        match self.node.as_case_node() {
            Some(c) => c.else_clause(),
            None => self.node.as_case_match_node().unwrap().else_clause(),
        }
    }

    /// `else_branch`: `Err` for a `case ... in`'s empty `else` (an
    /// `empty_else` node, truthy).
    fn else_branch(&self) -> Result<Option<Node<'pr>>, ()> {
        let Some(e) = self.else_node() else {
            return Ok(None);
        };
        let b = body(e.statements());
        if b.is_none() && self.node.as_case_match_node().is_some() {
            return Err(());
        }
        Ok(b)
    }

    fn keyword(&self) -> (usize, usize) {
        match self.node.as_case_node() {
            Some(c) => loc(&c.case_keyword_loc()),
            None => loc(&self.node.as_case_match_node().unwrap().case_keyword_loc()),
        }
    }

    fn end_loc(&self) -> (usize, usize) {
        match self.node.as_case_node() {
            Some(c) => loc(&c.end_keyword_loc()),
            None => loc(&self.node.as_case_match_node().unwrap().end_keyword_loc()),
        }
    }

    fn predicate(&self) -> Option<Node<'pr>> {
        match self.node.as_case_node() {
            Some(c) => c.predicate(),
            None => self.node.as_case_match_node().unwrap().predicate(),
        }
    }
}

// ---------------------------------------------------------------------------
// The checker

struct Checker<'a, 'c> {
    s: Src<'a>,
    cfg: &'c Config,
    /// `ignore_node`d assignment ranges.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
    /// Ranges of statements whose Parser parent is a `resbody` (a rescue
    /// clause's only statement, a `rescue` modifier's rescue expression):
    /// `assignment_rhs_exist?` is false for them.
    resbody_bodies: HashSet<(usize, usize)>,
}

type R<T> = Result<T, CorrectorError>;

fn some<T>(v: Option<T>) -> R<T> {
    v.ok_or(CorrectorError::Clobbering)
}

impl<'pr> Checker<'_, '_> {
    // Prism reaches a rescue clause through `visit_rescue_node`, without
    // `visit_branch_node_enter`.
    fn rescue(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        if self.cfg.inside
            && let Some(b) = body(node.statements())
            && ptype(&b) != PType::Begin
        {
            self.resbody_bodies.insert(range(&b));
        }
    }

    fn enter(&mut self, node: &Node<'pr>) {
        if self.cfg.inside {
            if let Some(r) = node.as_rescue_modifier_node() {
                self.resbody_bodies.insert(range(&r.rescue_expression()));
            }
            self.on_assignment_like(node);
        } else if let Some(c) = Cond::of(node) {
            self.on_if(c);
        } else if let Some(c) = Case::of(node) {
            self.on_case(c);
        }
    }
}

impl<'a> Checker<'a, '_> {
    fn add(&mut self, r: (usize, usize), message: &str, rw: Corrector) {
        if !self.seen.insert(r) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin: r.0,
            end: r.1,
            correctable: !rw.is_empty(),
            edits: rw
                .as_replacements()
                .into_iter()
                .map(|(begin, end, replacement)| Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                })
                .collect(),
            corrector: Some(rw),
            ..Default::default()
        });
    }

    /// `safe_to_correct?`: the correction applies and the result parses.
    /// Upstream parses `corrector.process`, the buffer's UTF-8 text, which
    /// Parser's buffer decodes again in the magic comment's encoding: where
    /// that fails (UTF-8 bytes that are not, say, valid Shift_JIS), the
    /// correction does not parse.
    fn parses(&self, rw: &Corrector) -> bool {
        if rw.is_empty() {
            return true;
        }
        let sf = self.s.sf;
        let corrected = rw.rewrite_with(sf.raw.len(), |b, e, out| sf.buffer_bytes(b, e, out));
        if SourceFile::from_bytes(sf.path.clone(), corrected.clone())
            .encoding_error()
            .is_some()
        {
            return false;
        }
        let result = ruby_prism::parse(&corrected);
        if self.cfg.void_values_ok {
            return result
                .errors()
                .all(|e| e.message() == b"unexpected void value expression");
        }
        result.is_success()
    }

    // -- assign_to_condition ------------------------------------------------

    fn on_if(&mut self, c: Cond<'_>) {
        if c.elsif() {
            return;
        }
        let mut branches = vec![c.if_branch()];
        // expand_elses
        match c.else_part() {
            ElsePart::None => return,
            ElsePart::Else(b, _) => {
                if b.is_none() {
                    return;
                }
                branches.push(b);
            }
            ElsePart::Elsif(i) if !c.ternary() => {
                let mut cur = i;
                loop {
                    let e = Cond::If(cur);
                    branches.push(e.if_branch());
                    match e.else_part() {
                        ElsePart::Elsif(n) => cur = n,
                        ElsePart::None => return,
                        ElsePart::Else(b, _) => {
                            if b.is_none() {
                                return;
                            }
                            branches.push(b);
                            break;
                        }
                    }
                }
            }
            ElsePart::Elsif(i) => branches.push(Some(i.as_node())),
        }
        if c.ternary() && !self.cfg.include_ternary {
            return;
        }
        self.check_node(&c.node(), &branches, |me, rw, tails| {
            me.correct_if(c, rw, tails)
        });
    }

    fn on_case(&mut self, c: Case<'_>) {
        let Ok(Some(else_branch)) = c.else_branch() else {
            return;
        };
        let mut branches: Vec<Option<Node>> = c.bodies().into_iter().map(|(b, _)| b).collect();
        branches.push(Some(else_branch));
        let node = dup(&c.node);
        self.check_node(&node, &branches, |me, rw, tails| {
            me.correct_case(c, rw, tails)
        });
    }

    fn check_node<'pr>(
        &mut self,
        node: &Node<'pr>,
        branches: &[Option<Node<'pr>>],
        correct: impl FnOnce(&Self, &mut Corrector, &[Node<'pr>]) -> R<()>,
    ) {
        // allowed_statements?
        if branches.iter().any(Option::is_none) {
            return;
        }
        let branches: Vec<Node> = branches.iter().map(|b| dup(b.as_ref().unwrap())).collect();
        let statements: Vec<Node> = branches.iter().filter_map(tail).collect();
        let Some(first) = statements.first() else {
            return;
        };
        let first_lhs = self.lhs(first);
        if statements.iter().any(|s| self.lhs(s) != first_lhs) {
            return;
        }
        if statements.iter().any(|s| ptype(s) == PType::Masgn) {
            return;
        }
        if !assignment_type(first) || statements.iter().any(|s| ptype(s) != ptype(first)) {
            return;
        }
        // allowed_single_line?
        if self.cfg.single_line_conditions_only && branches.iter().any(|b| ptype(b) == PType::Begin)
        {
            return;
        }
        // correction_exceeds_line_limit?
        if let Some(max) = self.cfg.max_line_length {
            let Some(t) = tail(&branches[0]) else { return };
            let assignment = self.lhs(&t);
            if self.longest_line(node, &assignment) as i64 > max {
                return;
            }
        }
        let tails: Vec<Node> = branches.iter().filter_map(tail).collect();
        if tails.len() != branches.len() {
            // `tail` of an empty `()`: nil, which the corrector raises on.
            return;
        }
        let mut rw = Corrector::new(self.s.raw.len());
        if correct(self, &mut rw, &tails).is_err() || !self.parses(&rw) {
            return;
        }
        self.add(range(node), MSG, rw);
    }

    /// `longest_line(node, assignment).length`.
    fn longest_line(&self, node: &Node<'_>, assignment: &[u8]) -> usize {
        let assignment = String::from_utf8_lossy(assignment);
        let pat: Vec<Item> = assignment
            .chars()
            .map(|c| if c == ' ' { Item::Ws } else { Item::Lit(c) })
            .collect();
        let mut full = vec![Item::Ws];
        full.extend(pat);
        let r = range(node);
        let src = self.s.sf.text(r.0, r.1);
        let mut longest = 0;
        for line in src.split_inclusive('\n') {
            let line = chomp(line);
            let chars: Vec<char> = line.chars().collect();
            let len = match regex_find(&full, &chars) {
                Some((b, e)) => chars.len() - (e - b),
                None => chars.len(),
            };
            longest = longest.max(len);
        }
        assignment.chars().count() + longest
    }

    fn indent(&self, lhs: &[u8]) -> Vec<u8> {
        if self.cfg.end_align_keyword {
            vec![b' '; String::from_utf8_lossy(lhs).chars().count()]
        } else {
            vec![]
        }
    }

    /// `replace_branch_assignment`.
    fn replace_branch_assignment(&self, rw: &mut Corrector, branch: &Node<'_>) -> R<()> {
        let a = some(last_child(branch))?;
        let src = self.src_of(&a);
        let replacement = match a.as_array_node() {
            Some(arr) if arr.opening_loc().is_none() => [b"[", &src[..], b"]"].concat(),
            _ => src,
        };
        let r = range(branch);
        rw.replace(r.0, r.1, replacement)
    }

    /// `correct_branches`.
    fn correct_branches(&self, rw: &mut Corrector, branches: &[Node<'_>]) -> R<()> {
        for b in branches {
            let a = some(last_child(b))?;
            let r = range(b);
            rw.replace(r.0, r.1, self.src_of(&a))?;
        }
        Ok(())
    }

    fn correct_if(&self, c: Cond<'_>, rw: &mut Corrector, tails: &[Node<'_>]) -> R<()> {
        let n = c.node();
        let r = range(&n);
        if c.ternary() {
            // TernaryCorrector.correct
            let if_branch = some(c.if_branch())?;
            let else_branch = some(c.else_branch())?;
            let if_rhs = some(last_child(&if_branch))?;
            let else_rhs = some(last_child(&else_branch))?;
            let mut expr = self.src_of(&c.predicate());
            expr.extend_from_slice(b" ? ");
            expr.extend_from_slice(&self.src_of(&if_rhs));
            expr.extend_from_slice(b" : ");
            expr.extend_from_slice(&self.src_of(&else_rhs));
            let element = ptype(&if_branch) == PType::Send
                && call_name(&if_branch.as_call_node().unwrap()) != b"[]=";
            if element {
                expr = [b"(", &expr[..], b")"].concat();
            }
            let mut out = self.lhs(&if_branch);
            out.extend_from_slice(&expr);
            return rw.replace(r.0, r.1, out);
        }
        // IfCorrector.correct: node.branches, tails.
        let (first, rest) = tails.split_first().unwrap();
        let (last, elsifs) = rest.split_last().unwrap();
        let lhs = self.lhs(first);
        rw.insert_before(r.0, r.1, lhs.as_slice())?;
        self.replace_branch_assignment(rw, first)?;
        self.correct_branches(rw, elsifs)?;
        self.replace_branch_assignment(rw, last)?;
        let e = some(c.end_loc())?;
        rw.insert_before(e.0, e.1, self.indent(&lhs))
    }

    fn correct_case(&self, c: Case<'_>, rw: &mut Corrector, tails: &[Node<'_>]) -> R<()> {
        let r = range(&c.node);
        let (else_tail, whens) = tails.split_last().unwrap();
        let lhs = self.lhs(else_tail);
        rw.insert_before(r.0, r.1, lhs.as_slice())?;
        self.correct_branches(rw, whens)?;
        self.replace_branch_assignment(rw, else_tail)?;
        let e = c.end_loc();
        rw.insert_before(e.0, e.1, self.indent(&lhs))
    }

    // -- assign_inside_condition --------------------------------------------

    fn on_assignment_like(&mut self, node: &Node<'_>) {
        let t = ptype(node);
        let is_asgn = matches!(
            t,
            PType::Lvasgn
                | PType::Ivasgn
                | PType::Cvasgn
                | PType::Gvasgn
                | PType::Casgn
                | PType::OpAsgn
                | PType::OrAsgn
                | PType::AndAsgn
                | PType::Masgn
        );
        if is_asgn {
            let r = range(node);
            if self.ignored.iter().any(|&(b, e)| b <= r.0 && e >= r.1) {
                return;
            }
        } else if !(t == PType::Send && assignment_type(node)) {
            return;
        }
        // candidate_node?: assignment_rhs_exist?
        if self.resbody_bodies.contains(&range(node)) {
            return;
        }
        self.check_assignment_to_condition(node);
    }

    /// The assigned expression (`last_argument` of a send).
    fn rhs<'pr>(&self, node: &Node<'pr>) -> Option<Node<'pr>> {
        match ptype(node) {
            PType::Send => send_args(&node.as_call_node().unwrap()).pop(),
            _ => value(node),
        }
    }

    fn check_assignment_to_condition(&mut self, node: &Node<'_>) {
        self.ignored.push(range(node));
        let Some(mut assignment) = self.rhs(node) else {
            return;
        };
        if assignment.as_parentheses_node().is_some() {
            let ch = begin_children(&assignment);
            if ch.len() == 1 {
                assignment = dup(&ch[0]);
            }
        }
        // candidate_condition?, then `assignment.else_branch` and the raw
        // branches for allowed_single_line?.
        let raw: Vec<Option<Node>> = if let Some(c) = Cond::of(&assignment) {
            if c.ternary() && !self.cfg.include_ternary {
                return;
            }
            if c.else_branch().is_none() {
                return;
            }
            c.raw_branches().into_iter().collect()
        } else if let Some(c) = Case::of(&assignment) {
            match c.else_branch() {
                Ok(Some(e)) => vec![Some(e)],
                // `empty_else` is truthy, but the correction then raises
                // (`branches.last` is nil) or cannot parse.
                Ok(None) | Err(()) => return,
            }
        } else {
            return;
        };
        if self.cfg.single_line_conditions_only
            && raw.iter().flatten().any(|b| ptype(b) == PType::Begin)
        {
            return;
        }
        let mut rw = Corrector::new(self.s.raw.len());
        if self
            .move_assignment_inside_condition(&mut rw, node)
            .is_err()
            || !self.parses(&rw)
        {
            return;
        }
        self.add(range(node), ASSIGN_TO_CONDITION_MSG, rw);
    }

    fn move_assignment_inside_condition(&self, rw: &mut Corrector, node: &Node<'_>) -> R<()> {
        let condition = some(self.rhs(node))?;
        let first_child = if let Some(c) = Cond::of(&condition) {
            Some(c.predicate())
        } else if let Some(c) = Case::of(&condition) {
            c.predicate()
        } else if ptype(&condition) == PType::Begin {
            begin_children(&condition).into_iter().next()
        } else {
            None
        };
        let is_ternary = |n: &Node| Cond::of(n).is_some_and(|c| c.ternary());
        if is_ternary(&condition) || first_child.as_ref().is_some_and(is_ternary) {
            self.ternary_move_inside(rw, node, &condition)
        } else if let Some(c) = Case::of(&condition) {
            self.case_move_inside(rw, node, c)
        } else if let Some(c) = Cond::of(&condition) {
            self.if_move_inside(rw, node, c)
        } else {
            Ok(())
        }
    }

    /// `node.source_range.begin.join(condition.source_range.begin)`.
    fn assignment_range(&self, node: &Node<'_>, condition: &Node<'_>) -> (usize, usize) {
        (range(node).0, range(condition).0)
    }

    fn ternary_move_inside(&self, rw: &mut Corrector, node: &Node<'_>, rhs: &Node<'_>) -> R<()> {
        let mut inner = dup(rhs);
        if ptype(rhs) == PType::Begin {
            let ch = begin_children(rhs);
            if ch.len() == 1 {
                inner = dup(&ch[0]);
            }
        }
        // `_condition, if_branch, else_branch = *inner`
        let (if_branch, else_branch) = if let Some(c) = Cond::of(&inner) {
            let [a, b] = c.raw_branches();
            (a.map(|n| range(&n)), b.map(|n| range(&n)))
        } else if let Some(c) = Case::of(&inner) {
            let mut kids: Vec<(usize, usize)> = c.clauses().iter().map(range).collect();
            if let Ok(Some(e)) = c.else_branch() {
                kids.push(range(&e));
            } else if c.else_branch().is_err() {
                kids.push(loc(&c.else_node().unwrap().else_keyword_loc()));
            }
            (kids.first().copied(), kids.get(1).copied())
        } else {
            return Err(CorrectorError::Clobbering);
        };
        let assignment = self.assignment_range(node, rhs);
        if let Some(p) = rhs.as_parentheses_node() {
            let (o, c) = (loc(&p.opening_loc()), loc(&p.closing_loc()));
            rw.remove(o.0, o.1)?;
            rw.remove(c.0, c.1)?;
        }
        rw.remove(assignment.0, assignment.1)?;
        let text = self.s.text(assignment);
        let ib = some(if_branch)?;
        rw.insert_before(ib.0, ib.1, text.as_slice())?;
        let eb = some(else_branch)?;
        rw.insert_before(eb.0, eb.1, text)
    }

    fn if_move_inside(&self, rw: &mut Corrector, node: &Node<'_>, c: Cond<'_>) -> R<()> {
        let column = self.s.column(range(node).0);
        let cn = c.node();
        let assignment = self.assignment_range(node, &cn);
        rw.remove(assignment.0, assignment.1)?;
        let text = self.s.text(assignment);
        let mut branches = vec![];
        c.branches(&mut branches);
        let last_else_line = match branches.last() {
            Some((Some(_), _)) => self.last_parent_else_line(&c),
            _ => return Err(CorrectorError::Clobbering),
        };
        let cond_line = self.s.line(range(&cn).0);
        let ws = WsCtx {
            column,
            cond_line,
            else_loc: c.else_loc(),
            else_branch_line: c.else_branch().map(|e| self.s.line(range(&e).0)),
            end_loc: c.end_loc(),
            last_else_line,
        };
        for (branch, parent_else) in branches {
            let branch = some(branch)?;
            let t = some(tail(&branch))?;
            let tr = range(&t);
            rw.insert_before(tr.0, tr.1, text.as_slice())?;
            self.remove_whitespace_in_branches(rw, &branch, &ws)?;
            let Some(e) = parent_else else { continue };
            if self.s.line(e.0) == cond_line {
                continue;
            }
            self.remove_preceding(rw, e.0, self.s.column(e.0) as i64 - column as i64)?;
        }
        Ok(())
    }

    /// The line of `condition.branches.last.parent.else_branch`.
    fn last_parent_else_line(&self, c: &Cond<'_>) -> Option<usize> {
        match c.else_part() {
            ElsePart::Elsif(i) if !c.ternary() => self.last_parent_else_line(&Cond::If(i)),
            _ => c.else_branch().map(|e| self.s.line(range(&e).0)),
        }
    }

    fn case_move_inside(&self, rw: &mut Corrector, node: &Node<'_>, c: Case<'_>) -> R<()> {
        let column = self.s.column(range(node).0);
        let assignment = self.assignment_range(node, &c.node);
        rw.remove(assignment.0, assignment.1)?;
        let text = self.s.text(assignment);
        let else_branch = c.else_branch().map_err(|_| CorrectorError::Clobbering)?;
        let else_line = else_branch.as_ref().map(|e| self.s.line(range(e).0));
        let mut branches = c.bodies();
        branches.push((else_branch, c.keyword()));
        let cond_line = self.s.line(range(&c.node).0);
        let else_loc = c.else_node().map(|e| loc(&e.else_keyword_loc()));
        let ws = WsCtx {
            column,
            cond_line,
            else_loc,
            else_branch_line: else_line,
            end_loc: Some(c.end_loc()),
            last_else_line: else_line,
        };
        for (branch, keyword) in branches {
            let branch = some(branch)?;
            let t = some(tail(&branch))?;
            let tr = range(&t);
            rw.insert_before(tr.0, tr.1, text.as_slice())?;
            self.remove_whitespace_in_branches(rw, &branch, &ws)?;
            if self.s.line(keyword.0) == cond_line {
                continue;
            }
            self.remove_preceding(
                rw,
                keyword.0,
                self.s.column(keyword.0) as i64 - column as i64,
            )?;
        }
        Ok(())
    }

    fn remove_preceding(&self, rw: &mut Corrector, pos: usize, size: i64) -> R<()> {
        if size < 0 {
            return Err(CorrectorError::Clobbering);
        }
        let b = some(self.s.back_chars(pos, size as usize))?;
        rw.remove(b, pos)
    }

    fn remove_whitespace_in_branches(
        &self,
        rw: &mut Corrector,
        branch: &Node<'_>,
        ws: &WsCtx,
    ) -> R<()> {
        let mut starts = Starts {
            stack: vec![],
            out: vec![],
        };
        starts.visit(branch);
        let mut seen = HashSet::new();
        for p in starts.out {
            if !seen.insert(p) {
                continue;
            }
            let col = self.s.column(p) as i64;
            let k = col - ws.column as i64 - 2;
            if k < 0 {
                continue;
            }
            let Some(b) = self.s.back_chars(p, k as usize) else {
                continue;
            };
            if self.s.raw[b..p]
                .iter()
                .all(|c| matches!(c, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' | b'\0'))
            {
                rw.remove(b, p)?;
            }
        }
        if let Some(e) = ws.else_loc
            && ws.else_branch_line != Some(ws.cond_line)
        {
            self.remove_preceding(rw, e.0, self.s.column(e.0) as i64 - ws.column as i64)?;
        }
        if let Some(e) = ws.end_loc
            && ws.last_else_line != Some(self.s.line(e.0))
        {
            self.remove_preceding(rw, e.0, self.s.column(e.0) as i64 - ws.column as i64)?;
        }
        Ok(())
    }
}

struct WsCtx {
    column: usize,
    cond_line: usize,
    else_loc: Option<(usize, usize)>,
    else_branch_line: Option<usize>,
    end_loc: Option<(usize, usize)>,
    last_else_line: Option<usize>,
}

/// The start offsets of the Parser nodes in a subtree (`each_node`),
/// leaving out direct children of a `dstr`.
struct Starts {
    /// Whether each open branch node is a `dstr`.
    stack: Vec<bool>,
    out: Vec<usize>,
}

impl Starts {
    fn enter(&mut self, node: &Node<'_>) {
        if self.stack.last() == Some(&true) {
            return;
        }
        // Prism nodes with no Parser node at their start.
        if matches!(
            node,
            Node::ElseNode { .. }
                | Node::EnsureNode { .. }
                | Node::BlockNode { .. }
                | Node::NumberedParametersNode { .. }
                | Node::ItParametersNode { .. }
                | Node::ImplicitRestNode { .. }
        ) {
            return;
        }
        self.out.push(range(node).0);
    }
}

impl<'pr> Visit<'pr> for Starts {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(&node);
        self.stack
            .push(node.as_interpolated_string_node().is_some());
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.enter(&node);
    }
}

fn chomp(line: &str) -> &str {
    let l = line.strip_suffix('\n').unwrap_or(line);
    l.strip_suffix('\r').unwrap_or(l)
}

/// `/\s*#{Regexp.escape(assignment).gsub('\ ', '\s*')}/`, item by item.
#[derive(Clone, Copy)]
enum Item {
    Ws,
    Lit(char),
}

/// The leftmost match (as Onigmo finds it: leftmost start, greedy `\s*`).
fn regex_find(pat: &[Item], s: &[char]) -> Option<(usize, usize)> {
    fn m(pat: &[Item], s: &[char], i: usize) -> Option<usize> {
        let Some((first, rest)) = pat.split_first() else {
            return Some(i);
        };
        match first {
            Item::Lit(c) => {
                if i < s.len() && s[i] == *c {
                    m(rest, s, i + 1)
                } else {
                    None
                }
            }
            Item::Ws => {
                let mut e = i;
                while e < s.len() && matches!(s[e], ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r') {
                    e += 1;
                }
                (i..=e).rev().find_map(|t| m(rest, s, t))
            }
        }
    }
    (0..=s.len()).find_map(|i| m(pat, s, i).map(|e| (i, e)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each offense's source and its edits as `(begin, end, replacement)`.
    type Found = Vec<(String, Vec<(usize, usize, String)>)>;

    fn run(src: &str, inside: bool) -> Found {
        let cfg = Config {
            inside,
            single_line_conditions_only: true,
            include_ternary: true,
            max_line_length: Some(120),
            end_align_keyword: true,
            void_values_ok: false,
        };
        let sf = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let mut offs = check(&sf, &NodeIndex::build(&parse.node()), &cfg);
        offs.sort_by_key(|o| o.begin);
        offs.into_iter()
            .map(|o| {
                (
                    src[o.begin..o.end].to_string(),
                    o.edits
                        .into_iter()
                        .map(|e| (e.begin, e.end, String::from_utf8(e.replacement).unwrap()))
                        .collect(),
                )
            })
            .collect()
    }

    #[test]
    fn if_else() {
        let src = "if foo\n  bar = 1\nelse\n  bar = 2\nend\n";
        let o = run(src, false);
        assert_eq!(o.len(), 1);
        assert_eq!(
            o[0].1,
            vec![
                (0, 0, "bar = ".into()),
                (9, 16, "1".into()),
                (24, 31, "2".into()),
                (32, 32, "      ".into())
            ]
        );
    }

    #[test]
    fn no_offense_when_correction_does_not_parse() {
        let src = "if a\n  x = 1, 2\nelsif b\n  x = 3, 4\nelse\n  x = 5\nend\n";
        assert!(run(src, false).is_empty());
    }

    #[test]
    fn inside() {
        let src = "bar = if foo\n        1\n      else\n        2\n      end\n";
        let o = run(src, true);
        assert_eq!(o.len(), 1);
        let mut rw_src = src.to_string();
        for (b, e, r) in o[0].1.iter().rev() {
            rw_src.replace_range(b..e, r);
        }
        assert_eq!(rw_src, "if foo\n  bar = 1\nelse\n  bar = 2\nend\n");
    }

    #[test]
    fn regex() {
        let pat: Vec<Item> = "a = "
            .chars()
            .map(|c| if c == ' ' { Item::Ws } else { Item::Lit(c) })
            .collect();
        let mut full = vec![Item::Ws];
        full.extend(pat);
        let s: Vec<char> = "  a  =   1".chars().collect();
        assert_eq!(regex_find(&full, &s), Some((0, 9)));
    }
}
