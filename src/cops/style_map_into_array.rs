//! `Style/MapIntoArray`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) joins `VariableForce`: every scope's variable
//! table is collected in `after_leaving_scope` before the cop's walk. An
//! `each` block (`any_block` on a `send` with a receiver other than `self`
//! and no arguments) whose Parser parent is a `begin`, `kwbegin` or plain
//! `block` and whose body is a lone `send` of `<<`/`push`/`append` on an
//! `lvar` with one suitable argument is reported when the variable the
//! `lvar` references (found among the scope tables, so a variable replaced
//! by a redeclared argument is not found) is either the single `arg` of a
//! `[].tap` block whose body is this `each` block, or else its last
//! assignment ending before the block is an empty-array `lvasgn` that is
//! the block's sibling in the same `begin`, with exactly one reference and
//! one assignment of the variable between the two.
//!
//! The private `VariableForce` below is `Style/InfiniteLoop`'s (same
//! assignment/reference/scope rules), extended with reference ranges, the
//! `lvar` node a reference came from, assignment details and declaration
//! nodes. A Prism ancestor stack gives the Parser parents upstream asks
//! about:
//!
//! * A `StatementsNode` of two or more statements is a `begin`; one owned
//!   by parentheses, `#{}` or a plain `begin ... end` is that node's
//!   `begin`/`kwbegin` whatever its length; a lone statement's parent is
//!   the owner (`ProgramNode`: none; `BlockNode`/`LambdaNode`: the `block`;
//!   a `BeginNode` with `rescue`: the `rescue`; `ensure` bodies: `ensure`).
//! * `return_value_used?` walks `begin`s while the node is their last
//!   child; `def` (`initialize`, setters), `block` (`each`/`tap`), `for`
//!   and `ensure` are void contexts, everything else uses the value.
//! * `empty_array_tap` looks at the declaration node's grandparent, so a
//!   variable first assigned (or `for`/`rescue`-bound, regexp-captured,
//!   operator-assigned) directly in a `[].tap { |x| ... }` body also takes
//!   the `remove_tap` correction (an upstream quirk).
//!
//! Parser `numblock`/`itblock` only exist from Ruby 2.7/3.4 on; below that a
//! Prism numbered/`it` block is a plain `block`. The correction makes
//! upstream's `replace`/`remove`/`wrap`/`insert_before` calls, and is
//! skipped (offense not correctable) when the block's value is used.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    ArgumentsNode, BlockLocalVariableNode, BlockNode, BlockParameterNode, CallNode, ClassNode,
    DefNode, ElseNode, EnsureNode, ForNode, ForwardingSuperNode, InNode, KeywordRestParameterNode,
    LambdaNode, LocalVariableAndWriteNode, LocalVariableOperatorWriteNode,
    LocalVariableOrWriteNode, LocalVariableReadNode, LocalVariableTargetNode,
    LocalVariableWriteNode, MatchPredicateNode, MatchRequiredNode, MatchWriteNode, ModuleNode,
    MultiWriteNode, Node, OptionalKeywordParameterNode, OptionalParameterNode, ParametersNode,
    PinnedExpressionNode, RequiredKeywordParameterNode, RequiredParameterNode, RescueNode,
    RestParameterNode, SingletonClassNode, StatementsNode, UntilNode, Visit, WhileNode,
};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/MapIntoArray";

pub const COP: super::Cop = super::Cop {
    native: Some(&MapIntoArray),
    status: super::Status::Ported,
    notes: "0 diffs: spec corpus, real-world corpus (--only), adversarial scratch files (VariableForce scoping, tap/asgn paths, return value use, CRLF, multibyte, numbered/it blocks, PreferredMethods), -a/-A by hand",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MapIntoArray;

struct Configured {
    /// `new_method_name`.
    method: String,
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for MapIntoArray {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // config.for_cop('Style/CollectionMethods').dig('PreferredMethods', 'map') || 'map'
        let mut method = "map".to_string();
        if let Some(pm) = config
            .for_cop("Style/CollectionMethods")
            .and_then(|c| c.get("PreferredMethods"))
        {
            match pm {
                Value::Nil => {}
                Value::Hash(h) => match crate::config::value::hget(h, "map") {
                    None | Some(Value::Nil) | Some(Value::Bool(false)) => {}
                    Some(Value::Str(s)) => method = s.clone(),
                    Some(v) => {
                        return Err(format!("unsupported PreferredMethods map {}", v.to_s()));
                    }
                },
                v => return Err(format!("unsupported PreferredMethods {}", v.to_s())),
            }
        }
        let target = config.target_ruby_version();
        Ok(Box::new(Configured {
            method,
            numblock: target >= 2.7,
            itblock: target >= 3.4,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node(), self)
    }
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn node_range(node: &Node<'_>) -> (usize, usize) {
    range(&node.location())
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b) && node_range(a) == node_range(b)
}

fn check(source: &SourceFile, root: &Node<'_>, cfg: &Configured) -> Vec<Offense> {
    let mut vf = VariableForce {
        cfg,
        scopes: Vec::new(),
        vars: Vec::new(),
        in_pattern: false,
        stack: Vec::new(),
        lvar_refs: HashMap::new(),
        tap_params: HashMap::new(),
        cands: Vec::new(),
    };
    vf.push_scope(ScopeKind::Other);
    vf.visit(root);
    let src = &source.raw;
    let msg = format!(
        "Use `{}` instead of `each` to map elements into an array.",
        cfg.method
    );
    let mut out = Vec::new();
    for c in &vf.cands {
        // find_dest_var
        let Some(&vid) = vf.lvar_refs.get(&c.recv) else {
            continue;
        };
        let var = &vf.vars[vid];
        if var.dropped {
            continue;
        }
        // offending_empty_array_tap?
        let tap_offends = var
            .tap
            .as_ref()
            .is_some_and(|t| t.body_single == Some(c.range));
        let asgn = if tap_offends {
            None
        } else {
            // find_closest_assignment
            let Some(a) = var.assigns.iter().rev().find(|a| a.range.1 < c.range.0) else {
                continue;
            };
            if !a.empty {
                continue;
            }
            // dest_used_only_for_mapping?
            let (rb, re) = (a.range.0, c.range.1);
            let inside = |r: &(usize, usize)| r.0 >= rb && r.1 <= re;
            if a.stmts.is_none() || a.stmts != c.stmts {
                continue;
            }
            if var.refs.iter().filter(|r| inside(r)).count() != 1
                || var.assigns.iter().filter(|x| inside(&x.range)).count() != 1
            {
                continue;
            }
            Some(a.range)
        };
        let corrector = if c.used {
            None
        } else {
            correct(src, c, var, asgn).ok()
        };
        out.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: msg.clone(),
            begin: c.range.0,
            end: c.range.1,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }
    out
}

fn correct(
    src: &[u8],
    c: &Cand,
    var: &Var,
    asgn: Option<(usize, usize)>,
) -> Result<Corrector, crate::corrector::CorrectorError> {
    let mut k = Corrector::new(src.len());
    k.replace(c.selector.0, c.selector.1, c.method.as_bytes())?;
    if let Some(t) = &var.tap {
        // remove_tap
        k.remove(t.begin, c.range.0)?;
        k.remove(space_left(src, t.end_kw.0), t.end_kw.1)?;
    } else if let Some((b, e)) = asgn {
        // remove_assignment
        let e = space_right(src, e, true);
        let e = space_right(src, e, false);
        k.remove(b, e)?;
    }
    // correct_push_node
    if c.arg_kwhash {
        k.wrap(c.arg.0, c.arg.1, "{ ", " }")?;
    }
    k.remove(c.push.0, c.arg.0)?;
    k.remove(c.arg.1, c.push.1)?;
    // correct_return_value_handling
    if let Some((name, (b, e))) = &c.next_lvar
        && *name == var.name
    {
        k.remove(space_left(src, *b), *e)?;
    }
    k.insert_before(
        c.range.0,
        c.range.1,
        format!("{} = ", String::from_utf8_lossy(&var.name)),
    )?;
    Ok(k)
}

/// `range_with_surrounding_space(side: :right)` end: spaces and tabs, then
/// newlines when `newlines` (a CRLF is one newline of the buffer).
fn space_right(s: &[u8], mut e: usize, newlines: bool) -> usize {
    while e < s.len() && matches!(s[e], b' ' | b'\t') {
        e += 1;
    }
    if !newlines {
        return e;
    }
    loop {
        if s.get(e) == Some(&b'\n') {
            e += 1;
        } else if s.get(e) == Some(&b'\r') && s.get(e + 1) == Some(&b'\n') {
            e += 2;
        } else {
            return e;
        }
    }
}

/// `range_with_surrounding_space(side: :left)` begin: spaces and tabs,
/// then newlines.
fn space_left(s: &[u8], mut b: usize) -> usize {
    while b > 0 && matches!(s[b - 1], b' ' | b'\t') {
        b -= 1;
    }
    while b > 0 && s[b - 1] == b'\n' {
        b -= 1;
        if b > 0 && s[b - 1] == b'\r' {
            b -= 1;
        }
    }
    b
}

/// An `each` block matching `each_block_with_push?`.
struct Cand {
    /// The `block` node.
    range: (usize, usize),
    selector: (usize, usize),
    /// Start of the pushed-to `lvar`.
    recv: usize,
    /// The push `send` and its argument.
    push: (usize, usize),
    arg: (usize, usize),
    arg_kwhash: bool,
    /// The `StatementsNode` holding the block when its parent is a `begin`.
    stmts: Option<(usize, usize)>,
    /// `return_value_used?`.
    used: bool,
    /// `block.right_sibling` when it is an `lvar`: its name and range.
    next_lvar: Option<(Vec<u8>, (usize, usize))>,
    method: String,
}

/// `empty_array_tap`'s block: `(block (send (array) :tap) (args (arg _)) ...)`.
#[derive(Clone)]
struct Tap {
    begin: usize,
    /// `block_node.loc.end`.
    end_kw: (usize, usize),
    /// The body when it is one statement.
    body_single: Option<(usize, usize)>,
}

fn tap_info(call: &CallNode<'_>) -> Option<(Tap, usize)> {
    if call.name().as_slice() != b"tap" || call.is_safe_navigation() || call.arguments().is_some() {
        return None;
    }
    let recv = call.receiver()?;
    let arr = recv.as_array_node()?;
    if arr.elements().iter().next().is_some() {
        return None;
    }
    let block = call.block()?.as_block_node()?;
    let bp = block.parameters()?.as_block_parameters_node()?;
    if bp.locals().iter().next().is_some() {
        return None;
    }
    let p = bp.parameters()?;
    let reqs: Vec<Node<'_>> = p.requireds().iter().collect();
    if reqs.len() != 1
        || p.optionals().iter().next().is_some()
        || p.posts().iter().next().is_some()
        || p.keywords().iter().next().is_some()
        || p.keyword_rest().is_some()
        || p.block().is_some()
        || p.rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
    {
        return None;
    }
    let req = reqs[0].as_required_parameter_node()?;
    let body_single = block
        .body()
        .and_then(|b| b.as_statements_node())
        .and_then(|s| {
            let v: Vec<Node<'_>> = s.body().iter().collect();
            (v.len() == 1).then(|| node_range(&v[0]))
        });
    Some((
        Tap {
            begin: call.location().start() as usize,
            end_kw: range(&block.closing_loc()),
            body_single,
        },
        req.location().start() as usize,
    ))
}

/// `empty_array_asgn?`'s value.
fn empty_array_value(v: &Node<'_>) -> bool {
    if let Some(a) = v.as_array_node() {
        return a.elements().iter().next().is_none();
    }
    let Some(call) = v.as_call_node() else {
        return false;
    };
    if call.is_safe_navigation() || call.block().is_some() {
        return false;
    }
    let args: Vec<Node<'_>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    let empty_arr = |n: &Node<'_>| {
        n.as_array_node()
            .is_some_and(|a| a.elements().iter().next().is_none())
    };
    match call.receiver() {
        Some(r) if super::util::is_global_const(&r, &[b"Array"]) => match call.name().as_slice() {
            b"[]" => args.is_empty(),
            b"new" => args.is_empty() || (args.len() == 1 && empty_arr(&args[0])),
            _ => false,
        },
        None => call.name().as_slice() == b"Array" && args.len() == 1 && empty_arr(&args[0]),
        _ => false,
    }
}

/// A Parser parent, reconstructed from the Prism ancestor stack.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Nil,
    Begin,
    Kwbegin,
    /// `block`/`numblock`/`itblock`; `plain` is the `block` type, `void`
    /// `BlockNode#void_context?`.
    Block {
        plain: bool,
        void: bool,
    },
    /// A node whose `void_context?` is true (`for`, `ensure`, some `def`s).
    Void,
    /// Any other node.
    Used,
}

struct Pp<'pr> {
    kind: Kind,
    /// Stack index of the Prism node standing for the Parser parent.
    anchor: usize,
    /// The child's right sibling in a `begin`.
    next: Option<Node<'pr>>,
}

fn begin_like(n: &Node<'_>) -> Option<Kind> {
    match n {
        Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. } => Some(Kind::Begin),
        Node::BeginNode { .. } => {
            let b = n.as_begin_node().unwrap();
            (b.begin_keyword_loc().is_some()
                && b.rescue_clause().is_none()
                && b.ensure_clause().is_none()
                && b.else_clause().is_none())
            .then_some(Kind::Kwbegin)
        }
        _ => None,
    }
}

impl<'pr> VariableForce<'_, 'pr> {
    fn pp(&self, kind: Kind, anchor: usize) -> Pp<'pr> {
        Pp {
            kind,
            anchor,
            next: None,
        }
    }

    /// The Parser parent of `stack[i]`.
    fn parent_of(&self, i: usize) -> Pp<'pr> {
        let st = &self.stack;
        if i == 0 {
            return self.pp(Kind::Nil, 0);
        }
        match &st[i - 1] {
            Node::StatementsNode { .. } => {
                let body: Vec<Node<'pr>> = st[i - 1]
                    .as_statements_node()
                    .unwrap()
                    .body()
                    .iter()
                    .collect();
                let len = body.len();
                let next = body
                    .iter()
                    .position(|n| same(n, &st[i]))
                    .and_then(|p| body.into_iter().nth(p + 1));
                if i >= 2
                    && let Some(kind) = begin_like(&st[i - 2])
                {
                    return Pp {
                        kind,
                        anchor: i - 2,
                        next,
                    };
                }
                if len >= 2 {
                    return Pp {
                        kind: Kind::Begin,
                        anchor: i - 1,
                        next,
                    };
                }
                self.owner_pp(i - 1)
            }
            Node::ParenthesesNode { .. } => self.pp(Kind::Begin, i - 1),
            Node::ArgumentsNode { .. } if i >= 2 => self.node_pp(i - 2),
            _ => self.node_pp(i - 1),
        }
    }

    /// The Parser parent of the lone statement of `stack[j]`.
    fn owner_pp(&self, j: usize) -> Pp<'pr> {
        let st = &self.stack;
        if j == 0 {
            return self.pp(Kind::Nil, 0);
        }
        let o = j - 1;
        match &st[o] {
            Node::ProgramNode { .. } => self.pp(Kind::Nil, 0),
            Node::BlockNode { .. } => self.block_pp(o),
            Node::LambdaNode { .. } => self.lambda_pp(o),
            Node::BeginNode { .. } => {
                let b = st[o].as_begin_node().unwrap();
                if b.rescue_clause().is_none() && b.ensure_clause().is_some() {
                    self.pp(Kind::Void, o)
                } else {
                    self.pp(Kind::Used, o)
                }
            }
            _ => self.node_pp(o),
        }
    }

    /// `stack[k]` as a Parser parent.
    fn node_pp(&self, k: usize) -> Pp<'pr> {
        let st = &self.stack;
        match &st[k] {
            Node::ProgramNode { .. } => self.pp(Kind::Nil, 0),
            Node::ForNode { .. } | Node::EnsureNode { .. } => self.pp(Kind::Void, k),
            Node::DefNode { .. } => {
                let d = st[k].as_def_node().unwrap();
                let name = d.name();
                let name = name.as_slice();
                let assignment =
                    name.ends_with(b"=") && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=");
                let void = (d.receiver().is_none() && name == b"initialize") || assignment;
                self.pp(if void { Kind::Void } else { Kind::Used }, k)
            }
            Node::BlockNode { .. } => self.block_pp(k),
            Node::LambdaNode { .. } => self.lambda_pp(k),
            Node::ParenthesesNode { .. } => self.pp(Kind::Begin, k),
            _ => self.pp(Kind::Used, k),
        }
    }

    fn plain(&self, kind: super::util::BlockKind) -> bool {
        use super::util::BlockKind;
        match kind {
            BlockKind::Block => true,
            BlockKind::Numblock => !self.cfg.numblock,
            BlockKind::Itblock => !self.cfg.itblock,
        }
    }

    /// The Parser block for the `BlockNode` at `stack[k]` (anchored at its call).
    fn block_pp(&self, k: usize) -> Pp<'pr> {
        let st = &self.stack;
        let b = st[k].as_block_node().unwrap();
        let plain = self.plain(super::util::block_kind(&b));
        let anchor = k.saturating_sub(1);
        let void = st
            .get(anchor)
            .and_then(|n| n.as_call_node())
            .is_some_and(|c| matches!(c.name().as_slice(), b"each" | b"tap"));
        self.pp(Kind::Block { plain, void }, anchor)
    }

    fn lambda_pp(&self, k: usize) -> Pp<'pr> {
        let l = self.stack[k].as_lambda_node().unwrap();
        let kind = match l.parameters() {
            Some(p) if p.as_numbered_parameters_node().is_some() => {
                super::util::BlockKind::Numblock
            }
            Some(p) if p.as_it_parameters_node().is_some() => super::util::BlockKind::Itblock,
            _ => super::util::BlockKind::Block,
        };
        let plain = self.plain(kind);
        self.pp(Kind::Block { plain, void: false }, k)
    }

    /// The Parser parent of the Parser node `pp` stands for.
    fn parent_of_pp(&self, pp: &Pp<'pr>) -> Pp<'pr> {
        match pp.kind {
            Kind::Nil => self.pp(Kind::Nil, 0),
            Kind::Begin if matches!(self.stack[pp.anchor], Node::StatementsNode { .. }) => {
                self.owner_pp(pp.anchor)
            }
            _ => self.parent_of(pp.anchor),
        }
    }

    /// `return_value_used?` for `stack[i]`.
    fn return_value_used(&self, i: usize) -> bool {
        let mut pp = self.parent_of(i);
        loop {
            match pp.kind {
                Kind::Nil | Kind::Void => return false,
                Kind::Used => return true,
                Kind::Block { void, .. } => return !void,
                Kind::Begin | Kind::Kwbegin => {
                    if pp.next.is_some() {
                        return false;
                    }
                    pp = self.parent_of_pp(&pp);
                }
            }
        }
    }

    /// `empty_array_tap` on a declaration node whose Parser grandparent is `gp`.
    fn tap_of(&self, gp: &Pp<'pr>) -> Option<Tap> {
        if !matches!(gp.kind, Kind::Block { plain: true, .. }) {
            return None;
        }
        let call = self.stack.get(gp.anchor)?.as_call_node()?;
        tap_info(&call).map(|(t, _)| t)
    }

    /// The tap block of a declaration at the top of the stack whose Parser
    /// parent is the top node's (an `lvasgn`, `match_with_lvasgn`).
    fn decl_tap_top(&self) -> Option<Tap> {
        let top = self.stack.len().checked_sub(1)?;
        let p = self.parent_of(top);
        let gp = self.parent_of_pp(&p);
        self.tap_of(&gp)
    }

    fn candidate(&mut self, node: &CallNode<'pr>) {
        // each_block_with_push?
        if node.name().as_slice() != b"each"
            || node.is_safe_navigation()
            || node.arguments().is_some()
        {
            return;
        }
        match node.receiver() {
            None => return,
            Some(r) if r.as_self_node().is_some() => return,
            _ => {}
        }
        let Some(block) = node.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        let Some(stmts) = block.body().and_then(|b| b.as_statements_node()) else {
            return;
        };
        let body: Vec<Node<'pr>> = stmts.body().iter().collect();
        if body.len() != 1 {
            return;
        }
        let Some(push) = body[0].as_call_node() else {
            return;
        };
        if push.is_safe_navigation()
            || push.block().is_some()
            || !matches!(push.name().as_slice(), b"<<" | b"push" | b"append")
        {
            return;
        }
        let Some(recv) = push
            .receiver()
            .and_then(|r| r.as_local_variable_read_node())
        else {
            return;
        };
        let args: Vec<Node<'pr>> = push
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if args.len() != 1 {
            return;
        }
        let arg = &args[0];
        // suitable_argument_node?
        match arg {
            Node::SplatNode { .. } | Node::ForwardingArgumentsNode { .. } => return,
            Node::KeywordHashNode { .. } => {
                let els: Vec<Node<'pr>> = arg
                    .as_keyword_hash_node()
                    .unwrap()
                    .elements()
                    .iter()
                    .collect();
                if els.len() == 1
                    && els[0]
                        .as_assoc_splat_node()
                        .is_some_and(|s| s.value().is_none())
                {
                    return;
                }
            }
            _ => {}
        }
        let i = self.stack.len() - 1;
        let pp = self.parent_of(i);
        let stmts_id = match pp.kind {
            Kind::Begin | Kind::Kwbegin => {
                // The `StatementsNode` holding the block.
                if matches!(self.stack[i - 1], Node::StatementsNode { .. }) {
                    Some(node_range(&self.stack[i - 1]))
                } else {
                    None
                }
            }
            Kind::Block { plain: true, .. } => None,
            _ => return,
        };
        let next_lvar = pp.next.and_then(|n| {
            n.as_local_variable_read_node()
                .map(|l| (l.name().as_slice().to_vec(), node_range(&n)))
        });
        let used = self.return_value_used(i);
        let Some(selector) = node.message_loc() else {
            return;
        };
        self.cands.push(Cand {
            range: node_range(&node.as_node()),
            selector: range(&selector),
            recv: recv.location().start() as usize,
            push: super::util::send_range(&push),
            arg: node_range(arg),
            arg_kwhash: matches!(arg, Node::KeywordHashNode { .. }),
            stmts: stmts_id,
            used,
            next_lvar,
            method: self.cfg.method.clone(),
        });
    }

    fn push_if_new(&mut self, node: Node<'pr>) -> bool {
        if self.stack.last().is_some_and(|t| same(t, &node)) {
            return false;
        }
        self.stack.push(node);
        true
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    /// `block`/`numblock`/`itblock`: name lookup continues outwards.
    Block,
    /// `def`/`defs`.
    Def,
    /// The top level, `class`, `sclass`, `module`.
    Other,
}

struct Scope {
    kind: ScopeKind,
    vars: HashMap<Vec<u8>, usize>,
}

/// One assignment of a variable.
struct Asgn {
    range: (usize, usize),
    /// `empty_array_asgn?`.
    empty: bool,
    /// The `StatementsNode` it is a statement of.
    stmts: Option<(usize, usize)>,
}

/// A `VariableForce::Variable`.
struct Var {
    name: Vec<u8>,
    argument: bool,
    def_scope: bool,
    /// Replaced in its scope's table by a later declaration.
    dropped: bool,
    /// `empty_array_tap(declaration_node)`.
    tap: Option<Tap>,
    assigns: Vec<Asgn>,
    /// Reference node ranges.
    refs: Vec<(usize, usize)>,
}

struct VariableForce<'c, 'pr> {
    cfg: &'c Configured,
    scopes: Vec<Scope>,
    vars: Vec<Var>,
    in_pattern: bool,
    /// Prism ancestors of the node being visited (itself included).
    stack: Vec<Node<'pr>>,
    /// `lvar` start -> the variable it references.
    lvar_refs: HashMap<usize, usize>,
    /// A `[].tap { |x| }` parameter's start -> its block.
    tap_params: HashMap<usize, Tap>,
    cands: Vec<Cand>,
}

impl<'pr> VariableForce<'_, 'pr> {
    fn push_scope(&mut self, kind: ScopeKind) {
        self.scopes.push(Scope {
            kind,
            vars: HashMap::new(),
        });
    }

    fn find(&self, name: &[u8]) -> Option<usize> {
        for scope in self.scopes.iter().rev() {
            if let Some(&v) = scope.vars.get(name) {
                return Some(v);
            }
            if scope.kind != ScopeKind::Block {
                return None;
            }
        }
        None
    }

    fn declare(&mut self, name: &[u8], argument: bool, tap: Option<Tap>) -> usize {
        let id = self.vars.len();
        let scope = self.scopes.last_mut().unwrap();
        self.vars.push(Var {
            name: name.to_vec(),
            argument,
            def_scope: scope.kind == ScopeKind::Def,
            dropped: false,
            tap,
            assigns: Vec::new(),
            refs: Vec::new(),
        });
        if let Some(old) = scope.vars.insert(name.to_vec(), id) {
            self.vars[old].dropped = true;
        }
        id
    }

    fn declare_unless_exists<F: FnOnce(&Self) -> Option<Tap>>(&mut self, name: &[u8], tap: F) {
        if self.find(name).is_none() {
            let t = tap(self);
            self.declare(name, false, t);
        }
    }

    fn assign(&mut self, name: &[u8], asgn: Asgn) {
        if let Some(v) = self.find(name) {
            self.vars[v].assigns.push(asgn);
        }
    }

    fn reference(&mut self, name: &[u8], r: (usize, usize)) -> Option<usize> {
        let v = self.find(name)?;
        self.vars[v].refs.push(r);
        Some(v)
    }

    fn accessible(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for scope in self.scopes.iter().rev() {
            out.extend(scope.vars.values().copied());
            if scope.kind != ScopeKind::Block {
                break;
            }
        }
        out
    }

    fn scope<F: FnOnce(&mut Self)>(&mut self, kind: ScopeKind, f: F) {
        let saved = std::mem::replace(&mut self.in_pattern, false);
        self.push_scope(kind);
        f(self);
        self.scopes.pop();
        self.in_pattern = saved;
    }

    fn pattern(&mut self, node: &Node<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, true);
        self.visit(node);
        self.in_pattern = saved;
    }

    fn param(&mut self, name: Option<ruby_prism::ConstantId<'_>>, start: usize) {
        if let Some(n) = name {
            let tap = self.tap_params.get(&start).cloned();
            self.declare(n.as_slice(), true, tap);
        }
    }

    fn simple_asgn(range: (usize, usize)) -> Asgn {
        Asgn {
            range,
            empty: false,
            stmts: None,
        }
    }

    /// An operator assignment: the `lvasgn` child declares (its Parser
    /// parent is the operator node at the top of the stack).
    fn op_asgn(
        &mut self,
        name: &[u8],
        whole: (usize, usize),
        value: &Node<'pr>,
        nl: (usize, usize),
    ) {
        self.declare_unless_exists(name, |s| {
            let top = s.stack.len().checked_sub(1)?;
            let gp = s.parent_of(top);
            s.tap_of(&gp)
        });
        self.reference(name, whole);
        self.visit(value);
        self.assign(name, Self::simple_asgn(nl));
    }
}

fn first_arg_has_children(node: &Node<'_>) -> bool {
    match node {
        Node::NilNode { .. }
        | Node::TrueNode { .. }
        | Node::FalseNode { .. }
        | Node::SelfNode { .. }
        | Node::ForwardingArgumentsNode { .. } => false,
        Node::SuperNode { .. } => node
            .as_super_node()
            .is_some_and(|s| s.arguments().is_some() || s.block().is_some()),
        Node::YieldNode { .. } => node
            .as_yield_node()
            .is_some_and(|y| y.arguments().is_some()),
        Node::ForwardingSuperNode { .. } => node
            .as_forwarding_super_node()
            .is_some_and(|s| s.block().is_some()),
        Node::ArrayNode { .. } => node
            .as_array_node()
            .is_some_and(|a| a.elements().iter().next().is_some()),
        Node::HashNode { .. } => node
            .as_hash_node()
            .is_some_and(|h| h.elements().iter().next().is_some()),
        Node::ParenthesesNode { .. } => node
            .as_parentheses_node()
            .is_some_and(|p| p.body().is_some()),
        Node::SplatNode { .. } => node
            .as_splat_node()
            .is_some_and(|s| s.expression().is_some()),
        _ => true,
    }
}

impl<'pr> Visit<'pr> for VariableForce<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.stack.pop();
    }

    // Typed children are visited without the enter/leave hooks; keep them
    // on the stack too.
    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_statements_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_arguments_node(&mut self, node: &ArgumentsNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_arguments_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_parameters_node(&mut self, node: &ParametersNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_parameters_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_else_node(&mut self, node: &ElseNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_else_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_ensure_node(&mut self, node: &EnsureNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_ensure_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_rescue_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        let name = node.name();
        let name = name.as_slice();
        self.declare_unless_exists(name, |s| s.decl_tap_top());
        let value = node.value();
        self.visit(&value);
        let top = self.stack.len() - 1;
        let stmts = (top >= 1 && matches!(self.stack[top - 1], Node::StatementsNode { .. }))
            .then(|| node_range(&self.stack[top - 1]));
        self.assign(
            name,
            Asgn {
                range: range(&node.location()),
                empty: empty_array_value(&value),
                stmts,
            },
        );
    }

    fn visit_local_variable_target_node(&mut self, node: &LocalVariableTargetNode<'pr>) {
        let name = node.name();
        let name = name.as_slice();
        let in_pattern = self.in_pattern;
        self.declare_unless_exists(name, |s| {
            if in_pattern {
                return None;
            }
            let top = s.stack.len().checked_sub(1)?;
            if top >= 1
                && matches!(
                    s.stack[top - 1],
                    Node::MultiWriteNode { .. } | Node::MultiTargetNode { .. }
                )
            {
                return None;
            }
            s.decl_tap_top()
        });
        if !in_pattern {
            self.assign(name, Self::simple_asgn(range(&node.location())));
        }
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        let name = node.name();
        self.op_asgn(
            name.as_slice(),
            range(&node.location()),
            &node.value(),
            range(&node.name_loc()),
        );
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        let name = node.name();
        self.op_asgn(
            name.as_slice(),
            range(&node.location()),
            &node.value(),
            range(&node.name_loc()),
        );
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        let name = node.name();
        self.op_asgn(
            name.as_slice(),
            range(&node.location()),
            &node.value(),
            range(&node.name_loc()),
        );
    }

    fn visit_local_variable_read_node(&mut self, node: &LocalVariableReadNode<'pr>) {
        let r = range(&node.location());
        if let Some(v) = self.reference(node.name().as_slice(), r) {
            self.lvar_refs.insert(r.0, v);
        }
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        let names: Vec<Vec<u8>> = node
            .targets()
            .iter()
            .filter_map(|t| t.as_local_variable_target_node())
            .map(|t| t.name().as_slice().to_vec())
            .collect();
        for n in &names {
            self.declare_unless_exists(n, |s| s.decl_tap_top());
        }
        let call = node.call();
        if let Some(args) = call.arguments() {
            self.visit_arguments_node(&args);
        }
        if let Some(recv) = call.receiver() {
            self.visit(&recv);
        }
        let r = range(&node.location());
        for n in &names {
            self.assign(n, Self::simple_asgn(r));
        }
    }

    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        self.visit(&node.value());
        for n in node.lefts().iter() {
            self.visit(&n);
        }
        if let Some(r) = node.rest() {
            self.visit(&r);
        }
        for n in node.rights().iter() {
            self.visit(&n);
        }
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        if node.is_begin_modifier() {
            if let Some(s) = node.statements() {
                self.visit_statements_node(&s);
            }
            self.visit(&node.predicate());
        } else {
            ruby_prism::visit_while_node(self, node);
        }
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        if node.is_begin_modifier() {
            if let Some(s) = node.statements() {
                self.visit_statements_node(&s);
            }
            self.visit(&node.predicate());
        } else {
            ruby_prism::visit_until_node(self, node);
        }
    }

    fn visit_for_node(&mut self, node: &ForNode<'pr>) {
        self.visit(&node.collection());
        self.visit(&node.index());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        let pattern = node.pattern();
        let guard = match &pattern {
            Node::IfNode { .. } => {
                let n = pattern.as_if_node().unwrap();
                Some((n.statements(), n.predicate()))
            }
            Node::UnlessNode { .. } => {
                let n = pattern.as_unless_node().unwrap();
                Some((n.statements(), n.predicate()))
            }
            _ => None,
        };
        match guard {
            Some((statements, predicate)) => {
                if let Some(s) = statements {
                    for p in s.body().iter() {
                        self.pattern(&p);
                    }
                }
                self.visit(&predicate);
            }
            None => self.pattern(&pattern),
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.pattern(&node.pattern());
    }

    fn visit_pinned_expression_node(&mut self, node: &PinnedExpressionNode<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, false);
        self.visit(&node.expression());
        self.in_pattern = saved;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.candidate(node);
        if let Some((tap, param)) = tap_info(node) {
            self.tap_params.insert(param, tap);
        }
        // `process_send` (a `csend` is not a `send`).
        if node.name().as_slice() == b"binding" && !node.is_safe_navigation() {
            let first = node
                .arguments()
                .and_then(|a| a.arguments().iter().next())
                .or_else(|| {
                    node.block()
                        .filter(|b| matches!(b, Node::BlockArgumentNode { .. }))
                });
            if first.is_none_or(|a| !first_arg_has_children(&a)) {
                let r = super::util::send_range(node);
                for v in self.accessible() {
                    self.vars[v].refs.push(r);
                }
            }
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        // `process_zero_arity_super`: the `zsuper` node, without a block.
        let loc = node.location();
        let begin = loc.start() as usize;
        let r = if node.block().is_some() {
            (begin, begin + 5)
        } else {
            range(&loc)
        };
        for v in self.accessible() {
            if self.vars[v].argument && self.vars[v].def_scope {
                self.vars[v].refs.push(r);
            }
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        self.scope(ScopeKind::Block, |s| ruby_prism::visit_block_node(s, node));
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.scope(ScopeKind::Block, |s| ruby_prism::visit_lambda_node(s, node));
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        self.scope(ScopeKind::Def, |s| {
            if let Some(p) = node.parameters() {
                s.visit_parameters_node(&p);
            }
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        self.visit(&node.constant_path());
        if let Some(sc) = node.superclass() {
            self.visit(&sc);
        }
        self.scope(ScopeKind::Other, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.visit(&node.constant_path());
        self.scope(ScopeKind::Other, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        self.visit(&node.expression());
        self.scope(ScopeKind::Other, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_required_parameter_node(&mut self, node: &RequiredParameterNode<'pr>) {
        self.param(Some(node.name()), node.location().start() as usize);
    }

    fn visit_optional_parameter_node(&mut self, node: &OptionalParameterNode<'pr>) {
        self.param(Some(node.name()), usize::MAX);
        self.visit(&node.value());
    }

    fn visit_rest_parameter_node(&mut self, node: &RestParameterNode<'pr>) {
        self.param(node.name(), usize::MAX);
    }

    fn visit_required_keyword_parameter_node(&mut self, node: &RequiredKeywordParameterNode<'pr>) {
        self.param(Some(node.name()), usize::MAX);
    }

    fn visit_optional_keyword_parameter_node(&mut self, node: &OptionalKeywordParameterNode<'pr>) {
        self.param(Some(node.name()), usize::MAX);
        self.visit(&node.value());
    }

    fn visit_keyword_rest_parameter_node(&mut self, node: &KeywordRestParameterNode<'pr>) {
        self.param(node.name(), usize::MAX);
    }

    fn visit_block_parameter_node(&mut self, node: &BlockParameterNode<'pr>) {
        self.param(node.name(), usize::MAX);
    }

    fn visit_block_local_variable_node(&mut self, node: &BlockLocalVariableNode<'pr>) {
        self.param(Some(node.name()), usize::MAX);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cfg() -> Configured {
        Configured {
            method: "map".into(),
            numblock: true,
            itblock: true,
        }
    }

    fn run(src: &str) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&file, &result.node(), &cfg())
    }

    fn corrected(src: &str) -> String {
        let offs = run(src);
        assert_eq!(offs.len(), 1, "{src:?}");
        let c = offs[0].corrector.as_ref().expect("correction");
        String::from_utf8(c.rewrite(src.as_bytes())).unwrap()
    }

    #[test]
    fn offenses() {
        assert_eq!(
            run("dest = []\nsrc.each { |e| dest << e * 2 }\ndest\n").len(),
            1
        );
        assert_eq!(
            run("dest = []\nsrc.each { |e| dest << e; puts e }\n").len(),
            0
        );
        assert_eq!(run("dest = [1]\nsrc.each { |e| dest << e }\n").len(), 0);
        assert_eq!(run("dest = []\nsrc.each { |e| dest << dest }\n").len(), 0);
        assert_eq!(run("dest = []\nsrc&.each { |e| dest << e }\n").len(), 0);
        assert_eq!(run("dest = []\nself.each { |e| dest << e }\n").len(), 0);
        assert_eq!(run("dest = []\nsrc.each { |e| dest.push(*e) }\n").len(), 0);
        assert_eq!(
            run("[].tap { |dest| src.each { |e| dest << e } }\n").len(),
            1
        );
        assert_eq!(
            run("[].tap { |dest| src.each { |e| dest << e }; x }\n").len(),
            0
        );
        assert_eq!(
            run("def f\n  dest = []\n  src.each { |e| dest << e }\nend\n").len(),
            1
        );
        assert_eq!(run("dest = Array.new\nsrc.each { dest << _1 }\n").len(), 1);
    }

    #[test]
    fn corrections() {
        assert_eq!(
            corrected("dest = []\nsrc.each { |e| dest << e * 2 }\ndest\n"),
            "dest = src.map { |e| e * 2 }\n"
        );
        assert_eq!(
            corrected("[].tap do |dest|\n  src.each { |e| dest.push(a: e) }\nend\n"),
            "dest = src.map { |e| { a: e } }\n"
        );
        // The value of the last statement of a method is used.
        let offs = run("def f\n  dest = []\n  src.each { |e| dest << e }\nend\n");
        assert!(!offs[0].correctable);
    }
}
