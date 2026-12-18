//! `Style/DoubleNegation`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags `!!x` (`(send (send _ :!) :!)`, both
//! `send`s, no arguments, the outer selector `!`) unless it is part of a
//! longer negation or, under `allowed_in_returns`, in a "return position".
//! That last test walks Parser ancestors (`node.parent`) and looks at the
//! last Parser child of the enclosing method body, so this port rebuilds
//! the Parser view of exactly what it reads:
//!
//! * The ancestors. The visitor keeps a stack of Prism nodes; at a
//!   candidate it maps them, innermost first, onto the Parser ancestors
//!   that matter: `begin` (with its last line), `pair`/`hash`/`array`,
//!   `return`, the `conditional?` types (`if`, `while`, `until`, `case`,
//!   `case_match`), `def`/`defs`, a `define_method`/`define_singleton_method`
//!   block, or anything else. Prism-only wrappers (`ArgumentsNode`,
//!   `ElseNode`, `BlockNode`, a one-statement `StatementsNode`) have no
//!   Parser node. A `StatementsNode` of two or more statements is a Parser
//!   `begin`, except directly inside parentheses or `#{}` (which are the
//!   `begin` themselves) and inside a plain `begin ... end` (`kwbegin`
//!   holds the statements). A call with a literal block is Parser
//!   `(block (send ...) args body)`: coming from the block body only the
//!   `block` is an ancestor, coming from the receiver or arguments the
//!   `send` is too. `begin ... end while` is `while_post` (not a
//!   conditional); an `if`/`unless` that is an `in` pattern's guard is
//!   `if_guard`. Parser's `elsif` `if` ends at its last branch (or `else`
//!   / `then` / condition), not at the shared `end`.
//! * `find_last_child`: the def body as Parser builds it (`rescue`/`ensure`
//!   wrappers from Prism's implicit `BeginNode`, a modifier `rescue`), then
//!   `child_nodes.last` of a single body statement: Parser's children per
//!   node type (a call's arguments and `&blk`, a block's body or `args`,
//!   `unless` with its branches swapped, `case`'s `else`, a regexp's
//!   `regopt`, ...), else Prism's last child, which agrees with Parser for
//!   the remaining types. Only its type (`pair`/`hash`), whether its parent
//!   is an `array`, and its first and last lines are read. A Parser `args`
//!   with no parameters has no location.
//! * Upstream's `NoMethodError`s (a nil body or last child, a location-less
//!   `args`) are reproduced as cop errors, with no offense.

use super::nodes::{Id, Kind as K, NodeIndex};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::LineIndex;
use ruby_prism::{BeginNode, CallNode, DefNode, IfNode, Node, StatementsNode, Visit};

pub const COP_NAME: &str = "Style/DoubleNegation";

const MSG: &str = "Avoid the use of double negation (`!!`).";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DoubleNegation),
    notes: "zero diffs: spec corpus, 5 repos (default + src), EnforcedStyle forbidden, adversarial set (Ruby 2.7/3.3/3.4, upstream NoMethodErrors at same nodes); autocorrect a/A (repos, specs)",
};

pub struct DoubleNegation;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    AllowedInReturns,
    Forbidden,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for DoubleNegation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) {
            Some("allowed_in_returns") => Style::AllowedInReturns,
            Some("forbidden") => Style::Forbidden,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let idx = file.source.line_index();
        let mut c = Checker {
            idx,
            len: file.source.raw.len(),
            style: self.style,
            nodes: file.nodes(),
            offenses: Vec::new(),
            errors: Vec::new(),
        };
        for (id, call) in c.nodes.calls() {
            c.check(id, &call);
        }
        for (begin, message) in c.errors {
            let (line, column) = idx.line_col(begin);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: format!("undefined method `{message}' for nil"),
            });
        }
        c.offenses
    }
}

/// A Parser ancestor, as far as the cop tells them apart.
enum Anc<'pr> {
    /// `begin`, with its last line.
    Begin(usize),
    /// `pair`, `hash` or `array`.
    Enumerable,
    Return,
    /// `if`/`while`/`until`/`case`/`case_match`, with its last line.
    Conditional(usize),
    Def(DefNode<'pr>),
    /// A `define_method`/`define_singleton_method` block: its `send`.
    DefineMethod(CallNode<'pr>),
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Pair,
    Hash,
    Other,
}

/// A Parser node in a child position: its type (as far as the cop asks)
/// and its expression range (`None`: an `args` without location).
#[derive(Clone, Copy)]
struct PChild {
    kind: Kind,
    range: Option<(usize, usize)>,
}

impl PChild {
    fn other(start: usize, end: usize) -> PChild {
        PChild {
            kind: Kind::Other,
            range: Some((start, end)),
        }
    }
}

/// `find_last_child`'s result: the child and whether its parent is an
/// `array`.
#[derive(Clone, Copy)]
struct LastChild {
    child: PChild,
    parent_array: bool,
}

/// The NoMethodError upstream raises: the method called on nil.
type Crash = &'static str;

struct Checker<'a, 'pr> {
    idx: &'a LineIndex,
    len: usize,
    style: Style,
    nodes: &'a NodeIndex<'pr>,
    offenses: Vec<Offense>,
    /// (start of the node whose `on_send` raised, method called on nil).
    errors: Vec<(usize, Crash)>,
}

fn loc_range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn is_send_bang(c: &CallNode<'_>) -> bool {
    c.name().as_slice() == b"!" && !c.is_safe_navigation()
}

fn no_args(c: &CallNode<'_>) -> bool {
    c.arguments().is_none() && c.block().is_none()
}

impl<'a, 'pr> Checker<'a, 'pr> {
    /// The stack the old visitor kept at `id` (outermost first, `id`
    /// included): each node `visit_branch_node_enter` saw, plus another
    /// copy of each typed child `enter_typed_children!` pushed (so an
    /// entered one of those kinds is there twice).
    fn stack(&self, id: Id) -> Vec<&'a Node<'pr>> {
        let nodes = self.nodes;
        let mut chain: Vec<Id> = nodes.ancestors(id).collect();
        chain.reverse();
        chain.push(id);
        let mut stack = Vec::with_capacity(chain.len() + 4);
        for a in chain {
            if nodes.entered(a) {
                stack.push(nodes.node(a));
            }
            if matches!(
                nodes.kind(a),
                K::ArgumentsNode
                    | K::BlockArgumentNode
                    | K::BlockNode
                    | K::ElseNode
                    | K::EnsureNode
                    | K::ParametersNode
                    | K::RescueNode
                    | K::StatementsNode
            ) {
                stack.push(nodes.node(a));
            }
        }
        stack
    }

    fn line(&self, byte: usize) -> usize {
        self.idx.line_of(byte)
    }

    fn check(&mut self, id: Id, call: &CallNode<'pr>) {
        // `(send (send _ :!) :!)` and `prefix_bang?`.
        if !is_send_bang(call) || !no_args(call) {
            return;
        }
        let Some(inner) = call.receiver().and_then(|r| r.as_call_node()) else {
            return;
        };
        if !is_send_bang(&inner) || !no_args(&inner) {
            return;
        }
        let Some(sel) = call.message_loc() else {
            return;
        };
        if sel.as_slice() != b"!" {
            return;
        }
        let range = loc_range(&call.as_node());
        // The stack's top is `call` itself.
        let stack = self.stack(id);
        let n = stack.len();
        let ancestors = &stack[..n.saturating_sub(1)];
        // part_of_longer_negation?
        if let Some(parent) = ancestors.last().and_then(|p| p.as_call_node())
            && is_send_bang(&parent)
            && parent
                .receiver()
                .is_some_and(|r| loc_range(&r) == range && r.as_call_node().is_some())
        {
            return;
        }
        if inner
            .receiver()
            .and_then(|r| r.as_call_node())
            .is_some_and(|r| is_send_bang(&r))
        {
            return;
        }
        if self.style == Style::AllowedInReturns {
            let ancs = self.parser_ancestors(ancestors, call.as_node());
            match self.allowed_in_returns(range, &ancs) {
                Ok(true) => return,
                Ok(false) => {}
                Err(m) => {
                    self.errors.push((range.0, m));
                    return;
                }
            }
        }
        let (sb, se) = (sel.start() as usize, sel.end() as usize);
        let mut corrector = Corrector::new(self.len);
        let ok = corrector.remove(sb, se).is_ok()
            && corrector.insert_after(range.0, range.1, ".nil?").is_ok();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: sb,
            end: se,
            correctable: true,
            corrector: ok.then_some(corrector),
            ..Default::default()
        });
    }

    /// The Parser ancestors of `node` (innermost first), from its Prism
    /// ancestors (outermost first).
    fn parser_ancestors(&self, prism: &[&Node<'pr>], node: Node<'pr>) -> Vec<Anc<'pr>> {
        let mut out = Vec::new();
        for i in (0..prism.len()).rev() {
            let child = if i + 1 < prism.len() {
                prism[i + 1]
            } else {
                &node
            };
            let grand = if i > 0 { Some(prism[i - 1]) } else { None };
            self.map_ancestor(prism[i], child, grand, &mut out);
        }
        out
    }

    fn map_ancestor(
        &self,
        a: &Node<'pr>,
        child: &Node<'pr>,
        grand: Option<&Node<'pr>>,
        out: &mut Vec<Anc<'pr>>,
    ) {
        if let Some(s) = a.as_statements_node() {
            let holder = grand.is_some_and(|g| {
                g.as_parentheses_node().is_some()
                    || g.as_embedded_statements_node().is_some()
                    || g.as_begin_node().is_some_and(|b| {
                        b.begin_keyword_loc().is_some()
                            && b.rescue_clause().is_none()
                            && b.ensure_clause().is_none()
                    })
            });
            if s.body().len() >= 2 && !holder {
                out.push(Anc::Begin(self.line(s.location().end() as usize)));
            }
        } else if a.as_parentheses_node().is_some() || a.as_embedded_statements_node().is_some() {
            out.push(Anc::Begin(self.line(a.location().end() as usize)));
        } else if a.as_arguments_node().is_some()
            || a.as_else_node().is_some()
            || a.as_block_node().is_some()
            || a.as_program_node().is_some()
        {
        } else if a.as_return_node().is_some() {
            out.push(Anc::Return);
        } else if a.as_assoc_node().is_some()
            || a.as_hash_node().is_some()
            || a.as_keyword_hash_node().is_some()
            || a.as_array_node().is_some()
        {
            out.push(Anc::Enumerable);
        } else if let Some(n) = a.as_if_node() {
            if grand
                .and_then(|g| g.as_in_node())
                .is_some_and(|g| loc_range(&g.pattern()) == loc_range(a))
            {
                out.push(Anc::Other);
            } else {
                let end = if is_elsif(&n) {
                    elsif_end(&n)
                } else {
                    n.location().end() as usize
                };
                out.push(Anc::Conditional(self.line(end)));
            }
        } else if a.as_unless_node().is_some() {
            if grand
                .and_then(|g| g.as_in_node())
                .is_some_and(|g| loc_range(&g.pattern()) == loc_range(a))
            {
                out.push(Anc::Other);
            } else {
                out.push(Anc::Conditional(self.line(a.location().end() as usize)));
            }
        } else if let Some(w) = a.as_while_node() {
            out.push(if w.is_begin_modifier() {
                Anc::Other
            } else {
                Anc::Conditional(self.line(a.location().end() as usize))
            });
        } else if let Some(w) = a.as_until_node() {
            out.push(if w.is_begin_modifier() {
                Anc::Other
            } else {
                Anc::Conditional(self.line(a.location().end() as usize))
            });
        } else if a.as_case_node().is_some() || a.as_case_match_node().is_some() {
            out.push(Anc::Conditional(self.line(a.location().end() as usize)));
        } else if let Some(d) = a.as_def_node() {
            out.push(Anc::Def(d));
        } else if let Some(c) = a.as_call_node() {
            let literal_block = c.block().is_some_and(|b| b.as_block_node().is_some());
            if child.as_block_node().is_none() {
                out.push(Anc::Other);
            }
            if literal_block {
                let name = c.name().as_slice();
                if !c.is_safe_navigation()
                    && (name == b"define_method" || name == b"define_singleton_method")
                {
                    out.push(Anc::DefineMethod(c));
                } else {
                    out.push(Anc::Other);
                }
            }
        } else {
            out.push(Anc::Other);
        }
    }

    fn allowed_in_returns(&self, node: (usize, usize), ancs: &[Anc<'pr>]) -> Result<bool, Crash> {
        if matches!(ancs.first(), Some(Anc::Return)) {
            return Ok(true);
        }
        self.end_of_method_definition(node, ancs)
    }

    fn end_of_method_definition(
        &self,
        node: (usize, usize),
        ancs: &[Anc<'pr>],
    ) -> Result<bool, Crash> {
        let Some(def) = ancs
            .iter()
            .find(|a| matches!(a, Anc::Def(_) | Anc::DefineMethod(_)))
        else {
            return Ok(false);
        };
        let conditional = ancs.iter().find_map(|a| match a {
            Anc::Conditional(l) => Some(*l),
            _ => None,
        });
        let last_child = match def {
            Anc::DefineMethod(send) => self.send_last_child(send),
            Anc::Def(d) => self.def_last_child(d)?,
            _ => None,
        };
        let node_line = self.line(node.0);
        if let Some(cond_last) = conditional {
            let parent = ancs.iter().find(|a| !matches!(a, Anc::Enumerable));
            if let Some(Anc::Begin(l)) = parent {
                return Ok(node_line == *l);
            }
            let lc = last_child.ok_or("last_line")?;
            let (_, e) = lc.child.range.ok_or("last_line")?;
            return Ok(self.line(e) <= cond_last);
        }
        let lc = last_child.ok_or("type?")?;
        if matches!(lc.child.kind, Kind::Pair | Kind::Hash) || lc.parent_array {
            return Ok(false);
        }
        let (s, _) = lc.child.range.ok_or("line")?;
        Ok(self.line(s) <= node_line)
    }

    /// `find_last_child` of a `define_method` send: its last Parser child.
    fn send_last_child(&self, send: &CallNode<'pr>) -> Option<LastChild> {
        call_last(send).map(|child| LastChild {
            child,
            parent_array: false,
        })
    }

    /// `find_last_child(def_node.body)`.
    fn def_last_child(&self, d: &DefNode<'pr>) -> Result<Option<LastChild>, Crash> {
        let Some(body) = d.body() else {
            return Err("type");
        };
        if let Some(s) = body.as_statements_node() {
            return compound_flc(Some(s));
        }
        if let Some(b) = body.as_begin_node()
            && b.begin_keyword_loc().is_none()
        {
            return implicit_begin_flc(&b);
        }
        flc_node(&body)
    }
}

fn is_elsif(n: &IfNode<'_>) -> bool {
    n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif")
}

/// `find_last_child` of a Parser compound body (a `begin` when it has two
/// or more statements, else the statement itself).
fn compound_flc<'pr>(s: Option<StatementsNode<'pr>>) -> Result<Option<LastChild>, Crash> {
    let Some(s) = s else {
        return Err("type");
    };
    let body = s.body();
    match body.len() {
        0 => Err("type"),
        1 => flc_node(&body.iter().next().unwrap()),
        _ => Ok(Some(LastChild {
            child: pchild(&body.iter().last().unwrap()),
            parent_array: false,
        })),
    }
}

/// `find_last_child` of a def body that Prism wraps in an implicit
/// `BeginNode` (Parser `rescue` and/or `ensure`).
fn implicit_begin_flc<'pr>(b: &BeginNode<'pr>) -> Result<Option<LastChild>, Crash> {
    let main = b.statements().filter(|s| !s.body().is_empty());
    if let Some(e) = b.ensure_clause() {
        if b.rescue_clause().is_some() {
            // ensure.child_nodes.first is the rescue: its body.
            return compound_flc(main);
        }
        if main.is_some() {
            return compound_flc(main);
        }
        return compound_flc(e.statements().filter(|s| !s.body().is_empty()));
    }
    compound_flc(main)
}

/// `find_last_child` of one Parser node.
fn flc_node<'pr>(n: &Node<'pr>) -> Result<Option<LastChild>, Crash> {
    if let Some(r) = n.as_rescue_modifier_node() {
        return flc_node(&r.expression());
    }
    Ok(node_last(n).map(|child| LastChild {
        child,
        parent_array: n.as_array_node().is_some(),
    }))
}

/// The Parser node a Prism node in a child position stands for.
fn pchild(n: &Node<'_>) -> PChild {
    let (s, e) = loc_range(n);
    if let Some(st) = n.as_statements_node() {
        return body_child(Some(st)).unwrap_or(PChild::other(s, e));
    }
    if let Some(a) = n.as_arguments_node() {
        return a
            .arguments()
            .iter()
            .last()
            .map(|x| pchild(&x))
            .unwrap_or(PChild::other(s, e));
    }
    if let Some(el) = n.as_else_node() {
        return body_child(el.statements()).unwrap_or(PChild::other(s, e));
    }
    if n.as_hash_node().is_some() || n.as_keyword_hash_node().is_some() {
        return PChild {
            kind: Kind::Hash,
            range: Some((s, e)),
        };
    }
    if n.as_assoc_node().is_some() {
        return PChild {
            kind: Kind::Pair,
            range: Some((s, e)),
        };
    }
    if let Some(b) = n.as_begin_node()
        && b.begin_keyword_loc().is_none()
    {
        return implicit_begin_range(&b).unwrap_or(PChild::other(s, e));
    }
    if let Some(i) = n.as_if_node()
        && is_elsif(&i)
    {
        return PChild::other(s, elsif_end(&i));
    }
    PChild::other(s, e)
}

/// The end of Parser's `elsif` `if` expression (`condition_map` without
/// an `end` token): its last branch, else `else`, `then` or the condition.
fn elsif_end(n: &IfNode<'_>) -> usize {
    match n.subsequent() {
        Some(s) => {
            if let Some(e) = s.as_if_node() {
                return elsif_end(&e);
            }
            if let Some(e) = s.as_else_node() {
                if let Some(st) = e.statements().filter(|st| !st.body().is_empty()) {
                    return st.location().end() as usize;
                }
                return e.else_keyword_loc().end() as usize;
            }
            s.location().end() as usize
        }
        None => {
            if let Some(st) = n.statements().filter(|st| !st.body().is_empty()) {
                return st.location().end() as usize;
            }
            if let Some(t) = n.then_keyword_loc() {
                return t.end() as usize;
            }
            n.predicate().location().end() as usize
        }
    }
}

/// A Parser compound body in a child position: `begin` for two or more
/// statements, the statement for one, nothing for none.
fn body_child(s: Option<StatementsNode<'_>>) -> Option<PChild> {
    let s = s?;
    let body = s.body();
    match body.len() {
        0 => None,
        1 => Some(pchild(&body.iter().next().unwrap())),
        _ => {
            let l = s.location();
            Some(PChild::other(l.start() as usize, l.end() as usize))
        }
    }
}

/// A body (`StatementsNode`, or an implicit `BeginNode`) in a child
/// position.
fn any_body_child(b: Option<Node<'_>>) -> Option<PChild> {
    let b = b?;
    if let Some(s) = b.as_statements_node() {
        return body_child(Some(s));
    }
    Some(pchild(&b))
}

/// The (approximate) range of the Parser `rescue`/`ensure` an implicit
/// `BeginNode` stands for: from its first statement (or first clause) to
/// the end of its last clause's content.
fn implicit_begin_range(b: &BeginNode<'_>) -> Option<PChild> {
    let start = b
        .statements()
        .filter(|s| !s.body().is_empty())
        .map(|s| s.location().start() as usize)
        .or_else(|| b.rescue_clause().map(|r| r.keyword_loc().start() as usize))
        .or_else(|| {
            b.ensure_clause()
                .map(|e| e.ensure_keyword_loc().start() as usize)
        })?;
    let end = if let Some(e) = b.ensure_clause() {
        e.statements()
            .filter(|s| !s.body().is_empty())
            .map(|s| s.location().end() as usize)
            .unwrap_or(e.ensure_keyword_loc().end() as usize)
    } else if let Some(e) = b.else_clause() {
        e.statements()
            .filter(|s| !s.body().is_empty())
            .map(|s| s.location().end() as usize)
            .unwrap_or(e.else_keyword_loc().end() as usize)
    } else if let Some(mut r) = b.rescue_clause() {
        while let Some(n) = r.subsequent() {
            r = n;
        }
        if let Some(s) = r.statements().filter(|s| !s.body().is_empty()) {
            s.location().end() as usize
        } else if let Some(x) = r.reference() {
            x.location().end() as usize
        } else if let Some(x) = r.exceptions().iter().last() {
            x.location().end() as usize
        } else {
            r.keyword_loc().end() as usize
        }
    } else {
        b.location().end() as usize
    };
    Some(PChild::other(start, end.max(start)))
}

/// A Parser `args` node for block/lambda parameters (`None`: no
/// parameters, an `args` without location).
fn block_args(params: Option<Node<'_>>) -> PChild {
    match params {
        Some(p) if p.as_block_parameters_node().is_some() => {
            let (s, e) = loc_range(&p);
            PChild::other(s, e)
        }
        _ => PChild {
            kind: Kind::Other,
            range: None,
        },
    }
}

/// The last Parser child of a call's `send` (no literal block): its `&blk`,
/// last argument or receiver.
fn call_last(c: &CallNode<'_>) -> Option<PChild> {
    if let Some(b) = c.block()
        && b.as_block_argument_node().is_some()
    {
        return Some(pchild(&b));
    }
    if let Some(a) = c.arguments().and_then(|a| a.arguments().iter().last()) {
        return Some(pchild(&a));
    }
    c.receiver().map(|r| pchild(&r))
}

/// `child_nodes.last` of a Parser node, from its Prism node.
fn node_last(n: &Node<'_>) -> Option<PChild> {
    if let Some(c) = n.as_call_node() {
        if let Some(b) = c.block().and_then(|b| b.as_block_node()) {
            return block_last(b.parameters(), b.body(), || {
                let (s, e) = loc_range(&c.as_node());
                PChild::other(s, e)
            });
        }
        return call_last(&c);
    }
    if let Some(c) = n.as_super_node() {
        if let Some(b) = c.block().and_then(|b| b.as_block_node()) {
            let (s, e) = loc_range(n);
            return block_last(b.parameters(), b.body(), || PChild::other(s, e));
        }
        if let Some(b) = c.block() {
            return Some(pchild(&b));
        }
        return c
            .arguments()
            .and_then(|a| a.arguments().iter().last())
            .map(|a| pchild(&a));
    }
    if let Some(c) = n.as_forwarding_super_node() {
        let b = c.block()?;
        let (s, e) = loc_range(n);
        return block_last(b.parameters(), b.body(), || PChild::other(s, e));
    }
    if let Some(l) = n.as_lambda_node() {
        let (s, e) = loc_range(n);
        return block_last(l.parameters(), l.body(), || PChild::other(s, e));
    }
    if let Some(i) = n.as_if_node() {
        if let Some(s) = i.subsequent() {
            if let Some(e) = s.as_else_node() {
                if let Some(c) = body_child(e.statements()) {
                    return Some(c);
                }
            } else {
                return Some(pchild(&s));
            }
        }
        if let Some(c) = body_child(i.statements()) {
            return Some(c);
        }
        return Some(pchild(&i.predicate()));
    }
    if let Some(u) = n.as_unless_node() {
        if let Some(c) = body_child(u.statements()) {
            return Some(c);
        }
        if let Some(c) = u.else_clause().and_then(|e| body_child(e.statements())) {
            return Some(c);
        }
        return Some(pchild(&u.predicate()));
    }
    if let Some(c) = n.as_case_node() {
        if let Some(e) = c.else_clause().and_then(|e| body_child(e.statements())) {
            return Some(e);
        }
        if let Some(w) = c.conditions().iter().last() {
            return Some(when_range(&w));
        }
        return c.predicate().map(|p| pchild(&p));
    }
    if let Some(c) = n.as_case_match_node() {
        if let Some(e) = c.else_clause().and_then(|e| body_child(e.statements())) {
            return Some(e);
        }
        if let Some(w) = c.conditions().iter().last() {
            return Some(when_range(&w));
        }
        return c.predicate().map(|p| pchild(&p));
    }
    if let Some(p) = n.as_parentheses_node() {
        let b = p.body()?;
        if let Some(s) = b.as_statements_node() {
            return s.body().iter().last().map(|x| pchild(&x));
        }
        return Some(pchild(&b));
    }
    if let Some(b) = n.as_begin_node() {
        if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
            return implicit_begin_range(&b);
        }
        return b
            .statements()
            .and_then(|s| s.body().iter().last())
            .map(|x| pchild(&x));
    }
    if let Some(d) = n.as_def_node() {
        if let Some(c) = any_body_child(d.body()) {
            return Some(c);
        }
        if let (Some(l), Some(r)) = (d.lparen_loc(), d.rparen_loc()) {
            return Some(PChild::other(l.start() as usize, r.end() as usize));
        }
        if let Some(p) = d.parameters() {
            let (s, e) = loc_range(&p.as_node());
            return Some(PChild::other(s, e));
        }
        return Some(PChild {
            kind: Kind::Other,
            range: None,
        });
    }
    if let Some(r) = n.as_regular_expression_node() {
        let l = r.closing_loc();
        return Some(PChild::other(l.end() as usize, l.end() as usize));
    }
    if let Some(r) = n.as_interpolated_regular_expression_node() {
        let l = r.closing_loc();
        return Some(PChild::other(l.end() as usize, l.end() as usize));
    }
    if let Some(r) = n.as_rescue_modifier_node() {
        let s = r.keyword_loc().start() as usize;
        let e = r.rescue_expression().location().end() as usize;
        return Some(PChild::other(s, e));
    }
    if let Some(m) = n.as_match_write_node() {
        return call_last(&m.call());
    }
    // The remaining types list their Parser children in Prism's order.
    let mut k = Kids {
        depth: 0,
        last: None,
    };
    k.visit(n);
    k.last.map(|x| pchild(&x))
}

/// The last child of a Parser `block`/`numblock`/`itblock`: the body, else
/// the `args` (a numbered or `it` block has no `args` node), else the send.
fn block_last(
    params: Option<Node<'_>>,
    body: Option<Node<'_>>,
    send: impl FnOnce() -> PChild,
) -> Option<PChild> {
    if let Some(b) = any_body_child(body) {
        return Some(b);
    }
    match &params {
        Some(p) if p.as_block_parameters_node().is_none() => Some(send()),
        _ => Some(block_args(params)),
    }
}

/// The range of a Parser `when`/`in_pattern`: from its keyword to the end
/// of its body, else of its last condition.
fn when_range(w: &Node<'_>) -> PChild {
    if let Some(w) = w.as_when_node() {
        let s = w.when_keyword_loc().start() as usize;
        let e = w
            .statements()
            .filter(|st| !st.body().is_empty())
            .map(|st| st.location().end() as usize)
            .or_else(|| {
                w.conditions()
                    .iter()
                    .last()
                    .map(|c| c.location().end() as usize)
            })
            .unwrap_or(w.when_keyword_loc().end() as usize);
        return PChild::other(s, e);
    }
    if let Some(i) = w.as_in_node() {
        let s = i.in_keyword_loc().start() as usize;
        let e = i
            .statements()
            .filter(|st| !st.body().is_empty())
            .map(|st| st.location().end() as usize)
            .unwrap_or(i.pattern().location().end() as usize);
        return PChild::other(s, e);
    }
    let (s, e) = loc_range(w);
    PChild::other(s, e)
}

/// Prism's visitor calls these typed children's `visit_*` directly, without
/// `visit_branch_node_enter`/`leave`; route them through those hooks too.
macro_rules! enter_typed_children {
    ($($f:ident: $t:ident),* $(,)?) => {
        $(
            fn $f(&mut self, node: &ruby_prism::$t<'pr>) {
                self.visit_branch_node_enter(node.as_node());
                ruby_prism::$f(self, node);
                self.visit_branch_node_leave();
            }
        )*
    };
}

/// Collects the last direct child of the visited node.
struct Kids<'pr> {
    depth: usize,
    last: Option<Node<'pr>>,
}

impl<'pr> Visit<'pr> for Kids<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.last = Some(node);
        }
        self.depth += 1;
    }
    fn visit_branch_node_leave(&mut self) {
        self.depth -= 1;
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.last = Some(node);
        }
        self.depth += 1;
    }
    fn visit_leaf_node_leave(&mut self) {
        self.depth -= 1;
    }

    enter_typed_children!(
        visit_arguments_node: ArgumentsNode,
        visit_block_argument_node: BlockArgumentNode,
        visit_block_node: BlockNode,
        visit_else_node: ElseNode,
        visit_ensure_node: EnsureNode,
        visit_parameters_node: ParametersNode,
        visit_rescue_node: RescueNode,
        visit_statements_node: StatementsNode,
    );
}
