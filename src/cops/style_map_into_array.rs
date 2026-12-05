//! `Style/MapIntoArray` (rubocop 1.92.3), native.
//!
//! Upstream matches an `each` block whose body is a lone push onto a local
//! (`(any_block (send !{nil? self} :each) _ (send (lvar _) {:<< :push
//! :append} #suitable_argument_node?))` under a `begin`, `kwbegin` or
//! `block` parent), resolves that local through `VariableForce`, and
//! reports the block when the local is either the lone argument of a
//! `[].tap` block whose body is the `each` block, or was last assigned an
//! empty array (`[]`, `Array[]`, `Array.new`, `Array.new([])`, `Array([])`)
//! by a sibling statement, with no other reference or assignment between
//! that assignment and the end of the block.
//!
//! # Parser shapes over Prism
//!
//! - `block`/`numblock`/`itblock`: a `CallNode` (or `super`) with a
//!   `BlockNode`, or a `LambdaNode`; numbered-parameter blocks are
//!   `numblock`s from Ruby 2.7 and `it` blocks `itblock`s from 3.4 (earlier
//!   they are plain `block`s, as parser_whitequark builds them).
//! - `begin`/`kwbegin`: a `StatementsNode` of two or more statements (in any
//!   body), a `ParenthesesNode` (`(a)` too) or `EmbeddedStatementsNode`, or
//!   the statements of an explicit `BeginNode` without `rescue`/`ensure`.
//!   A body of one statement is that statement, so its Parser parent is the
//!   body's owner (`def`, `block`, `if`, ...). A body with `rescue` is a
//!   `rescue` node whose first child is the statements, wrapped in `ensure`
//!   when there is one.
//! - Push arguments: Prism's `arguments` plus a `&blk` (`block-pass` in
//!   Parser); `*` and `*a` are `SplatNode`s (`forwarded-restarg`/`splat`),
//!   `**` alone is a `KeywordHashNode` holding one value-less
//!   `AssocSplatNode` (`(hash (forwarded-kwrestarg))`), and a braceless
//!   hash (`KeywordHashNode`) is a `hash` without braces, which the
//!   correction wraps in `{ }`.
//!
//! # VariableForce
//!
//! The walk below reproduces what upstream's cop reads from
//! `VariableForce`: scopes (`def`/`defs`/`class`/`sclass`/`module` and
//! blocks, where only blocks see outer variables), declarations (arguments,
//! `lvasgn` when the name is not visible yet, `match_var`, named captures
//! of `/(?<x>..)/ =~ s`, operator assignments), assignments in the order
//! the force records them (an `lvasgn` after its value, `masgn` value
//! before its targets, `for` collection before its variable, post-condition
//! loop bodies before their conditions, `unless` branches in Parser's
//! swapped order, a pattern guard after its pattern, an operator
//! assignment's reference before its value) and references (`lvar`, the
//! whole operator assignment, `zsuper` for method arguments, and argument-
//! less `binding` for every visible variable). Ranges are Parser's: an
//! `lvasgn` inside `masgn`/`for`/`rescue =>` or an operator assignment is
//! just the name; a named-capture assignment is the whole `=~` match.
//!
//! # Upstream quirks reproduced
//!
//! - When the destination is a `[].tap` block argument that is also
//!   reassigned (`[].tap { |d| d = []; src.each { |e| d << e } }`), the
//!   offense comes from the assignment path but the correction still
//!   removes the `tap` wrapper (`remove_tap`), not the assignment.
//! - The offense is reported (uncorrectable) when the block's value is used
//!   (`return_value_used?`); a `begin` that is not last makes it unused even
//!   when the enclosing expression's value is used.
//! - The `[].tap` path does not check that the block argument is otherwise
//!   unused.

use super::util::{is_global_const, send_range};
use crate::config::value::Value;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockNode, CallNode, ForNode, InNode, LambdaNode, MatchWriteNode, Node, StatementsNode,
    UnlessNode, Visit,
};
use std::collections::HashMap;

const COP_NAME: &str = "Style/MapIntoArray";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MapIntoArray),
    notes: "zero diffs (offenses and -a/-A): spec corpus, 5 repos (src + default), PreferredMethods map, Enabled: true, TargetRubyVersion 2.6/3.4, adversarial VariableForce set, ISO-8859-1/Shift_JIS LF/CRLF",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MapIntoArray;

impl super::NativeCop for MapIntoArray {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `config.for_cop('Style/CollectionMethods').dig('PreferredMethods', 'map') || 'map'`
        let collection = config.for_cop_owned("Style/CollectionMethods");
        let method = match collection.get("PreferredMethods") {
            None | Some(Value::Nil) => "map".to_string(),
            Some(h) => match h.as_hash() {
                Some(_) => match h.get("map") {
                    None | Some(Value::Nil) | Some(Value::Bool(false)) => "map".to_string(),
                    Some(Value::Str(s)) => s.clone(),
                    Some(v) => {
                        return Err(format!("unsupported PreferredMethods map {}", v.inspect()));
                    }
                },
                None => return Err("PreferredMethods is not a hash".to_string()),
            },
        };
        let target = config.target_ruby_version();
        Ok(Box::new(Cfg {
            method,
            numblock: target >= 2.7,
            itblock: target >= 3.4,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Cfg {
    /// The replacement for `each` (and the message's method name).
    method: String,
    /// Target Ruby >= 2.7: a numbered-parameter block is a `numblock`.
    numblock: bool,
    /// Target Ruby >= 3.4: an `it` block is an `itblock`.
    itblock: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            anc: Vec::new(),
            next_id: 0,
            scopes: Vec::new(),
            stack: Vec::new(),
            vars: Vec::new(),
            resolved: HashMap::new(),
            cands: Vec::new(),
            in_pattern: false,
            pending_tap: None,
        };
        w.visit(&file.parse.node());
        w.offenses(file)
    }
}

/// A `[].tap { |dest| ... }` block, for a variable declared as its argument.
#[derive(Clone, Copy)]
struct Tap {
    /// Start of the Parser `block` (the `[]`).
    begin: usize,
    /// The block's closing `end`/`}`.
    close: (usize, usize),
    /// The body when it is a single statement.
    body: Option<(usize, usize)>,
}

struct Asgn {
    begin: usize,
    end: usize,
    /// `empty_array_asgn?`.
    empty_array: bool,
    /// The `StatementsNode` holding it as a direct child.
    stmts: Option<u32>,
}

struct Var {
    name: Vec<u8>,
    scope: usize,
    argument: bool,
    tap: Option<Tap>,
    assignments: Vec<Asgn>,
    references: Vec<(usize, usize)>,
}

struct Scope {
    /// A block scope (sees outer variables).
    block: bool,
    /// A `def`/`defs` scope.
    def: bool,
    vars: HashMap<Vec<u8>, usize>,
}

/// An `each` block matching `each_block_with_push?`.
struct Cand {
    begin: usize,
    end: usize,
    selector: (usize, usize),
    /// The push receiver (`lvar`).
    recv: usize,
    recv_end: usize,
    stmts: u32,
    push: (usize, usize),
    arg: (usize, usize),
    /// The argument is a hash without braces.
    arg_kwhash: bool,
    /// The right sibling when it is an `lvar`: its range and name.
    next_lvar: Option<(usize, usize, Vec<u8>)>,
    /// `return_value_used?`.
    used: bool,
}

struct Walker<'pr, 'a> {
    cfg: &'a Cfg,
    /// Prism ancestors of the node being visited (itself included when it
    /// is a branch node), each with a unique id.
    anc: Vec<(Node<'pr>, u32)>,
    next_id: u32,
    scopes: Vec<Scope>,
    stack: Vec<usize>,
    vars: Vec<Var>,
    /// `lvar` start -> the variable it references.
    resolved: HashMap<usize, usize>,
    cands: Vec<Cand>,
    in_pattern: bool,
    /// The argument of the `[].tap` block being entered, by start offset.
    pending_tap: Option<(usize, Tap)>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b) && range(a) == range(b)
}

/// `(array)`: an empty array literal (`[]`, `%w[]`, ...).
fn empty_array_literal(n: &Node<'_>) -> bool {
    n.as_array_node().is_some_and(|a| a.elements().is_empty())
}

fn call_args<'pr>(c: &CallNode<'pr>) -> Vec<Node<'pr>> {
    c.arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default()
}

/// `empty_array_asgn?`'s value.
fn empty_array_value(v: &Node<'_>) -> bool {
    if empty_array_literal(v) {
        return true;
    }
    let Some(c) = v.as_call_node() else {
        return false;
    };
    if c.is_safe_navigation() || c.block().is_some() {
        return false;
    }
    let args = call_args(&c);
    match (c.name().as_slice(), c.receiver()) {
        (b"[]", Some(r)) => is_global_const(&r, &[b"Array"]) && args.is_empty(),
        (b"new", Some(r)) => {
            is_global_const(&r, &[b"Array"])
                && (args.is_empty() || (args.len() == 1 && empty_array_literal(&args[0])))
        }
        (b"Array", None) => args.len() == 1 && empty_array_literal(&args[0]),
        _ => false,
    }
}

/// `suitable_argument_node?`.
fn suitable_argument(n: &Node<'_>) -> bool {
    if n.as_splat_node().is_some()
        || n.as_forwarding_arguments_node().is_some()
        || n.as_block_argument_node().is_some()
    {
        return false;
    }
    if let Some(h) = n.as_keyword_hash_node() {
        let els: Vec<Node<'_>> = h.elements().iter().collect();
        if els.len() == 1
            && els[0]
                .as_assoc_splat_node()
                .is_some_and(|s| s.value().is_none())
        {
            return false;
        }
    }
    true
}

/// A Parser node whose `children` are empty (`process_send`'s check on
/// `binding`'s first argument).
fn childless(n: &Node<'_>) -> bool {
    n.as_nil_node().is_some()
        || n.as_true_node().is_some()
        || n.as_false_node().is_some()
        || n.as_self_node().is_some()
        || n.as_array_node().is_some_and(|a| a.elements().is_empty())
        || n.as_hash_node().is_some_and(|h| h.elements().is_empty())
        || n.as_parentheses_node().is_some_and(|p| p.body().is_none())
        || n.as_forwarding_arguments_node().is_some()
        || n.as_splat_node().is_some_and(|s| s.expression().is_none())
        || n.as_forwarding_super_node()
            .is_some_and(|s| s.block().is_none())
        || n.as_redo_node().is_some()
        || n.as_retry_node().is_some()
}

/// `DefNode#void_context?`.
fn def_void(d: &ruby_prism::DefNode<'_>) -> bool {
    let name = d.name();
    let name = name.as_slice();
    (d.receiver().is_none() && name == b"initialize")
        || (name.ends_with(b"=") && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">="))
}

impl<'pr> Walker<'pr, '_> {
    // ---- VariableTable ----

    fn find_variable(&self, name: &[u8]) -> Option<usize> {
        for &s in self.stack.iter().rev() {
            if let Some(&v) = self.scopes[s].vars.get(name) {
                return Some(v);
            }
            if !self.scopes[s].block {
                return None;
            }
        }
        None
    }

    fn accessible_variables(&self) -> Vec<usize> {
        let mut out = vec![];
        for &s in self.stack.iter().rev() {
            out.extend(self.scopes[s].vars.values().copied());
            if !self.scopes[s].block {
                break;
            }
        }
        out
    }

    fn push_scope(&mut self, block: bool, def: bool) {
        self.scopes.push(Scope {
            block,
            def,
            vars: HashMap::new(),
        });
        self.stack.push(self.scopes.len() - 1);
    }

    fn pop_scope(&mut self) {
        self.stack.pop();
    }

    fn declare(&mut self, name: &[u8], argument: bool, tap: Option<Tap>) {
        let Some(&scope) = self.stack.last() else {
            return;
        };
        self.vars.push(Var {
            name: name.to_vec(),
            scope,
            argument,
            tap,
            assignments: vec![],
            references: vec![],
        });
        let id = self.vars.len() - 1;
        self.scopes[scope].vars.insert(name.to_vec(), id);
    }

    fn declare_unless_exists(&mut self, name: &[u8]) {
        if self.find_variable(name).is_none() {
            self.declare(name, false, None);
        }
    }

    fn assign(&mut self, name: &[u8], asgn: Asgn) {
        if let Some(v) = self.find_variable(name) {
            self.vars[v].assignments.push(asgn);
        }
    }

    fn reference(&mut self, name: &[u8], r: (usize, usize)) -> Option<usize> {
        let v = self.find_variable(name)?;
        self.vars[v].references.push(r);
        Some(v)
    }

    // ---- Ancestors ----

    fn push_anc(&mut self, node: Node<'pr>) {
        self.anc.push((node, self.next_id));
        self.next_id += 1;
    }

    /// Runs `f` with `node` on the ancestor stack (typed visits skip the
    /// branch-enter hook).
    fn with_anc(&mut self, node: Node<'pr>, f: impl FnOnce(&mut Self)) {
        let pushed = !self.anc.last().is_some_and(|(t, _)| same(t, &node));
        if pushed {
            self.push_anc(node);
        }
        f(self);
        if pushed {
            self.anc.pop();
        }
    }

    /// Parser block kind is plain `block` (not `numblock`/`itblock`).
    fn plain_block(&self, params: Option<Node<'_>>) -> bool {
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() => !self.cfg.numblock,
            Some(p) if p.as_it_parameters_node().is_some() => !self.cfg.itblock,
            _ => true,
        }
    }

    /// `return_value_used?` for the Parser node `anc[i]`.
    fn used(&self, i: usize) -> bool {
        if i == 0 {
            return false;
        }
        let p = &self.anc[i - 1].0;
        if let Some(s) = p.as_statements_node() {
            let last = s.body().iter().last();
            if !last.is_some_and(|l| same(&l, &self.anc[i].0)) {
                return false;
            }
            return i >= 2 && self.container_used(i - 2);
        }
        if p.as_parentheses_node().is_some() {
            return self.used(i - 1);
        }
        if p.as_for_node().is_some() {
            return false;
        }
        if let Some(d) = p.as_def_node() {
            return !def_void(&d);
        }
        true
    }

    /// `return_value_used?` for the last node of a body owned by `anc[g]`.
    fn container_used(&self, g: usize) -> bool {
        let n = &self.anc[g].0;
        if n.as_parentheses_node().is_some() {
            return self.used(g);
        }
        if let Some(b) = n.as_begin_node() {
            if b.rescue_clause().is_some() {
                return true;
            }
            if b.ensure_clause().is_some() {
                return false;
            }
            return self.used(g);
        }
        if n.as_program_node().is_some()
            || n.as_for_node().is_some()
            || n.as_ensure_node().is_some()
        {
            return false;
        }
        if n.as_block_node().is_some() {
            let void = g >= 1
                && self.anc[g - 1]
                    .0
                    .as_call_node()
                    .is_some_and(|c| matches!(c.name().as_slice(), b"each" | b"tap"));
            return !void;
        }
        if let Some(d) = n.as_def_node() {
            return !def_void(&d);
        }
        true
    }

    // ---- The cop ----

    /// `each_block_with_push?` on a call with a literal block (`anc` top is
    /// the call).
    fn candidate(&mut self, call: &CallNode<'pr>, block: &BlockNode<'pr>) {
        if call.name().as_slice() != b"each"
            || call.is_safe_navigation()
            || call.arguments().is_some()
        {
            return;
        }
        match call.receiver() {
            Some(r) if r.as_self_node().is_none() => {}
            _ => return,
        }
        let Some(body) = block.body().and_then(|b| b.as_statements_node()) else {
            return;
        };
        let stmts: Vec<Node<'pr>> = body.body().iter().collect();
        if stmts.len() != 1 {
            return;
        }
        let Some(push) = stmts[0].as_call_node() else {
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
        let args = call_args(&push);
        if args.len() != 1 || !suitable_argument(&args[0]) {
            return;
        }
        // The Parser parent: `begin`, `kwbegin` or `block`.
        let t = self.anc.len() - 1;
        if t < 2 {
            return;
        }
        let Some(s) = self.anc[t - 1].0.as_statements_node() else {
            return;
        };
        let siblings: Vec<Node<'pr>> = s.body().iter().collect();
        let g = &self.anc[t - 2].0;
        let parent_ok = siblings.len() >= 2
            || g.as_parentheses_node().is_some()
            || g.as_embedded_statements_node().is_some()
            || g.as_begin_node()
                .is_some_and(|b| b.rescue_clause().is_none() && b.ensure_clause().is_none())
            || g.as_block_node()
                .is_some_and(|b| self.plain_block(b.parameters()))
            || g.as_lambda_node()
                .is_some_and(|l| self.plain_block(l.parameters()));
        if !parent_ok {
            return;
        }
        let me = call.as_node();
        let idx = siblings.iter().position(|n| same(n, &me));
        let next_lvar = idx
            .and_then(|i| siblings.get(i + 1))
            .and_then(|n| n.as_local_variable_read_node())
            .map(|l| {
                let (b, e) = range(&l.as_node());
                (b, e, l.name().as_slice().to_vec())
            });
        let (begin, end) = range(&me);
        let Some(sel) = call.message_loc() else {
            return;
        };
        let (rb, re) = range(&recv.as_node());
        self.cands.push(Cand {
            begin,
            end,
            selector: (sel.start() as usize, sel.end() as usize),
            recv: rb,
            recv_end: re,
            stmts: self.anc[t - 1].1,
            push: range(&push.as_node()),
            arg: range(&args[0]),
            arg_kwhash: args[0].as_keyword_hash_node().is_some(),
            next_lvar,
            used: self.used(t),
        });
    }

    /// A `[].tap` block with a lone `arg`: remembers it for the argument's
    /// declaration.
    fn tap_block(&mut self, call: &CallNode<'pr>, block: &BlockNode<'pr>) {
        if call.name().as_slice() != b"tap"
            || call.is_safe_navigation()
            || call.arguments().is_some()
            || !call.receiver().is_some_and(|r| empty_array_literal(&r))
        {
            return;
        }
        let Some(bp) = block
            .parameters()
            .and_then(|p| p.as_block_parameters_node())
        else {
            return;
        };
        if !bp.locals().is_empty() {
            return;
        }
        let Some(p) = bp.parameters() else {
            return;
        };
        let reqs: Vec<Node<'pr>> = p.requireds().iter().collect();
        if reqs.len() != 1
            || reqs[0].as_required_parameter_node().is_none()
            || !p.optionals().is_empty()
            || p.rest()
                .is_some_and(|r| r.as_implicit_rest_node().is_none())
            || !p.posts().is_empty()
            || !p.keywords().is_empty()
            || p.keyword_rest().is_some()
            || p.block().is_some()
        {
            return;
        }
        let close = block.closing_loc();
        let body = block
            .body()
            .and_then(|b| b.as_statements_node())
            .filter(|s| s.body().len() == 1)
            .and_then(|s| s.body().iter().next())
            .map(|n| range(&n));
        self.pending_tap = Some((
            range(&reqs[0]).0,
            Tap {
                begin: call.location().start() as usize,
                close: (close.start() as usize, close.end() as usize),
                body,
            },
        ));
    }

    fn offenses(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut out = vec![];
        for c in &self.cands {
            // `find_dest_var`
            let Some(&v) = self.resolved.get(&c.recv) else {
                continue;
            };
            let var = &self.vars[v];
            if self.scopes[var.scope].vars.get(&var.name) != Some(&v) {
                continue;
            }
            let tap_path = var.tap.is_some_and(|t| t.body == Some((c.begin, c.end)));
            let mut asgn_range = None;
            if !tap_path {
                let Some(a) = var.assignments.iter().rev().find(|a| a.end < c.begin) else {
                    continue;
                };
                if !a.empty_array || a.stmts != Some(c.stmts) {
                    continue;
                }
                let (rb, re) = (a.begin.min(c.begin), a.end.max(c.end));
                let inside = |b: usize, e: usize| b >= rb && e <= re;
                if var.references.iter().filter(|r| inside(r.0, r.1)).count() != 1
                    || var
                        .assignments
                        .iter()
                        .filter(|x| inside(x.begin, x.end))
                        .count()
                        != 1
                {
                    continue;
                }
                asgn_range = Some((a.begin, a.end));
            }
            let message = format!(
                "Use `{}` instead of `each` to map elements into an array.",
                self.cfg.method
            );
            let corrector = if c.used {
                None
            } else {
                self.correction(file, c, var, asgn_range).ok()
            };
            out.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message,
                begin: c.begin,
                end: c.end,
                correctable: corrector.is_some(),
                corrector,
                ..Default::default()
            });
        }
        out
    }

    fn correction(
        &self,
        file: &super::FileContext<'_>,
        c: &Cand,
        var: &Var,
        asgn: Option<(usize, usize)>,
    ) -> Result<Corrector, crate::corrector::CorrectorError> {
        let src = &file.source.raw;
        let mut k = Corrector::new(src.len());
        k.replace(c.selector.0, c.selector.1, self.cfg.method.as_bytes())?;
        if let Some(t) = var.tap {
            // `remove_tap`
            k.remove(t.begin, c.begin)?;
            k.remove(left_space_newlines(src, t.close.0), t.close.1)?;
        } else if let Some((b, e)) = asgn {
            // `remove_assignment`
            let e = right_spaces(src, right_space_newlines(src, e));
            k.remove(b, e)?;
        }
        // `correct_push_node`
        if c.arg_kwhash {
            k.wrap(c.arg.0, c.arg.1, "{ ", " }")?;
        }
        k.remove(c.push.0, c.arg.0)?;
        k.remove(c.arg.1, c.push.1)?;
        // `correct_return_value_handling`
        if let Some((b, e, name)) = &c.next_lvar
            && *name == var.name
        {
            k.remove(left_space_newlines(src, *b), *e)?;
        }
        let mut text = vec![];
        file.source.buffer_bytes(c.recv, c.recv_end, &mut text);
        text.extend_from_slice(b" = ");
        k.insert_before(c.begin, c.end, text)?;
        Ok(k)
    }
}

/// `range_with_surrounding_space(side: :left)` from `pos`: back over
/// `[ \t]*`, then over newlines (a CRLF is one buffer newline).
fn left_space_newlines(src: &[u8], pos: usize) -> usize {
    let mut p = pos;
    while p > 0 && matches!(src[p - 1], b' ' | b'\t') {
        p -= 1;
    }
    while p > 0 && src[p - 1] == b'\n' {
        p -= 1;
        if p > 0 && src[p - 1] == b'\r' {
            p -= 1;
        }
    }
    p
}

/// `range_with_surrounding_space(side: :right)` from `pos`.
fn right_space_newlines(src: &[u8], pos: usize) -> usize {
    let mut p = right_spaces(src, pos);
    loop {
        if p < src.len() && src[p] == b'\n' {
            p += 1;
        } else if p + 1 < src.len() && src[p] == b'\r' && src[p + 1] == b'\n' {
            p += 2;
        } else {
            break;
        }
    }
    p
}

/// `range_with_surrounding_space(side: :right, newlines: false)` from `pos`.
fn right_spaces(src: &[u8], pos: usize) -> usize {
    let mut p = pos;
    while p < src.len() && matches!(src[p], b' ' | b'\t') {
        p += 1;
    }
    p
}

impl<'pr> Visit<'pr> for Walker<'pr, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.push_anc(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.anc.pop();
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        self.with_anc(node.as_node(), |w| {
            ruby_prism::visit_statements_node(w, node)
        });
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        self.with_anc(node.as_node(), |w| ruby_prism::visit_else_node(w, node));
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        self.with_anc(node.as_node(), |w| ruby_prism::visit_ensure_node(w, node));
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        self.with_anc(node.as_node(), |w| ruby_prism::visit_rescue_node(w, node));
    }

    fn visit_program_node(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        self.push_scope(false, false);
        ruby_prism::visit_program_node(self, node);
        self.pop_scope();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.candidate(node, &b);
            self.tap_block(node, &b);
        }
        // `process_send`: an argument-less `binding` references every
        // visible variable.
        if node.name().as_slice() == b"binding" && !node.is_safe_navigation() {
            let first = call_args(node).into_iter().next().or_else(|| {
                node.block()
                    .filter(|b| b.as_block_argument_node().is_some())
            });
            if first.is_none_or(|f| childless(&f)) {
                let r = send_range(node);
                for v in self.accessible_variables() {
                    self.vars[v].references.push(r);
                }
            }
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        self.with_anc(node.as_node(), |w| {
            w.push_scope(true, false);
            ruby_prism::visit_block_node(w, node);
            w.pop_scope();
            w.pending_tap = None;
        });
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.push_scope(true, false);
        ruby_prism::visit_lambda_node(self, node);
        self.pop_scope();
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        self.push_scope(false, true);
        if let Some(p) = node.parameters() {
            self.visit_parameters_node(&p);
        }
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.pop_scope();
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.visit(&node.constant_path());
        if let Some(s) = node.superclass() {
            self.visit(&s);
        }
        self.push_scope(false, false);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.pop_scope();
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.visit(&node.constant_path());
        self.push_scope(false, false);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.pop_scope();
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.visit(&node.expression());
        self.push_scope(false, false);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.pop_scope();
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        // `process_zero_arity_super`
        let k = node.keyword_loc();
        let r = (k.start() as usize, k.end() as usize);
        for v in self.accessible_variables() {
            if self.vars[v].argument && self.scopes[self.vars[v].scope].def {
                self.vars[v].references.push(r);
            }
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        let r = range(&node.as_node());
        if let Some(v) = self.reference(node.name().as_slice(), r) {
            self.resolved.insert(r.0, v);
        }
    }

    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        let name = node.name();
        let name = name.as_slice();
        self.declare_unless_exists(name);
        self.visit(&node.value());
        let (begin, end) = range(&node.as_node());
        let n = self.anc.len();
        let stmts =
            (n >= 2 && self.anc[n - 2].0.as_statements_node().is_some()).then(|| self.anc[n - 2].1);
        self.assign(
            name,
            Asgn {
                begin,
                end,
                empty_array: empty_array_value(&node.value()),
                stmts,
            },
        );
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        let name = node.name();
        let name = name.as_slice();
        self.declare_unless_exists(name);
        if !self.in_pattern {
            let (begin, end) = range(&node.as_node());
            self.assign(
                name,
                Asgn {
                    begin,
                    end,
                    empty_array: false,
                    stmts: None,
                },
            );
        }
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        let r = range(&node.as_node());
        let nl = node.name_loc();
        self.op_asgn(
            node.name().as_slice(),
            r,
            (nl.start() as usize, nl.end() as usize),
            &node.value(),
        );
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        let r = range(&node.as_node());
        let nl = node.name_loc();
        self.op_asgn(
            node.name().as_slice(),
            r,
            (nl.start() as usize, nl.end() as usize),
            &node.value(),
        );
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        let r = range(&node.as_node());
        let nl = node.name_loc();
        self.op_asgn(
            node.name().as_slice(),
            r,
            (nl.start() as usize, nl.end() as usize),
            &node.value(),
        );
    }

    fn visit_multi_write_node(&mut self, node: &ruby_prism::MultiWriteNode<'pr>) {
        self.visit(&node.value());
        for n in &node.lefts() {
            self.visit(&n);
        }
        if let Some(r) = node.rest() {
            self.visit(&r);
        }
        for n in &node.rights() {
            self.visit(&n);
        }
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        let mut names: Vec<Vec<u8>> = vec![];
        for t in &node.targets() {
            if let Some(t) = t.as_local_variable_target_node() {
                let n = t.name().as_slice().to_vec();
                if !names.contains(&n) {
                    names.push(n);
                }
            }
        }
        for n in &names {
            self.declare_unless_exists(n);
        }
        let call = node.call();
        if let Some(a) = call.arguments() {
            for n in &a.arguments() {
                self.visit(&n);
            }
        }
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        let (begin, end) = range(&node.as_node());
        for n in &names {
            self.assign(
                n,
                Asgn {
                    begin,
                    end,
                    empty_array: false,
                    stmts: None,
                },
            );
        }
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        if node.is_begin_modifier() {
            if let Some(s) = node.statements() {
                self.visit_statements_node(&s);
            }
            self.visit(&node.predicate());
        } else {
            ruby_prism::visit_while_node(self, node);
        }
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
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

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        // Parser: `(if cond else-branch then-branch)`.
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        let pat = node.pattern();
        let saved = self.in_pattern;
        // A guard (`in pat if cond`) comes after its pattern in Parser.
        let guard = if let Some(i) = pat.as_if_node() {
            Some((i.statements(), i.predicate()))
        } else {
            pat.as_unless_node()
                .map(|u| (u.statements(), u.predicate()))
        };
        match guard {
            Some((stmts, cond)) => {
                self.in_pattern = true;
                if let Some(s) = stmts {
                    self.visit_statements_node(&s);
                }
                self.in_pattern = false;
                self.visit(&cond);
            }
            None => {
                self.in_pattern = true;
                self.visit(&pat);
            }
        }
        self.in_pattern = saved;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        let saved = std::mem::replace(&mut self.in_pattern, true);
        self.visit(&node.pattern());
        self.in_pattern = saved;
    }

    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        let saved = std::mem::replace(&mut self.in_pattern, true);
        self.visit(&node.pattern());
        self.in_pattern = saved;
    }

    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, false);
        ruby_prism::visit_pinned_expression_node(self, node);
        self.in_pattern = saved;
    }

    // ---- Argument declarations ----

    fn visit_required_parameter_node(&mut self, node: &ruby_prism::RequiredParameterNode<'pr>) {
        let start = range(&node.as_node()).0;
        let tap = match self.pending_tap {
            Some((p, t)) if p == start => Some(t),
            _ => None,
        };
        self.declare(node.name().as_slice(), true, tap);
    }

    fn visit_optional_parameter_node(&mut self, node: &ruby_prism::OptionalParameterNode<'pr>) {
        self.declare(node.name().as_slice(), true, None);
        self.visit(&node.value());
    }

    fn visit_rest_parameter_node(&mut self, node: &ruby_prism::RestParameterNode<'pr>) {
        if let Some(n) = node.name() {
            self.declare(n.as_slice(), true, None);
        }
    }

    fn visit_required_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::RequiredKeywordParameterNode<'pr>,
    ) {
        self.declare(node.name().as_slice(), true, None);
    }

    fn visit_optional_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.declare(node.name().as_slice(), true, None);
        self.visit(&node.value());
    }

    fn visit_keyword_rest_parameter_node(
        &mut self,
        node: &ruby_prism::KeywordRestParameterNode<'pr>,
    ) {
        if let Some(n) = node.name() {
            self.declare(n.as_slice(), true, None);
        }
    }

    fn visit_block_parameter_node(&mut self, node: &ruby_prism::BlockParameterNode<'pr>) {
        if let Some(n) = node.name() {
            self.declare(n.as_slice(), true, None);
        }
    }

    fn visit_block_local_variable_node(&mut self, node: &ruby_prism::BlockLocalVariableNode<'pr>) {
        self.declare(node.name().as_slice(), true, None);
    }
}

impl<'pr> Walker<'pr, '_> {
    /// `process_variable_operator_assignment` for a local.
    fn op_asgn(
        &mut self,
        name: &[u8],
        whole: (usize, usize),
        lhs: (usize, usize),
        value: &Node<'pr>,
    ) {
        self.declare_unless_exists(name);
        self.reference(name, whole);
        self.visit(value);
        self.assign(
            name,
            Asgn {
                begin: lhs.0,
                end: lhs.1,
                empty_array: false,
                stmts: None,
            },
        );
    }
}
