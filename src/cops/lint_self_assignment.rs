//! `Lint/SelfAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) callbacks and their Prism counterparts:
//!
//! * `on_send`/`on_csend`: a `CallNode` named `[]=` (`handle_key_assignment`)
//!   or another assignment method with one Parser argument
//!   (`handle_attribute_assignment`), plus an `IndexTargetNode` (`a[k], b =`,
//!   a `[]=` send whose last index is the "value"). Parser arguments include
//!   a `&blk` block pass; a call with a literal block is a Parser `block`,
//!   which is neither `call_type?` nor (for the `[]` value) reachable without
//!   upstream raising `NoMethodError` on `BlockNode#receiver`, so neither
//!   matches. The offense is the `send` range, without a literal block.
//! * `on_lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`: `*WriteNode` whose value is the
//!   matching `*ReadNode` of the same name (targets have no rhs).
//! * `on_casgn`: `ConstantWriteNode`/`ConstantPathWriteNode` whose value is a
//!   constant with the same namespace (`nil`, `cbase` or an equal node) and
//!   name.
//! * `on_masgn`: `MultiWriteNode` whose value is an `ArrayNode` as long as the
//!   Parser `mlhs` (an implicit rest `a, =` is not a Parser child), pairing
//!   variable targets with reads of the same name.
//! * `on_or_asgn`/`on_and_asgn`: the `*OrWriteNode`/`*AndWriteNode` family;
//!   the Parser lhs of `CallOrWriteNode`/`IndexOrWriteNode` is a reader send
//!   (`a.b`, `a[k]`).
//!
//! Parser node equality (`==`: type and children, not locations) is
//! reproduced by serializing both sides to a Parser-shaped s-expression
//! (`sx`); node kinds without a dedicated case fall back to their source text.
//!
//! `AllowRBSInlineAnnotation` asks whether a `#:` comment is associated with a
//! node in `ast_with_comments` (Parser's `Comment::Associator`). That walk is
//! replayed over Prism (`Assoc`): every comment goes to the first node, in
//! Parser's pre-order with children in source order, that it precedes
//! (leading, `begin` nodes excepted) or that it ends inside or decorates
//! (trailing, after the node's children). Parser nodes Prism lacks are added
//! (the `send` of a `block`, `lambda`'s `->`, `cbase`, `mlhs`, an
//! `or_asgn`/`op_asgn` lhs, `def` args with their parentheses, `resbody`), and
//! Prism wrappers Parser lacks are skipped. Not reproduced: heredoc bodies
//! (Parser visits them regardless of the comment's line), Parser's split of
//! multi-line strings into `dstr` parts and the `array` around `rescue`
//! exception lists in the association walk.

use super::util::{literal_block, offense, send_range};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    ArgumentsNode, BeginNode, BlockArgumentNode, CallNode, CallOrWriteNode, ConstantPathNode,
    ConstantPathTargetNode, DefNode, EmbeddedStatementsNode, ForwardingSuperNode, IfNode,
    IndexOrWriteNode, LambdaNode, Location, MatchWriteNode, MultiWriteNode, Node, ParenthesesNode,
    RescueNode, StatementsNode, SuperNode, UnlessNode, UntilNode, Visit, WhileNode,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/SelfAssignment";
const MSG: &str = "Self-assignment detected.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&SelfAssignment),
    notes: "0 diffs: spec corpus, corpus (own/default config); RBS comment association replayed over Prism",
};

pub struct SelfAssignment;

pub struct Cfg {
    allow_rbs: bool,
}

impl super::NativeCop for SelfAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            allow_rbs: cop_config
                .get("AllowRBSInlineAnnotation")
                .is_some_and(Value::truthy),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src: &[u8] = &file.source.raw;
        let root = file.parse.node();
        let annotated = if self.allow_rbs {
            Some(rbs_annotated(src, file.parse, &root))
        } else {
            None
        };
        let mut c = Checker {
            src,
            annotated,
            offenses: vec![],
            seen: HashSet::new(),
        };
        c.visit(&root);
        c.offenses
    }
}

// ---------------------------------------------------------------------------
// Parser node identity for the comment association.

/// A Parser node: its expression range and what it is (`REAL` for a node
/// that is a Prism node with the same range, else a virtual node's kind).
type Key = (usize, usize, u8);
const REAL: u8 = 0;
const SEND: u8 = 1;
const LHS: u8 = 2;
const MLHS: u8 = 3;
const ARGS: u8 = 4;
const CBASE: u8 = 5;
const LAMBDA: u8 = 6;
const RESBODY: u8 = 7;
const BEGIN: u8 = 8;

fn real_key(node: &Node<'_>) -> Key {
    let l = node.location();
    (l.start() as usize, l.end() as usize, REAL)
}

fn loc_key(l: &Location<'_>, kind: u8) -> Key {
    (l.start() as usize, l.end() as usize, kind)
}

/// The Parser lhs of an `*OrWriteNode`/`*AndWriteNode`, if `node` is one.
fn or_asgn_lhs_key(node: &Node<'_>) -> Option<Key> {
    let name = |l: Location<'_>| Some(loc_key(&l, LHS));
    if let Some(n) = node.as_local_variable_or_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_local_variable_and_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_instance_variable_or_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_instance_variable_and_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_class_variable_or_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_class_variable_and_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_global_variable_or_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_global_variable_and_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_constant_or_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_constant_and_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_constant_path_or_write_node() {
        return name(n.target().location());
    }
    if let Some(n) = node.as_constant_path_and_write_node() {
        return name(n.target().location());
    }
    if let Some(n) = node.as_call_or_write_node() {
        return Some(call_lhs_key(
            n.receiver(),
            n.message_loc(),
            n.call_operator_loc(),
        ));
    }
    if let Some(n) = node.as_call_and_write_node() {
        return Some(call_lhs_key(
            n.receiver(),
            n.message_loc(),
            n.call_operator_loc(),
        ));
    }
    if let Some(n) = node.as_index_or_write_node() {
        return Some(index_lhs_key(
            n.receiver(),
            n.opening_loc(),
            n.closing_loc(),
        ));
    }
    if let Some(n) = node.as_index_and_write_node() {
        return Some(index_lhs_key(
            n.receiver(),
            n.opening_loc(),
            n.closing_loc(),
        ));
    }
    None
}

fn call_lhs_key(
    recv: Option<Node<'_>>,
    msg: Option<Location<'_>>,
    op: Option<Location<'_>>,
) -> Key {
    let end = msg.as_ref().or(op.as_ref()).map_or(0, |l| l.end() as usize);
    let start = recv
        .map(|r| r.location().start() as usize)
        .or(msg.as_ref().map(|l| l.start() as usize))
        .unwrap_or(end);
    (start, end, LHS)
}

fn index_lhs_key(recv: Option<Node<'_>>, open: Location<'_>, close: Location<'_>) -> Key {
    let start = recv.map_or(open.start() as usize, |r| r.location().start() as usize);
    (start, close.end() as usize, LHS)
}

/// The Parser lhs of an `*OperatorWriteNode` (`op_asgn`), if `node` is one.
fn op_asgn_lhs_key(node: &Node<'_>) -> Option<Key> {
    let name = |l: Location<'_>| Some(loc_key(&l, LHS));
    if let Some(n) = node.as_local_variable_operator_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_instance_variable_operator_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_class_variable_operator_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_global_variable_operator_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_constant_operator_write_node() {
        return name(n.name_loc());
    }
    if let Some(n) = node.as_constant_path_operator_write_node() {
        return name(n.target().location());
    }
    if let Some(n) = node.as_call_operator_write_node() {
        return Some(call_lhs_key(
            n.receiver(),
            n.message_loc(),
            n.call_operator_loc(),
        ));
    }
    if let Some(n) = node.as_index_operator_write_node() {
        return Some(index_lhs_key(
            n.receiver(),
            n.opening_loc(),
            n.closing_loc(),
        ));
    }
    None
}

// ---------------------------------------------------------------------------
// `processed_source.ast_with_comments`, restricted to `#:` comments.

/// The Parser nodes a `#:` comment is associated with.
fn rbs_annotated(src: &[u8], parse: &ruby_prism::ParseResult<'_>, root: &Node<'_>) -> HashSet<Key> {
    let all: Vec<(usize, usize)> = parse
        .comments()
        .map(|c| {
            let l = c.location();
            (l.start() as usize, l.end() as usize)
        })
        .collect();
    // `advance_through_directives`: a shebang, then a magic comment, then an
    // encoding comment, each only in that position.
    let mut skip = 0;
    let text = |i: usize| all.get(i).map(|&(s, e)| &src[s..e]);
    if text(skip).is_some_and(|t| t.starts_with(b"#!")) {
        skip += 1;
    }
    if text(skip).is_some_and(magic_comment) {
        skip += 1;
    }
    if text(skip).is_some_and(encoding_comment) {
        skip += 1;
    }
    let mut line_starts = vec![0];
    line_starts.extend(
        src.iter()
            .enumerate()
            .filter(|&(_, &b)| b == b'\n')
            .map(|(i, _)| i + 1),
    );
    let line = |pos: usize| line_starts.partition_point(|&s| s <= pos);
    let comments: Vec<(usize, usize)> = all[skip..]
        .iter()
        .filter(|&&(s, e)| src[s..e].starts_with(b"#:"))
        .map(|&(s, e)| (e, line(s)))
        .collect();
    let mut owners = HashSet::new();
    if comments.is_empty() {
        return owners;
    }
    let mut a = Assoc {
        comments,
        next: 0,
        line_starts: &line_starts,
        owners: &mut owners,
        stack: vec![],
        stmts_transparent: false,
    };
    // The root is the program's statements (a `begin` with two or more).
    a.visit(root);
    owners
}

/// Parser's `MAGIC_COMMENT_RE`.
fn magic_comment(text: &[u8]) -> bool {
    let Some(rest) = text.strip_prefix(b"#") else {
        return false;
    };
    let ws = |s: &[u8]| -> usize { s.iter().take_while(|b| b.is_ascii_whitespace()).count() };
    let rest = &rest[ws(rest)..];
    let (emacs, rest) = match rest.strip_prefix(b"-*-") {
        Some(r) => (true, r),
        None => (false, rest),
    };
    let rest = &rest[ws(rest)..];
    let keyword = [
        &b"frozen_string_literal:"[..],
        b"warn_indent:",
        b"warn_past_scope:",
    ]
    .iter()
    .any(|k| rest.starts_with(k));
    keyword && (!emacs || text.ends_with(b"-*-"))
}

/// Parser's `Buffer::ENCODING_RE` (an encoding name of at least one
/// character after `coding[:=]`).
fn encoding_comment(text: &[u8]) -> bool {
    let mut i = 0;
    while let Some(off) = find(&text[i..], b"coding") {
        let at = i + off;
        let pre = if at >= 2 && &text[at - 2..at] == b"en" {
            at.checked_sub(3).map(|p| text[p])
        } else {
            None
        };
        let pre_direct = at.checked_sub(1).map(|p| text[p]);
        let sep = |b: Option<u8>| b.is_some_and(|b| b == b'#' || b.is_ascii_whitespace());
        if sep(pre) || sep(pre_direct) {
            let mut j = at + 6;
            while j < text.len() && text[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < text.len() && (text[j] == b':' || text[j] == b'=') {
                j += 1;
                while j < text.len() && text[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < text.len()
                    && (text[j].is_ascii_alphanumeric() || text[j] == b'_' || text[j] == b'-')
                {
                    return true;
                }
            }
        }
        i = at + 1;
    }
    false
}

fn find(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

struct Assoc<'a> {
    /// `#:` comments: (end offset, line), in source order.
    comments: Vec<(usize, usize)>,
    next: usize,
    line_starts: &'a [usize],
    owners: &'a mut HashSet<Key>,
    /// Per visited Prism node: its Parser node, if it is one.
    stack: Vec<Option<Key>>,
    /// The next `StatementsNode` holds a parent's children directly
    /// (`(...)`, `#{...}`, `begin ... end` without rescue/ensure).
    stmts_transparent: bool,
}

impl Assoc<'_> {
    fn line(&self, pos: usize) -> usize {
        self.line_starts.partition_point(|&s| s <= pos)
    }

    /// `process_leading_comments` (not for `begin` nodes).
    fn pre(&mut self, key: Key, is_begin: bool) {
        if is_begin {
            return;
        }
        while let Some(&(end, _)) = self.comments.get(self.next) {
            if end > key.0 {
                break;
            }
            self.owners.insert(key);
            self.next += 1;
        }
    }

    /// `process_trailing_comments`: sparse, then decorating comments.
    fn post(&mut self, key: Key) {
        while let Some(&(end, _)) = self.comments.get(self.next) {
            if end > key.1 {
                break;
            }
            self.owners.insert(key);
            self.next += 1;
        }
        let last_line = self.line(key.1);
        while let Some(&(_, line)) = self.comments.get(self.next) {
            if line != last_line {
                break;
            }
            self.owners.insert(key);
            self.next += 1;
        }
    }

    fn around(&mut self, key: Key, f: impl FnOnce(&mut Self)) {
        self.pre(key, key.2 == BEGIN);
        f(self);
        self.post(key);
    }

    /// The Parser node a Prism node is, or `None` for a Prism-only wrapper
    /// (or one whose Parser node the walk adds itself).
    fn parser_node(node: &Node<'_>) -> Option<(Key, bool)> {
        let skip = node.as_program_node().is_some()
            || node.as_statements_node().is_some()
            || node.as_arguments_node().is_some()
            || node.as_block_node().is_some()
            || node.as_else_node().is_some()
            || node.as_ensure_node().is_some()
            || node.as_rescue_node().is_some()
            || node.as_implicit_rest_node().is_some()
            || node.as_implicit_node().is_some()
            || node.as_numbered_parameters_node().is_some()
            || node.as_it_parameters_node().is_some()
            || node.as_parameters_node().is_some()
            || node.as_embedded_variable_node().is_some()
            || node
                .as_begin_node()
                .is_some_and(|b| b.begin_keyword_loc().is_none());
        if skip {
            return None;
        }
        let is_begin =
            node.as_parentheses_node().is_some() || node.as_embedded_statements_node().is_some();
        Some((real_key(node), is_begin))
    }

    fn visit_sorted(&mut self, mut children: Vec<Node<'_>>) {
        children.sort_by_key(|n| n.location().start());
        for c in &children {
            self.visit(c);
        }
    }

    fn visit_args(&mut self, args: Option<ArgumentsNode<'_>>) {
        if let Some(a) = args {
            self.visit_arguments_node(&a);
        }
    }

    fn visit_block_arg(&mut self, b: Option<BlockArgumentNode<'_>>) {
        if let Some(b) = b {
            self.visit(&b.as_node());
        }
    }

    fn opt(&mut self, n: Option<Node<'_>>) {
        if let Some(n) = n {
            self.visit(&n);
        }
    }

    fn cbase_or_parent(&mut self, parent: Option<Node<'_>>, delimiter: Location<'_>) {
        match parent {
            Some(p) => self.visit(&p),
            None => self.around(loc_key(&delimiter, CBASE), |_| {}),
        }
    }
}

impl<'pr> Visit<'pr> for Assoc<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let p = Self::parser_node(&node);
        if let Some((key, is_begin)) = p {
            self.pre(key, is_begin);
        }
        self.stack.push(p.map(|(k, _)| k));
    }

    fn visit_branch_node_leave(&mut self) {
        if let Some(Some(key)) = self.stack.pop() {
            self.post(key);
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.visit_branch_node_enter(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.visit_branch_node_leave();
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let transparent = std::mem::take(&mut self.stmts_transparent);
        if !transparent && node.body().iter().nth(1).is_some() {
            let key = loc_key(&node.location(), BEGIN);
            self.around(key, |s| ruby_prism::visit_statements_node(s, node));
        } else {
            ruby_prism::visit_statements_node(self, node);
        }
    }

    fn visit_parentheses_node(&mut self, node: &ParenthesesNode<'pr>) {
        if let Some(body) = node.body() {
            self.stmts_transparent = body.as_statements_node().is_some();
            self.visit(&body);
            self.stmts_transparent = false;
        }
    }

    fn visit_embedded_statements_node(&mut self, node: &EmbeddedStatementsNode<'pr>) {
        if let Some(body) = node.statements() {
            self.stmts_transparent = true;
            self.visit_statements_node(&body);
        }
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if let Some(s) = node.statements() {
            self.stmts_transparent = node.begin_keyword_loc().is_some()
                && node.rescue_clause().is_none()
                && node.ensure_clause().is_none();
            self.visit_statements_node(&s);
        }
        if let Some(r) = node.rescue_clause() {
            self.visit_rescue_node(&r);
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(e) = node.ensure_clause() {
            self.visit_ensure_node(&e);
        }
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        let kw = node.keyword_loc();
        let mut end = kw.end();
        if let Some(e) = node.exceptions().iter().last() {
            end = end.max(e.location().end());
        }
        if let Some(r) = node.reference() {
            end = end.max(r.location().end());
        }
        if let Some(s) = node.statements() {
            end = end.max(s.location().end());
        }
        let key = (kw.start() as usize, end as usize, RESBODY);
        self.around(key, |s| {
            for e in &node.exceptions() {
                s.visit(&e);
            }
            s.opt(node.reference());
            if let Some(st) = node.statements() {
                s.visit_statements_node(&st);
            }
        });
        if let Some(r) = node.subsequent() {
            self.visit_rescue_node(&r);
        }
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(block) = literal_block(node) {
            let (s, e) = send_range(node);
            self.around((s, e, SEND), |w| {
                w.opt(node.receiver());
                w.visit_args(node.arguments());
            });
            self.visit(&block.as_node());
        } else {
            ruby_prism::visit_call_node(self, node);
        }
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        match node.block().filter(|b| b.as_block_node().is_some()) {
            Some(block) => {
                let mut end = node.keyword_loc().end();
                if let Some(a) = node.arguments() {
                    end = end.max(a.location().end());
                }
                if let Some(r) = node.rparen_loc() {
                    end = end.max(r.end());
                }
                let key = (node.keyword_loc().start() as usize, end as usize, SEND);
                self.around(key, |w| w.visit_args(node.arguments()));
                self.visit(&block);
            }
            None => ruby_prism::visit_super_node(self, node),
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(block) = node.block() {
            self.around(loc_key(&node.keyword_loc(), SEND), |_| {});
            self.visit(&block.as_node());
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.around(loc_key(&node.operator_loc(), LAMBDA), |_| {});
        self.opt(node.parameters());
        self.opt(node.body());
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.opt(node.receiver());
        let args = match (node.lparen_loc(), node.rparen_loc(), node.parameters()) {
            (Some(l), Some(r), _) => Some((l.start() as usize, r.end() as usize, ARGS)),
            (_, _, Some(p)) => Some(loc_key(&p.location(), ARGS)),
            _ => None,
        };
        if let Some(key) = args {
            self.around(key, |w| {
                if let Some(p) = node.parameters() {
                    w.visit_parameters_node(&p);
                }
            });
        }
        self.opt(node.body());
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        let mut c = vec![node.predicate()];
        c.extend(node.statements().map(|s| s.as_node()));
        c.extend(node.subsequent());
        self.visit_sorted(c);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        let mut c = vec![node.predicate()];
        c.extend(node.statements().map(|s| s.as_node()));
        c.extend(node.else_clause().map(|s| s.as_node()));
        self.visit_sorted(c);
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        let mut c = vec![node.predicate()];
        c.extend(node.statements().map(|s| s.as_node()));
        self.visit_sorted(c);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        let mut c = vec![node.predicate()];
        c.extend(node.statements().map(|s| s.as_node()));
        self.visit_sorted(c);
    }

    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        let targets: Vec<Node<'pr>> = node
            .lefts()
            .iter()
            .chain(node.rest().filter(|r| r.as_implicit_rest_node().is_none()))
            .chain(node.rights().iter())
            .collect();
        let range = match (node.lparen_loc(), node.rparen_loc()) {
            (Some(l), Some(r)) => Some((l.start() as usize, r.end() as usize)),
            _ => targets
                .first()
                .zip(targets.last())
                .map(|(f, l)| (f.location().start() as usize, l.location().end() as usize)),
        };
        match range {
            Some((s, e)) => self.around((s, e, MLHS), |w| {
                for t in &targets {
                    w.visit(t);
                }
            }),
            None => {
                for t in &targets {
                    self.visit(t);
                }
            }
        }
        self.visit(&node.value());
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        self.cbase_or_parent(node.parent(), node.delimiter_loc());
    }

    fn visit_constant_path_target_node(&mut self, node: &ConstantPathTargetNode<'pr>) {
        self.cbase_or_parent(node.parent(), node.delimiter_loc());
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        let call = node.call();
        self.opt(call.receiver());
        self.visit_args(call.arguments());
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        let key = or_asgn_lhs_key(&node.as_node()).expect("or_asgn");
        self.around(key, |w| w.opt(node.receiver()));
        self.visit(&node.value());
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        let key = or_asgn_lhs_key(&node.as_node()).expect("and_asgn");
        self.around(key, |w| w.opt(node.receiver()));
        self.visit(&node.value());
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        let key = op_asgn_lhs_key(&node.as_node()).expect("op_asgn");
        self.around(key, |w| w.opt(node.receiver()));
        self.visit(&node.value());
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        let key = or_asgn_lhs_key(&node.as_node()).expect("or_asgn");
        self.around(key, |w| {
            w.opt(node.receiver());
            w.visit_args(node.arguments());
            w.visit_block_arg(node.block());
        });
        self.visit(&node.value());
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        let key = or_asgn_lhs_key(&node.as_node()).expect("and_asgn");
        self.around(key, |w| {
            w.opt(node.receiver());
            w.visit_args(node.arguments());
            w.visit_block_arg(node.block());
        });
        self.visit(&node.value());
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        let key = op_asgn_lhs_key(&node.as_node()).expect("op_asgn");
        self.around(key, |w| {
            w.opt(node.receiver());
            w.visit_args(node.arguments());
            w.visit_block_arg(node.block());
        });
        self.visit(&node.value());
    }

    fn visit_constant_path_or_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathOrWriteNode<'pr>,
    ) {
        let key = or_asgn_lhs_key(&node.as_node()).expect("or_asgn");
        self.around(key, |w| w.visit_constant_path_node(&node.target()));
        self.visit(&node.value());
    }

    fn visit_constant_path_and_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathAndWriteNode<'pr>,
    ) {
        let key = or_asgn_lhs_key(&node.as_node()).expect("and_asgn");
        self.around(key, |w| w.visit_constant_path_node(&node.target()));
        self.visit(&node.value());
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathOperatorWriteNode<'pr>,
    ) {
        let key = op_asgn_lhs_key(&node.as_node()).expect("op_asgn");
        self.around(key, |w| w.visit_constant_path_node(&node.target()));
        self.visit(&node.value());
    }

    // The simple `or_asgn`/`and_asgn`/`op_asgn` forms: a leaf lhs.
    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_instance_variable_or_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOrWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_instance_variable_and_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableAndWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_instance_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOperatorWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_class_variable_or_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOrWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_class_variable_and_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableAndWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_class_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOperatorWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_global_variable_or_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOrWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_global_variable_and_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableAndWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_global_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOperatorWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_constant_or_write_node(&mut self, node: &ruby_prism::ConstantOrWriteNode<'pr>) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_constant_and_write_node(&mut self, node: &ruby_prism::ConstantAndWriteNode<'pr>) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
    fn visit_constant_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantOperatorWriteNode<'pr>,
    ) {
        self.leaf_lhs(&node.as_node(), node.value());
    }
}

impl<'pr> Assoc<'_> {
    fn leaf_lhs(&mut self, node: &Node<'pr>, value: Node<'pr>) {
        let key = or_asgn_lhs_key(node)
            .or_else(|| op_asgn_lhs_key(node))
            .expect("assignment lhs");
        self.around(key, |_| {});
        self.visit(&value);
    }
}

// ---------------------------------------------------------------------------
// Parser node equality.

/// A Parser-shaped serialization of `node`: equal for nodes Parser's `==`
/// deems equal.
fn sx(src: &[u8], node: &Node<'_>, out: &mut Vec<u8>) {
    let open = |out: &mut Vec<u8>, tag: &[u8]| {
        out.push(b'(');
        out.extend_from_slice(tag);
    };
    let bytes = |out: &mut Vec<u8>, b: &[u8]| {
        out.push(b' ');
        out.extend_from_slice(format!("{}:", b.len()).as_bytes());
        out.extend_from_slice(b);
    };
    let opt = |out: &mut Vec<u8>, n: Option<Node<'_>>| match n {
        Some(n) => {
            out.push(b' ');
            sx(src, &n, out);
        }
        None => out.extend_from_slice(b" nil"),
    };
    if let Some(n) = node.as_local_variable_read_node() {
        open(out, b"lvar");
        bytes(out, n.name().as_slice());
    } else if let Some(n) = node.as_instance_variable_read_node() {
        open(out, b"ivar");
        bytes(out, n.name().as_slice());
    } else if let Some(n) = node.as_class_variable_read_node() {
        open(out, b"cvar");
        bytes(out, n.name().as_slice());
    } else if let Some(n) = node.as_global_variable_read_node() {
        open(out, b"gvar");
        bytes(out, n.name().as_slice());
    } else if let Some(n) = node.as_back_reference_read_node() {
        open(out, b"back_ref");
        bytes(out, n.name().as_slice());
    } else if let Some(n) = node.as_numbered_reference_read_node() {
        open(out, b"nth_ref");
        bytes(out, n.number().to_string().as_bytes());
    } else if node.as_self_node().is_some() {
        open(out, b"self");
    } else if node.as_nil_node().is_some() {
        open(out, b"nil");
    } else if node.as_true_node().is_some() {
        open(out, b"true");
    } else if node.as_false_node().is_some() {
        open(out, b"false");
    } else if let Some(n) = node.as_integer_node() {
        let v = n.value();
        let (neg, digits) = v.to_u32_digits();
        open(out, if neg { b"int-" } else { b"int" });
        // Drop leading zero digits so equal values serialize alike.
        let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
        for d in &digits[..len] {
            bytes(out, d.to_string().as_bytes());
        }
    } else if let Some(n) = node.as_float_node() {
        open(out, b"float");
        bytes(out, n.value().to_bits().to_string().as_bytes());
    } else if let Some(n) = node.as_string_node() {
        str_parts(n.content_loc().as_slice(), n.unescaped(), out, true);
        return;
    } else if let Some(n) = node.as_interpolated_string_node() {
        open(out, b"dstr");
        for p in &n.parts() {
            dstr_part(src, &p, out);
        }
    } else if let Some(n) = node.as_symbol_node() {
        open(out, b"sym");
        bytes(out, n.unescaped());
    } else if let Some(n) = node.as_interpolated_symbol_node() {
        open(out, b"dsym");
        for p in &n.parts() {
            dstr_part(src, &p, out);
        }
    } else if let Some(n) = node.as_x_string_node() {
        open(out, b"xstr");
        str_parts(n.content_loc().as_slice(), n.unescaped(), out, false);
    } else if let Some(n) = node.as_interpolated_x_string_node() {
        open(out, b"xstr");
        for p in &n.parts() {
            dstr_part(src, &p, out);
        }
    } else if let Some(n) = node.as_regular_expression_node() {
        open(out, b"regexp");
        bytes(out, n.content_loc().as_slice());
        let mut opts: Vec<u8> = n.closing_loc().as_slice().get(1..).unwrap_or(&[]).to_vec();
        opts.sort_unstable();
        opts.dedup();
        bytes(out, &opts);
    } else if let Some(n) = node.as_constant_read_node() {
        open(out, b"const nil");
        bytes(out, n.name().as_slice());
    } else if let Some(n) = node.as_constant_path_node() {
        open(out, b"const");
        match n.parent() {
            Some(p) => opt(out, Some(p)),
            None => out.extend_from_slice(b" (cbase)"),
        }
        bytes(out, n.name().map_or(&[][..], |c| c.as_slice()));
    } else if let Some(n) = node.as_call_node() {
        if literal_block(&n).is_some() {
            open(out, b"block?");
            bytes(out, node.location().as_slice());
        } else {
            open(
                out,
                if n.is_safe_navigation() {
                    b"csend"
                } else {
                    b"send"
                },
            );
            opt(out, n.receiver());
            bytes(out, n.name().as_slice());
            for a in parser_args(n.arguments(), n.block()) {
                opt(out, Some(a));
            }
        }
    } else if let Some(n) = node.as_block_argument_node() {
        open(out, b"block_pass");
        opt(out, n.expression());
    } else if let Some(n) = node.as_array_node() {
        open(out, b"array");
        for e in &n.elements() {
            opt(out, Some(e));
        }
    } else if let Some(n) = node.as_hash_node() {
        open(out, b"hash");
        for e in &n.elements() {
            opt(out, Some(e));
        }
    } else if let Some(n) = node.as_keyword_hash_node() {
        open(out, b"hash");
        for e in &n.elements() {
            opt(out, Some(e));
        }
    } else if let Some(n) = node.as_assoc_node() {
        open(out, b"pair");
        opt(out, Some(n.key()));
        opt(out, Some(n.value()));
    } else if let Some(n) = node.as_assoc_splat_node() {
        open(out, b"kwsplat");
        opt(out, n.value());
    } else if let Some(n) = node.as_splat_node() {
        open(out, b"splat");
        opt(out, n.expression());
    } else if let Some(n) = node.as_range_node() {
        open(
            out,
            if n.is_exclude_end() {
                b"erange"
            } else {
                b"irange"
            },
        );
        opt(out, n.left());
        opt(out, n.right());
    } else if let Some(n) = node.as_parentheses_node() {
        open(out, b"begin");
        if let Some(b) = n.body() {
            match b.as_statements_node() {
                Some(s) => {
                    for c in &s.body() {
                        opt(out, Some(c));
                    }
                }
                None => opt(out, Some(b)),
            }
        }
    } else if let Some(n) = node.as_and_node() {
        open(out, b"and");
        opt(out, Some(n.left()));
        opt(out, Some(n.right()));
    } else if let Some(n) = node.as_or_node() {
        open(out, b"or");
        opt(out, Some(n.left()));
        opt(out, Some(n.right()));
    } else if let Some(n) = node.as_defined_node() {
        open(out, b"defined?");
        opt(out, Some(n.value()));
    } else {
        open(out, b"?");
        bytes(out, node.location().as_slice());
    }
    out.push(b')');
}

/// A Parser `str`, or the `dstr` Parser makes of a literal spanning lines
/// (one `str` per source line). In a `dstr`, the parts are spliced in.
fn str_parts(content: &[u8], unescaped: &[u8], out: &mut Vec<u8>, wrap: bool) {
    let inner_newline = content
        .iter()
        .take(content.len().saturating_sub(1))
        .any(|&b| b == b'\n');
    let piece = |out: &mut Vec<u8>, s: &[u8]| {
        out.extend_from_slice(format!("(str {}:", s.len()).as_bytes());
        out.extend_from_slice(s);
        out.push(b')');
    };
    if !inner_newline {
        if !wrap {
            out.push(b' ');
        }
        piece(out, unescaped);
        return;
    }
    if wrap {
        out.extend_from_slice(b"(dstr");
    }
    for line in unescaped.split_inclusive(|&b| b == b'\n') {
        out.push(b' ');
        piece(out, line);
    }
    if wrap {
        out.push(b')');
    }
}

fn dstr_part(src: &[u8], part: &Node<'_>, out: &mut Vec<u8>) {
    if let Some(s) = part.as_string_node() {
        str_parts(s.content_loc().as_slice(), s.unescaped(), out, false);
    } else if let Some(e) = part.as_embedded_statements_node() {
        out.extend_from_slice(b" (begin");
        if let Some(st) = e.statements() {
            for c in &st.body() {
                out.push(b' ');
                sx(src, &c, out);
            }
        }
        out.push(b')');
    } else if let Some(v) = part.as_embedded_variable_node() {
        out.push(b' ');
        sx(src, &v.variable(), out);
    } else {
        out.push(b' ');
        sx(src, part, out);
    }
}

fn sx_of(src: &[u8], node: &Node<'_>) -> Vec<u8> {
    let mut out = vec![];
    sx(src, node, &mut out);
    out
}

fn opt_eq(src: &[u8], a: Option<&Node<'_>>, b: Option<&Node<'_>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => sx_of(src, a) == sx_of(src, b),
        _ => false,
    }
}

fn list_eq(src: &[u8], a: &[Node<'_>], b: &[Node<'_>]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| sx_of(src, x) == sx_of(src, y))
}

/// A call's Parser arguments: its arguments, then a `&blk` block pass.
fn parser_args<'pr>(args: Option<ArgumentsNode<'pr>>, block: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = args
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    v.extend(block.filter(|b| b.as_block_argument_node().is_some()));
    v
}

/// `call_type?`: a `send`/`csend` (a call with a literal block is a `block`).
fn is_call(node: &Node<'_>) -> bool {
    node.as_call_node()
        .is_some_and(|c| literal_block(&c).is_none())
}

/// A Parser `send`/`csend` reader for `reader_self_assignment?`.
struct Reader<'pr> {
    csend: bool,
    name: Vec<u8>,
    receiver: Option<Node<'pr>>,
    args: Vec<Node<'pr>>,
}

fn reader<'pr>(node: &Node<'pr>) -> Option<Reader<'pr>> {
    let c = node.as_call_node().filter(|c| literal_block(c).is_none())?;
    Some(Reader {
        csend: c.is_safe_navigation(),
        name: c.name().as_slice().to_vec(),
        receiver: c.receiver(),
        args: parser_args(c.arguments(), c.block()),
    })
}

/// A constant's Parser namespace: `None` for none, `Some(None)` for `cbase`.
enum Ns<'pr> {
    Nil,
    Cbase,
    Node(Node<'pr>),
}

fn const_parts<'pr>(node: &Node<'pr>) -> Option<(Ns<'pr>, Vec<u8>)> {
    if let Some(c) = node.as_constant_read_node() {
        return Some((Ns::Nil, c.name().as_slice().to_vec()));
    }
    let p = node.as_constant_path_node()?;
    let ns = p.parent().map_or(Ns::Cbase, Ns::Node);
    Some((ns, p.name().map_or(vec![], |n| n.as_slice().to_vec())))
}

fn ns_eq(src: &[u8], a: &Ns<'_>, b: &Ns<'_>) -> bool {
    match (a, b) {
        (Ns::Nil, Ns::Nil) | (Ns::Cbase, Ns::Cbase) => true,
        (Ns::Node(a), Ns::Node(b)) => sx_of(src, a) == sx_of(src, b),
        _ => false,
    }
}

/// `node.namespace == rhs.namespace && node.short_name == rhs.short_name`.
fn casgn_self(src: &[u8], ns: Ns<'_>, name: &[u8], rhs: &Node<'_>) -> bool {
    const_parts(rhs).is_some_and(|(rns, rname)| ns_eq(src, &ns, &rns) && name == rname)
}

// ---------------------------------------------------------------------------
// The cop.

struct Checker<'a> {
    src: &'a [u8],
    /// With `AllowRBSInlineAnnotation`: the nodes a `#:` comment belongs to.
    annotated: Option<HashSet<Key>>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_> {
    fn add(&mut self, (begin, end): (usize, usize)) {
        if self.seen.insert((begin, end)) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    /// `allow_rbs_inline_annotation? && rbs_inline_annotation?(node)`.
    fn annotated(&self, key: Option<Key>) -> bool {
        match (&self.annotated, key) {
            (Some(set), Some(k)) => set.contains(&k),
            _ => false,
        }
    }

    fn add_node(&mut self, node: &Node<'_>) {
        let l = node.location();
        self.add((l.start() as usize, l.end() as usize));
    }

    /// `on_send` for a `[]=` send: `handle_key_assignment`.
    fn key_assignment(&self, receiver: Option<Node<'_>>, args: &[Node<'_>]) -> bool {
        let Some((value, keys)) = args.split_last() else {
            return false;
        };
        let Some(value) = value.as_call_node() else {
            return false;
        };
        // A `block` value raises upstream (`BlockNode#receiver`).
        if literal_block(&value).is_some() || value.name().as_slice() != b"[]" {
            return false;
        }
        opt_eq(self.src, receiver.as_ref(), value.receiver().as_ref())
            && !keys.iter().any(is_call)
            && list_eq(
                self.src,
                keys,
                &parser_args(value.arguments(), value.block()),
            )
    }

    fn on_call(&mut self, call: &CallNode<'_>) {
        let name = call.name().as_slice();
        let args = parser_args(call.arguments(), call.block());
        let hit = if name == b"[]=" {
            self.key_assignment(call.receiver(), &args)
        } else if name.ends_with(b"=")
            && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=")
            && args.len() == 1
        {
            // `handle_attribute_assignment`.
            reader(&args[0]).is_some_and(|r| {
                r.args.is_empty()
                    && opt_eq(self.src, call.receiver().as_ref(), r.receiver.as_ref())
                    && r.name == name[..name.len() - 1]
            })
        } else {
            false
        };
        if hit && !self.annotated(call.receiver().map(|r| real_key(&r))) {
            self.add(send_range(call));
        }
    }

    /// `on_lvasgn` and its aliases.
    fn on_asgn(&mut self, node: &Node<'_>, name: &[u8], value: &Node<'_>) {
        let same = if node.as_local_variable_write_node().is_some() {
            value
                .as_local_variable_read_node()
                .is_some_and(|v| v.name().as_slice() == name)
        } else if node.as_instance_variable_write_node().is_some() {
            value
                .as_instance_variable_read_node()
                .is_some_and(|v| v.name().as_slice() == name)
        } else if node.as_class_variable_write_node().is_some() {
            value
                .as_class_variable_read_node()
                .is_some_and(|v| v.name().as_slice() == name)
        } else {
            value
                .as_global_variable_read_node()
                .is_some_and(|v| v.name().as_slice() == name)
        };
        if same && !self.annotated(Some(real_key(value))) {
            self.add_node(node);
        }
    }

    /// `on_masgn`.
    fn on_masgn(&mut self, node: &MultiWriteNode<'_>) {
        let targets: Vec<Node<'_>> = node
            .lefts()
            .iter()
            .chain(node.rest().filter(|r| r.as_implicit_rest_node().is_none()))
            .chain(node.rights().iter())
            .collect();
        let value = node.value();
        let Some(array) = value.as_array_node() else {
            return;
        };
        let elements: Vec<Node<'_>> = array.elements().iter().collect();
        if targets.len() != elements.len()
            || !targets
                .iter()
                .zip(&elements)
                .all(|(l, r)| var_matches(l, r))
        {
            return;
        }
        if !self.annotated(first_assignment(&targets)) {
            self.add_node(&node.as_node());
        }
    }

    /// `on_or_asgn`/`on_and_asgn`.
    fn on_or_asgn(&mut self, node: &Node<'_>, value: &Node<'_>) {
        let hit = if let Some(n) = node.as_local_variable_or_write_node() {
            local_read(value, n.name().as_slice())
        } else if let Some(n) = node.as_local_variable_and_write_node() {
            local_read(value, n.name().as_slice())
        } else if let Some(n) = node.as_instance_variable_or_write_node() {
            ivar_read(value, n.name().as_slice())
        } else if let Some(n) = node.as_instance_variable_and_write_node() {
            ivar_read(value, n.name().as_slice())
        } else if let Some(n) = node.as_class_variable_or_write_node() {
            cvar_read(value, n.name().as_slice())
        } else if let Some(n) = node.as_class_variable_and_write_node() {
            cvar_read(value, n.name().as_slice())
        } else if let Some(n) = node.as_global_variable_or_write_node() {
            gvar_read(value, n.name().as_slice())
        } else if let Some(n) = node.as_global_variable_and_write_node() {
            gvar_read(value, n.name().as_slice())
        } else if let Some(n) = node.as_constant_or_write_node() {
            casgn_self(self.src, Ns::Nil, n.name().as_slice(), value)
        } else if let Some(n) = node.as_constant_and_write_node() {
            casgn_self(self.src, Ns::Nil, n.name().as_slice(), value)
        } else if let Some(n) = node.as_constant_path_or_write_node() {
            let (ns, name) = const_parts(&n.target().as_node()).expect("const");
            casgn_self(self.src, ns, &name, value)
        } else if let Some(n) = node.as_constant_path_and_write_node() {
            let (ns, name) = const_parts(&n.target().as_node()).expect("const");
            casgn_self(self.src, ns, &name, value)
        } else if let Some(n) = node.as_call_or_write_node() {
            let lhs = Reader {
                csend: n.is_safe_navigation(),
                name: n.read_name().as_slice().to_vec(),
                receiver: n.receiver(),
                args: vec![],
            };
            self.reader_self(&lhs, value)
        } else if let Some(n) = node.as_call_and_write_node() {
            let lhs = Reader {
                csend: n.is_safe_navigation(),
                name: n.read_name().as_slice().to_vec(),
                receiver: n.receiver(),
                args: vec![],
            };
            self.reader_self(&lhs, value)
        } else if let Some(n) = node.as_index_or_write_node() {
            let lhs = Reader {
                csend: n.is_safe_navigation(),
                name: b"[]".to_vec(),
                receiver: n.receiver(),
                args: parser_args(n.arguments(), n.block().map(|b| b.as_node())),
            };
            self.reader_self(&lhs, value)
        } else if let Some(n) = node.as_index_and_write_node() {
            let lhs = Reader {
                csend: n.is_safe_navigation(),
                name: b"[]".to_vec(),
                receiver: n.receiver(),
                args: parser_args(n.arguments(), n.block().map(|b| b.as_node())),
            };
            self.reader_self(&lhs, value)
        } else {
            false
        };
        if hit && !self.annotated(or_asgn_lhs_key(node)) {
            self.add_node(node);
        }
    }

    /// `reader_self_assignment?`.
    fn reader_self(&self, lhs: &Reader<'_>, rhs: &Node<'_>) -> bool {
        let Some(rhs) = reader(rhs) else {
            return false;
        };
        rhs.csend == lhs.csend
            && rhs.name == lhs.name
            && opt_eq(self.src, lhs.receiver.as_ref(), rhs.receiver.as_ref())
            && list_eq(self.src, &lhs.args, &rhs.args)
            && !lhs.args.iter().any(is_call)
    }
}

fn local_read(value: &Node<'_>, name: &[u8]) -> bool {
    value
        .as_local_variable_read_node()
        .is_some_and(|v| v.name().as_slice() == name)
}

fn ivar_read(value: &Node<'_>, name: &[u8]) -> bool {
    value
        .as_instance_variable_read_node()
        .is_some_and(|v| v.name().as_slice() == name)
}

fn cvar_read(value: &Node<'_>, name: &[u8]) -> bool {
    value
        .as_class_variable_read_node()
        .is_some_and(|v| v.name().as_slice() == name)
}

fn gvar_read(value: &Node<'_>, name: &[u8]) -> bool {
    value
        .as_global_variable_read_node()
        .is_some_and(|v| v.name().as_slice() == name)
}

/// `rhs_matches_lhs?` for an `mlhs` item.
fn var_matches(lhs: &Node<'_>, rhs: &Node<'_>) -> bool {
    if let Some(t) = lhs.as_local_variable_target_node() {
        return local_read(rhs, t.name().as_slice());
    }
    if let Some(t) = lhs.as_instance_variable_target_node() {
        return ivar_read(rhs, t.name().as_slice());
    }
    if let Some(t) = lhs.as_class_variable_target_node() {
        return cvar_read(rhs, t.name().as_slice());
    }
    if let Some(t) = lhs.as_global_variable_target_node() {
        return gvar_read(rhs, t.name().as_slice());
    }
    false
}

/// `MlhsNode#assignments.first`.
fn first_assignment(targets: &[Node<'_>]) -> Option<Key> {
    let first = targets.first()?;
    if let Some(s) = first.as_splat_node() {
        return Some(s.expression().map_or(real_key(first), |e| real_key(&e)));
    }
    if let Some(m) = first.as_multi_target_node() {
        let inner: Vec<Node<'_>> = m
            .lefts()
            .iter()
            .chain(m.rest().filter(|r| r.as_implicit_rest_node().is_none()))
            .chain(m.rights().iter())
            .collect();
        return first_assignment(&inner);
    }
    Some(real_key(first))
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
        let key = real_key(&node.receiver());
        if self.key_assignment(Some(node.receiver()), &args) && !self.annotated(Some(key)) {
            self.add_node(&node.as_node());
        }
        ruby_prism::visit_index_target_node(self, node);
    }

    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.on_asgn(&node.as_node(), node.name().as_slice(), &node.value());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_instance_variable_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableWriteNode<'pr>,
    ) {
        self.on_asgn(&node.as_node(), node.name().as_slice(), &node.value());
        ruby_prism::visit_instance_variable_write_node(self, node);
    }

    fn visit_class_variable_write_node(&mut self, node: &ruby_prism::ClassVariableWriteNode<'pr>) {
        self.on_asgn(&node.as_node(), node.name().as_slice(), &node.value());
        ruby_prism::visit_class_variable_write_node(self, node);
    }

    fn visit_global_variable_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableWriteNode<'pr>,
    ) {
        self.on_asgn(&node.as_node(), node.name().as_slice(), &node.value());
        ruby_prism::visit_global_variable_write_node(self, node);
    }

    fn visit_constant_write_node(&mut self, node: &ruby_prism::ConstantWriteNode<'pr>) {
        let value = node.value();
        if casgn_self(self.src, Ns::Nil, node.name().as_slice(), &value)
            && !self.annotated(Some(real_key(&value)))
        {
            self.add_node(&node.as_node());
        }
        ruby_prism::visit_constant_write_node(self, node);
    }

    fn visit_constant_path_write_node(&mut self, node: &ruby_prism::ConstantPathWriteNode<'pr>) {
        let value = node.value();
        let (ns, name) = const_parts(&node.target().as_node()).expect("const");
        if casgn_self(self.src, ns, &name, &value) && !self.annotated(Some(real_key(&value))) {
            self.add_node(&node.as_node());
        }
        ruby_prism::visit_constant_path_write_node(self, node);
    }

    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        self.on_masgn(node);
        ruby_prism::visit_multi_write_node(self, node);
    }

    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if or_asgn_lhs_key(&node).is_some() {
            let value = or_asgn_value(&node);
            self.on_or_asgn(&node, &value);
        }
    }
}

/// The value of an `*OrWriteNode`/`*AndWriteNode`.
fn or_asgn_value<'pr>(node: &Node<'pr>) -> Node<'pr> {
    macro_rules! value {
        ($($m:ident),*) => {
            $(if let Some(n) = node.$m() { return n.value(); })*
        };
    }
    value!(
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
        as_index_or_write_node,
        as_index_and_write_node
    );
    unreachable!("or_asgn_value on a non-or_asgn node")
}
