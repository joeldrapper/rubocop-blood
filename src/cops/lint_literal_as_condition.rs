//! `Lint/LiteralAsCondition`, on Prism's AST with Parser's view of it.
//!
//! Upstream's callbacks (`on_and`, `on_or`, `on_if`, `on_while`,
//! `on_while_post`, `on_until`, `on_until_post`, `on_case`,
//! `on_case_match`, `on_send` for `!`) run here in Prism's pre-order, which
//! matches Commissioner's for everything that matters: an ancestor's
//! callback runs before its descendants' (siblings never share an offense
//! range). Two pieces of upstream state are kept as upstream keeps them:
//! the offense ranges already added (a second offense at a range is dropped
//! with its corrector block) and the nodes `replace_node` ignored (a
//! correction inside an ignored ancestor is skipped). A corrector block runs
//! only when no directive disables the offense (`enabled_lines?`).
//!
//! Parser-vs-Prism mapping:
//!
//! * Literal types (`literal?`, `truthy_literal?`, `falsey_literal?`,
//!   `basic_literal?`): Prism's literal nodes with Parser's types;
//!   `__FILE__`/`__LINE__` are `str`/`int`, a string literal spanning source
//!   lines (or a heredoc of several lines) is a `dstr` ([`parser_sexp`]),
//!   `- 1` is an `int` under parser_whitequark. A regexp or range in a
//!   condition is `match_current_line`/a flip-flop in both ASTs.
//! * A pattern guard, an `if`/`unless` around the pattern in Prism, is
//!   Parser's `if_guard`/`unless_guard`: no `on_if`.
//! * `elsif` is an `if` whose expression stops before `end` (and has no
//!   `end` loc); `unless` branches are normalized as `IfNode#if_branch`;
//!   a body of two or more statements is a `begin`, one statement is itself.
//! * `value_used?`/`removable?` walk the Prism ancestors, skipping nodes
//!   Parser does not have (`StatementsNode` of one statement, `ElseNode`,
//!   `ArgumentsNode`, `BlockNode`); parentheses and `#{}` are `begin`,
//!   `begin ... end` without `rescue`/`ensure` is `kwbegin`.
//! * `match_var` (case-in): a local variable target inside a pattern (not
//!   in a guard or a pin).
//! * `range_with_comments` (the truthy `elsif` correction): the body's
//!   comments as Parser's associator assigns them: leading comments after
//!   the condition's line, and a comment after the body on its last line
//!   unless the condition or a descendant node ends on that line (which
//!   takes it).
//! * A Parser `then`/resbody `then_t` can be a `;` (parser_whitequark's
//!   `term`, the Prism translator's `srange_semicolon`), which ends an
//!   `elsif` or `rescue` without a body; only parser_whitequark keeps a
//!   resbody's `then`.
//! * `orphans_loop_control_keyword?`: `next`/`break`/`redo` in the
//!   do-while body outside any block (a call with a literal block, a
//!   lambda) or loop.

use super::nodes::Kind;
use super::util::{literal_block, offense, parser_sexp, send_range, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BeginNode, CallNode, IfNode, Node, StatementsNode, Visit};
use std::collections::HashSet;
use std::mem::Discriminant;

pub const COP_NAME: &str = "Lint/LiteralAsCondition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&LiteralAsCondition),
    notes: "0 diffs: spec corpus, 10 corpus variants, configs (TargetRubyVersion 2.7/3.4, \
            AutoCorrect false/always) on rails+discourse+edge, difftest -a/-A (rubocop specs, \
            sinatra, rubocop-rspec); edge -a/-A by hand on both engines: if/unless/elsif/else \
            (empty branches, `;`/`then` ends, comments around the elsif body), ternaries, \
            modifier and begin..end while/until (rescue/ensure bodies, `then`/`;`, \
            next/break/redo with blocks/lambdas/loops), case/when, case-in (match vars, pins, \
            guards), `!`/`not`, &&/|| chains, ranges/flip-flops, regexps, dstr/dsym/heredocs \
            (multi-line sym is dsym), __FILE__/__LINE__, value-used contexts, directives, \
            CRLF, BOM, Shift_JIS/ISO-8859-1, __END__; native autocorrect",
};

pub struct LiteralAsCondition;

pub struct Cfg;

impl super::NativeCop for LiteralAsCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments = file
            .parse
            .comments()
            .map(|c| {
                let l = c.location();
                let (b, e) = (l.start() as usize, l.end() as usize);
                // Parser's buffer has `\r\n` normalized: no `\r` in a comment.
                (
                    b,
                    if file.source.raw.get(e.wrapping_sub(1)) == Some(&b'\r') {
                        e - 1
                    } else {
                        e
                    },
                )
            })
            .collect();
        let mut w = Walker {
            file,
            fold: file.config.parser_engine() == "parser_whitequark",
            comments,
            stack: vec![],
            seen: HashSet::new(),
            ignored: HashSet::new(),
            out: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::AndNode,
            Kind::OrNode,
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::WhileNode,
            Kind::UntilNode,
            Kind::CaseNode,
            Kind::CaseMatchNode,
            Kind::CallNode,
        ]) {
            // The old walk did its work in `visit_branch_node_enter`, which
            // ruby-prism calls only for nodes it enters generically.
            if !nodes.entered(id) {
                continue;
            }
            let node = nodes.node(id);
            // `on_send` looks at nothing else.
            if let Some(c) = node.as_call_node()
                && (c.name().as_slice() != b"!" || c.is_safe_navigation())
            {
                continue;
            }
            // The old stack: every entered ancestor, outermost first.
            w.stack.clear();
            w.stack.extend(
                nodes
                    .ancestors(id)
                    .filter(|&a| nodes.entered(a))
                    .map(|a| nodes.node(a)),
            );
            w.stack.reverse();
            w.enter(node);
        }
        w.out
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lit {
    Truthy,
    Falsey,
}

type Key<'pr> = (usize, usize, Discriminant<Node<'pr>>);

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn key<'pr>(n: &Node<'pr>) -> Key<'pr> {
    let (b, e) = range(n);
    (b, e, std::mem::discriminant(n))
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    key(a) == key(b)
}

fn is_elsif(n: &IfNode<'_>) -> bool {
    n.if_keyword_loc().is_some_and(|l| l.as_slice() == b"elsif")
}

/// The end of the `;` that is Parser's `begin_t` (`then`) or resbody
/// `then_t` when no `then` was written: parser_whitequark's `term` (spaces
/// and line continuations, then `;`; a newline ends it), or the Prism
/// translator's `srange_semicolon` (`\A\s*;` before `limit`).
fn semicolon_end(src: &[u8], mut i: usize, limit: usize, whitequark: bool) -> Option<usize> {
    if whitequark {
        loop {
            match src.get(i)? {
                b' ' | b'\t' | b'\r' | 0x0b | 0x0c => i += 1,
                b'\\' if src.get(i + 1) == Some(&b'\n') => i += 2,
                b'\\' if src.get(i + 1..i + 3) == Some(b"\r\n") => i += 3,
                b';' => return Some(i + 1),
                _ => return None,
            }
        }
    }
    while i < limit && matches!(src.get(i)?, b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c) {
        i += 1;
    }
    (i < limit && src.get(i) == Some(&b';')).then_some(i + 1)
}

/// The Parser expression of an `elsif` (`condition_map` without `end`).
fn elsif_range(n: &IfNode<'_>, src: &[u8], whitequark: bool) -> (usize, usize) {
    let start = n.location().start() as usize;
    let end = match n.subsequent() {
        Some(s) => match s.as_if_node() {
            Some(i) => elsif_range(&i, src, whitequark).1,
            None => {
                let e = s.as_else_node().expect("else");
                e.statements()
                    .map_or(e.else_keyword_loc().end() as usize, |st| {
                        range(&st.as_node()).1
                    })
            }
        },
        None => match (n.statements(), n.then_keyword_loc()) {
            (Some(st), _) => range(&st.as_node()).1,
            (None, Some(t)) => t.end() as usize,
            (None, None) => {
                let pred = range(&n.predicate()).1;
                let limit = n
                    .end_keyword_loc()
                    .map_or(src.len(), |l| l.start() as usize);
                semicolon_end(src, pred, limit, whitequark).unwrap_or(pred)
            }
        },
    };
    (start, end)
}

/// The Parser expression of a node.
fn parser_range(n: &Node<'_>, src: &[u8], whitequark: bool) -> (usize, usize) {
    match n.as_if_node() {
        Some(i) if is_elsif(&i) => elsif_range(&i, src, whitequark),
        _ => range(n),
    }
}

/// `send_type? && prefix_bang?`.
fn prefix_bang<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    let c = n.as_call_node()?;
    (c.name().as_slice() == b"!"
        && !c.is_safe_navigation()
        && literal_block(&c).is_none()
        && c.message_loc().is_some_and(|m| m.as_slice() == b"!"))
    .then(|| c.receiver())
    .flatten()
}

/// `void_value_expression?`: `return`/`break`/`next`, inside parentheses.
fn void_value(n: &Node<'_>) -> bool {
    if let Some(p) = n.as_parentheses_node() {
        let Some(b) = p.body() else { return false };
        return match b.as_statements_node() {
            Some(s) => s.body().iter().last().is_some_and(|l| void_value(&l)),
            None => void_value(&b),
        };
    }
    matches!(
        n,
        Node::ReturnNode { .. } | Node::BreakNode { .. } | Node::NextNode { .. }
    )
}

/// The Parser children of a `begin`-like node (parentheses, `#{}`,
/// `kwbegin`, a body of several statements).
fn begin_children<'pr>(n: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let stmts = |s: Option<StatementsNode<'pr>>| s.map_or(vec![], |s| s.body().iter().collect());
    match n {
        Node::StatementsNode { .. } => Some(stmts(n.as_statements_node())),
        Node::ParenthesesNode { .. } => Some(match n.as_parentheses_node()?.body() {
            None => vec![],
            Some(b) => match b.as_statements_node() {
                Some(s) => stmts(Some(s)),
                None => vec![b],
            },
        }),
        Node::EmbeddedStatementsNode { .. } => {
            Some(stmts(n.as_embedded_statements_node()?.statements()))
        }
        Node::BeginNode { .. } => {
            let b = n.as_begin_node()?;
            pure_kwbegin(&b).then(|| stmts(b.statements()))
        }
        _ => None,
    }
}

fn pure_kwbegin(b: &BeginNode<'_>) -> bool {
    b.begin_keyword_loc().is_some() && b.rescue_clause().is_none() && b.ensure_clause().is_none()
}

/// The Parser parent of `path[i]` (an index into `path`), skipping Prism
/// nodes Parser does not have.
fn parser_parent(path: &[&Node<'_>], i: usize) -> Option<usize> {
    let mut j = i;
    while j > 0 {
        j -= 1;
        match path[j] {
            Node::StatementsNode { .. } => {
                let s = path[j].as_statements_node().unwrap();
                let wrapped = j > 0
                    && matches!(
                        path[j - 1],
                        Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. }
                    )
                    || j > 0
                        && path[j - 1]
                            .as_begin_node()
                            .is_some_and(|b| pure_kwbegin(&b));
                if s.body().len() >= 2 && !wrapped {
                    return Some(j);
                }
            }
            Node::ElseNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::BlockNode { .. }
            | Node::ProgramNode { .. } => {}
            _ => return Some(j),
        }
    }
    None
}

fn is_predicate(parent: &Node<'_>, child: &Node<'_>) -> bool {
    let pred = match parent {
        Node::IfNode { .. } => Some(parent.as_if_node().unwrap().predicate()),
        Node::UnlessNode { .. } => Some(parent.as_unless_node().unwrap().predicate()),
        Node::CaseNode { .. } => parent.as_case_node().unwrap().predicate(),
        Node::WhileNode { .. } => Some(parent.as_while_node().unwrap().predicate()),
        Node::UntilNode { .. } => Some(parent.as_until_node().unwrap().predicate()),
        _ => None,
    };
    pred.is_some_and(|p| same(&p, child))
}

/// `Node#value_used?` for `path[i]`.
fn value_used(path: &[&Node<'_>], i: usize) -> bool {
    let Some(j) = parser_parent(path, i) else {
        return false;
    };
    let p = path[j];
    if let Some(children) = begin_children(p) {
        return children.last().is_some_and(|l| same(l, path[i])) && value_used(path, j);
    }
    match p {
        Node::ArrayNode { .. }
        | Node::HashNode { .. }
        | Node::KeywordHashNode { .. }
        | Node::AssocNode { .. }
        | Node::DefinedNode { .. }
        | Node::InterpolatedStringNode { .. }
        | Node::InterpolatedSymbolNode { .. }
        | Node::InterpolatedRegularExpressionNode { .. }
        | Node::InterpolatedXStringNode { .. }
        | Node::RangeNode { .. }
        | Node::FlipFlopNode { .. }
        | Node::WhenNode { .. } => value_used(path, j),
        Node::ForNode { .. } => {
            let body = p.as_for_node().unwrap().statements();
            let (b, e) = range(path[i]);
            if body.is_some_and(|s| {
                let (sb, se) = range(&s.as_node());
                sb <= b && e <= se
            }) {
                value_used(path, j)
            } else {
                true
            }
        }
        Node::IfNode { .. } | Node::UnlessNode { .. } | Node::CaseNode { .. } => {
            is_predicate(p, path[i]) || value_used(path, j)
        }
        Node::WhileNode { .. } | Node::UntilNode { .. } => is_predicate(p, path[i]),
        _ => true,
    }
}

/// `removable?` for the last node of `path`.
fn removable(path: &[&Node<'_>]) -> bool {
    let i = path.len() - 1;
    if value_used(path, i) {
        return false;
    }
    let Some(j) = parser_parent(path, i) else {
        return true;
    };
    let p = path[j];
    if begin_children(p).is_some() || p.as_when_node().is_some() {
        return true;
    }
    match p {
        Node::IfNode { .. } => {
            let n = p.as_if_node().unwrap();
            n.if_keyword_loc().is_some() && !is_elsif(&n) && n.end_keyword_loc().is_some()
        }
        Node::UnlessNode { .. } => p.as_unless_node().unwrap().end_keyword_loc().is_some(),
        Node::WhileNode { .. } => {
            let n = p.as_while_node().unwrap();
            !n.is_begin_modifier() && n.end_keyword_loc().is_some()
        }
        Node::UntilNode { .. } => {
            let n = p.as_until_node().unwrap();
            !n.is_begin_modifier() && n.end_keyword_loc().is_some()
        }
        _ => false,
    }
}

/// The Parser children of a do-while's `kwbegin`: its statements, or the
/// one `rescue`/`ensure` node (`eh_keyword_map` ranges).
fn kwbegin_child_ranges(b: &BeginNode<'_>, src: &[u8], whitequark: bool) -> Vec<(usize, usize)> {
    let stmts = b.statements().map(|s| range(&s.as_node()));
    if b.rescue_clause().is_none() && b.ensure_clause().is_none() {
        return b
            .statements()
            .map_or(vec![], |s| s.body().iter().map(|n| range(&n)).collect());
    }
    let rescue = b.rescue_clause().map(|first| {
        let start = stmts.map_or(first.keyword_loc().start() as usize, |s| s.0);
        let end = match b.else_clause() {
            Some(e) => e
                .statements()
                .map_or(e.else_keyword_loc().end() as usize, |s| {
                    range(&s.as_node()).1
                }),
            None => {
                let mut last = first;
                while let Some(n) = last.subsequent() {
                    last = n;
                }
                // `rescue_body_map`: the body, else `then_t` (`then` under
                // parser_whitequark, a `;` under both), else the variable,
                // the exceptions or the keyword.
                let head = if let Some(r) = last.reference() {
                    range(&r).1
                } else if let Some(x) = last.exceptions().iter().last() {
                    range(&x).1
                } else {
                    last.keyword_loc().end() as usize
                };
                let limit = b
                    .ensure_clause()
                    .map(|e| e.location().start() as usize)
                    .or(b.end_keyword_loc().map(|l| l.start() as usize))
                    .unwrap_or(head + 1);
                if let Some(s) = last.statements() {
                    range(&s.as_node()).1
                } else if let Some(t) = last.then_keyword_loc().filter(|_| whitequark) {
                    t.end() as usize
                } else {
                    semicolon_end(src, head, limit, whitequark).unwrap_or(head)
                }
            }
        };
        (start, end)
    });
    let compound = rescue.or(stmts);
    let r = match b.ensure_clause() {
        Some(en) => {
            let kw = en.ensure_keyword_loc();
            (
                compound.map_or(kw.start() as usize, |c| c.0),
                en.statements()
                    .map_or(kw.end() as usize, |s| range(&s.as_node()).1),
            )
        }
        None => compound.expect("rescue"),
    };
    vec![r]
}

/// Whether a call (or `super`) carries a literal block: Parser's `block`.
fn has_literal_block(n: &Node<'_>) -> bool {
    match n {
        Node::CallNode { .. } => literal_block(&n.as_call_node().unwrap()).is_some(),
        Node::SuperNode { .. } => n
            .as_super_node()
            .unwrap()
            .block()
            .is_some_and(|b| b.as_block_node().is_some()),
        Node::ForwardingSuperNode { .. } => n.as_forwarding_super_node().unwrap().block().is_some(),
        _ => false,
    }
}

/// `orphans_loop_control_keyword?` over a do-while body.
#[derive(Default)]
struct Orphans {
    scopes: Vec<bool>,
    depth: usize,
    found: bool,
}

impl<'pr> Visit<'pr> for Orphans {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 0 && matches!(node, Node::BreakNode { .. } | Node::NextNode { .. }) {
            self.found = true;
        }
        let scope = matches!(
            node,
            Node::WhileNode { .. }
                | Node::UntilNode { .. }
                | Node::ForNode { .. }
                | Node::LambdaNode { .. }
                | Node::BlockNode { .. }
        ) || has_literal_block(&node);
        self.depth += scope as usize;
        self.scopes.push(scope);
    }

    fn visit_branch_node_leave(&mut self) {
        if self.scopes.pop() == Some(true) {
            self.depth -= 1;
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 0
            && matches!(
                node,
                Node::RedoNode { .. } | Node::BreakNode { .. } | Node::NextNode { .. }
            )
        {
            self.found = true;
        }
    }
}

/// `descendants.any?(&:match_var_type?)` for a `case ... in`.
#[derive(Default)]
struct MatchVar {
    pattern: bool,
    found: bool,
}

impl MatchVar {
    fn with(&mut self, pattern: bool, n: &Node<'_>) {
        let saved = std::mem::replace(&mut self.pattern, pattern);
        self.visit(n);
        self.pattern = saved;
    }
}

impl<'pr> Visit<'pr> for MatchVar {
    fn visit_local_variable_target_node(&mut self, _: &ruby_prism::LocalVariableTargetNode<'pr>) {
        self.found |= self.pattern;
    }

    fn visit_in_node(&mut self, n: &ruby_prism::InNode<'pr>) {
        self.with(true, &n.pattern());
        if let Some(s) = n.statements() {
            self.with(false, &s.as_node());
        }
    }

    fn visit_match_predicate_node(&mut self, n: &ruby_prism::MatchPredicateNode<'pr>) {
        self.with(false, &n.value());
        self.with(true, &n.pattern());
    }

    fn visit_match_required_node(&mut self, n: &ruby_prism::MatchRequiredNode<'pr>) {
        self.with(false, &n.value());
        self.with(true, &n.pattern());
    }

    fn visit_pinned_expression_node(&mut self, n: &ruby_prism::PinnedExpressionNode<'pr>) {
        self.with(false, &n.expression());
    }

    fn visit_if_node(&mut self, n: &IfNode<'pr>) {
        if !self.pattern {
            return ruby_prism::visit_if_node(self, n);
        }
        // A guard (`in pattern if cond`).
        self.with(false, &n.predicate());
        if let Some(s) = n.statements() {
            self.with(true, &s.as_node());
        }
    }

    fn visit_unless_node(&mut self, n: &ruby_prism::UnlessNode<'pr>) {
        if !self.pattern {
            return ruby_prism::visit_unless_node(self, n);
        }
        self.with(false, &n.predicate());
        if let Some(s) = n.statements() {
            self.with(true, &s.as_node());
        }
    }
}

/// Whether a Parser descendant of the visited node ends on `line`
/// (Prism-only wrappers aside), for the comment associator.
struct EndsOnLine<'a> {
    index: &'a crate::source::LineIndex,
    line: usize,
    depth: usize,
    found: bool,
}

impl EndsOnLine<'_> {
    fn check(&mut self, end: usize) {
        self.found |= self.index.line_of(end) == self.line;
    }
}

impl<'pr> Visit<'pr> for EndsOnLine<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let wrapper = matches!(
            node,
            Node::StatementsNode { .. }
                | Node::ArgumentsNode { .. }
                | Node::BlockNode { .. }
                | Node::ElseNode { .. }
                | Node::ParametersNode { .. }
                | Node::EnsureNode { .. }
                | Node::RescueNode { .. }
        );
        if self.depth > 0 && !wrapper {
            self.check(range(&node).1);
        }
        if let Some(c) = node.as_call_node().filter(|c| literal_block(c).is_some()) {
            self.check(send_range(&c).1);
        }
        self.depth += 1;
    }

    fn visit_branch_node_leave(&mut self) {
        self.depth -= 1;
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth > 0 {
            self.check(range(&node).1);
        }
    }
}

/// Ruby's `String#sub` with a string pattern: the first occurrence of
/// `pat` replaced, byte for byte.
fn sub(s: &[u8], pat: &[u8], with: &[u8]) -> Vec<u8> {
    match s.windows(pat.len()).position(|w| w == pat) {
        Some(i) => [&s[..i], with, &s[i + pat.len()..]].concat(),
        None => s.to_vec(),
    }
}

struct Walker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    fold: bool,
    comments: Vec<(usize, usize)>,
    /// The entered ancestors of the node at hand, outermost first (the
    /// old walk's stack).
    stack: Vec<&'a Node<'pr>>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    /// `ignore_node`.
    ignored: HashSet<Key<'pr>>,
    out: Vec<Offense>,
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn text(&self, (b, e): (usize, usize)) -> String {
        self.file.source.text(b, e).into_owned()
    }

    /// The range's bytes as Parser's buffer holds them (`node.source` in a
    /// correction).
    fn bytes(&self, r: (usize, usize)) -> Vec<u8> {
        self.wrap("", r, "")
    }

    /// `"#{prefix}#{source}#{suffix}"` with the source's buffer bytes.
    fn wrap(&self, prefix: &str, (b, e): (usize, usize), suffix: &str) -> Vec<u8> {
        let mut out = prefix.as_bytes().to_vec();
        self.file.source.buffer_bytes(b, e, &mut out);
        out.extend_from_slice(suffix.as_bytes());
        out
    }

    fn is_dstr(&self, n: &Node<'_>) -> bool {
        match n {
            Node::InterpolatedStringNode { .. } => true,
            Node::StringNode { .. } => parser_sexp(&self.file.source.raw, n).starts_with(b"(dstr"),
            _ => false,
        }
    }

    fn signed(&self, n: &Node<'_>) -> bool {
        self.fold
            && n.as_call_node()
                .is_some_and(|c| signed_numeric(&c).is_some())
    }

    /// `truthy_literal?` / `falsey_literal?`.
    fn lit(&self, n: &Node<'_>) -> Option<Lit> {
        match n {
            Node::FalseNode { .. } | Node::NilNode { .. } => Some(Lit::Falsey),
            Node::TrueNode { .. }
            | Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::SourceLineNode { .. }
            | Node::SourceFileNode { .. }
            | Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::XStringNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::RegularExpressionNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::RangeNode { .. } => Some(Lit::Truthy),
            _ if self.signed(n) => Some(Lit::Truthy),
            _ => None,
        }
    }

    /// The cop's `basic_literal?` (arrays of basic literals count).
    fn basic(&self, n: &Node<'_>) -> bool {
        match n {
            Node::ArrayNode { .. } => self.primitive_array(n),
            Node::StringNode { .. } => !self.is_dstr(n),
            // A symbol spanning source lines is a `dsym` (a `str` per line).
            Node::SymbolNode { .. } => n
                .as_symbol_node()
                .unwrap()
                .content_loc()
                .as_slice()
                .split_inclusive(|&b| b == b'\n')
                .nth(1)
                .is_none(),
            Node::FalseNode { .. }
            | Node::NilNode { .. }
            | Node::TrueNode { .. }
            | Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::SourceLineNode { .. }
            | Node::SourceFileNode { .. } => true,
            _ => self.signed(n),
        }
    }

    fn primitive_array(&self, n: &Node<'_>) -> bool {
        n.as_array_node()
            .is_some_and(|a| a.elements().iter().all(|e| self.basic(&e)))
    }

    /// `add_offense`'s bookkeeping: `None` for a range already reported,
    /// else whether the corrector block runs.
    fn claim(&mut self, r: (usize, usize)) -> Option<bool> {
        self.seen
            .insert(r)
            .then(|| self.file.enabled_lines(COP_NAME, r.0, r.1))
    }

    fn push(&mut self, (b, e): (usize, usize), message: String, edits: Option<Vec<Edit>>) {
        self.out
            .push(offense(COP_NAME, Severity::Warning, message, b, e, edits));
    }

    fn message(&self, r: (usize, usize)) -> String {
        format!("Literal `{}` appeared as a condition.", self.text(r))
    }

    fn add(&mut self, r: (usize, usize), correct: impl FnOnce(&mut Self) -> Option<Vec<Edit>>) {
        let Some(enabled) = self.claim(r) else {
            return;
        };
        let edits = if enabled { correct(self) } else { None };
        let msg = self.message(r);
        self.push(r, msg, edits);
    }

    /// `replace_node`: `target` is the node, `extra` an ancestor not on the
    /// stack yet (the current node, when replacing its condition).
    fn replace(
        &mut self,
        target: Key<'pr>,
        extra: Option<Key<'pr>>,
        (b, e): (usize, usize),
        text: Vec<u8>,
    ) -> Option<Vec<Edit>> {
        if self.stack.iter().any(|a| self.ignored.contains(&key(a)))
            || extra.is_some_and(|k| self.ignored.contains(&k))
        {
            return None;
        }
        self.ignored.insert(target);
        Some(vec![Edit {
            begin: b,
            end: e,
            replacement: text,
            replacement_json: None,
        }])
    }

    fn removable(&self, node: &Node<'pr>) -> bool {
        let mut path: Vec<&Node<'_>> = self.stack.to_vec();
        path.push(node);
        removable(&path)
    }

    fn on_and_or(&mut self, node: &Node<'pr>, lhs: Node<'pr>, rhs: Node<'pr>, want: Lit) {
        if self.lit(&lhs) != Some(want) {
            return;
        }
        let k = key(node);
        let r = range(node);
        self.add(range(&lhs), |w| {
            if void_value(&rhs) {
                return None;
            }
            let t = w.bytes(range(&rhs));
            w.replace(k, None, r, t)
        });
    }

    fn on_if(&mut self, node: &Node<'pr>) {
        let src: &[u8] = &self.file.source.raw;
        let (cond, unless, if_branch, else_branch, elsif, has_else, ternary);
        if let Some(n) = node.as_if_node() {
            cond = n.predicate();
            unless = false;
            if_branch = n.statements();
            elsif = is_elsif(&n);
            ternary = n.if_keyword_loc().is_none();
            has_else = n.subsequent().is_some();
            else_branch = n.subsequent().and_then(|s| match s.as_if_node() {
                Some(i) => Some((elsif_range(&i, src, self.fold), true)),
                None => s
                    .as_else_node()
                    .and_then(|e| e.statements())
                    .map(|st| (range(&st.as_node()), false)),
            });
        } else {
            let n = node.as_unless_node().unwrap();
            cond = n.predicate();
            unless = true;
            if_branch = n.statements();
            elsif = false;
            ternary = false;
            has_else = n.else_clause().is_some();
            else_branch = n
                .else_clause()
                .and_then(|e| e.statements())
                .map(|st| (range(&st.as_node()), false));
        }
        let Some(l) = self.lit(&cond) else { return };
        let result = if unless {
            l == Lit::Falsey
        } else {
            l == Lit::Truthy
        };
        let surviving = if result {
            if_branch.is_some()
        } else {
            else_branch.is_some()
        };
        if !surviving && (elsif || has_else) {
            return;
        }
        let new = if elsif && result {
            let r = self.range_with_comments(if_branch.as_ref().unwrap(), &cond);
            self.wrap("else\n  ", r, "")
        } else if elsif {
            self.wrap("else\n  ", else_branch.unwrap().0, "")
        } else if let (Some(b), true) = (&if_branch, result) {
            self.bytes(range(&b.as_node()))
        } else if let Some((r, true)) = else_branch {
            let mut t = sub(&self.bytes(r), b"elsif", b"if");
            t.extend_from_slice(b"\nend");
            t
        } else if has_else || ternary {
            else_branch.map_or(Vec::new(), |(r, _)| self.bytes(r))
        } else if self.removable(node) {
            Vec::new()
        } else {
            b"nil".to_vec()
        };
        let k = key(node);
        let r = parser_range(node, src, self.fold);
        self.add(range(&cond), |w| w.replace(k, None, r, new));
    }

    fn on_while(&mut self, node: &Node<'pr>) {
        let (cond, post, until, body) = match node.as_while_node() {
            Some(n) => (n.predicate(), n.is_begin_modifier(), false, n.statements()),
            None => {
                let n = node.as_until_node().unwrap();
                (n.predicate(), n.is_begin_modifier(), true, n.statements())
            }
        };
        let keep = if until { "false" } else { "true" };
        let cr = range(&cond);
        if self.text(cr) == keep {
            return;
        }
        let Some(l) = self.lit(&cond) else { return };
        let k = key(node);
        let r = range(node);
        if (l == Lit::Truthy) != until {
            // The loop runs forever: `true`/`false` as the condition.
            let ck = key(&cond);
            self.add(cr, |w| {
                if post {
                    let t = sub(&w.bytes(r), &w.bytes(cr), keep.as_bytes());
                    w.replace(k, None, r, t)
                } else {
                    w.replace(ck, Some(k), cr, keep.as_bytes().to_vec())
                }
            });
        } else if post {
            // The body runs once.
            let kwbegin = body
                .and_then(|s| s.body().iter().next())
                .and_then(|b| b.as_begin_node());
            self.add(cr, |w| {
                let b = kwbegin?;
                let mut o = Orphans::default();
                o.visit(&b.as_node());
                if o.found {
                    return None;
                }
                let t: Vec<Vec<u8>> = kwbegin_child_ranges(&b, &w.file.source.raw, w.fold)
                    .into_iter()
                    .map(|x| w.bytes(x))
                    .collect();
                w.replace(k, None, r, t.join(&b'\n'))
            });
        } else {
            let t = if self.removable(node) { "" } else { "nil" };
            self.add(cr, |w| w.replace(k, None, r, t.as_bytes().to_vec()));
        }
    }

    /// `range_with_comments(node.if_branch)`.
    fn range_with_comments(&self, body: &StatementsNode<'_>, cond: &Node<'_>) -> (usize, usize) {
        let stmts: Vec<Node<'_>> = body.body().iter().collect();
        let r = range(&body.as_node());
        if stmts.len() != 1 {
            return r;
        }
        let index = self.file.source.line_index();
        let cond_end = range(cond).1;
        let cond_line = index.line_of(cond_end);
        let (mut b, mut e) = r;
        if let Some(c) = self
            .comments
            .iter()
            .find(|c| c.0 >= cond_end && index.line_of(c.0) > cond_line && c.1 <= r.0)
        {
            b = c.0;
        }
        let last = index.line_of(r.1);
        if let Some(c) = self
            .comments
            .iter()
            .find(|c| c.0 >= r.1 && index.line_of(c.0) == last)
        {
            let mut d = EndsOnLine {
                index,
                line: last,
                depth: 0,
                found: false,
            };
            d.visit(&stmts[0]);
            // The condition is visited first: ending on that line, it takes
            // the comment.
            if !d.found && cond_line != last {
                e = c.1;
            }
        }
        (b, e)
    }

    fn on_case(&mut self, node: &Node<'pr>) {
        let n = node.as_case_node().unwrap();
        if let Some(cond) = n.predicate() {
            if self.lit(&cond).is_some() {
                self.check_case(&cond);
            }
            return;
        }
        for w in &n.conditions() {
            let Some(w) = w.as_when_node() else { continue };
            let conds: Vec<Node<'_>> = w.conditions().iter().collect();
            if conds.iter().all(|c| self.lit(c).is_some()) {
                let (Some(first), Some(last)) = (conds.first(), conds.last()) else {
                    continue;
                };
                let r = (range(first).0, range(last).1);
                self.add(r, |_| None);
            }
        }
    }

    fn on_case_match(&mut self, node: &Node<'pr>) {
        let mut m = MatchVar::default();
        m.visit(node);
        if m.found {
            return;
        }
        if let Some(cond) = node.as_case_match_node().unwrap().predicate() {
            self.check_case(&cond);
        }
    }

    fn check_case(&mut self, cond: &Node<'pr>) {
        if cond.as_array_node().is_some() && !self.primitive_array(cond) || self.is_dstr(cond) {
            return;
        }
        self.handle_node(cond, false);
    }

    fn handle_node(&mut self, n: &Node<'pr>, parent_and: bool) {
        if self.lit(n).is_some() {
            if !parent_and {
                self.add(range(n), |_| None);
            }
        } else {
            self.check_node(n);
        }
    }

    fn check_node(&mut self, n: &Node<'pr>) {
        if let Some(recv) = prefix_bang(n) {
            self.handle_node(&recv, false);
        } else if let Some(a) = n.as_and_node() {
            self.handle_node(&a.left(), true);
            self.handle_node(&a.right(), true);
        } else if let Some(o) = n.as_or_node() {
            self.handle_node(&o.left(), false);
            self.handle_node(&o.right(), false);
        } else if let Some([only]) = n
            .as_parentheses_node()
            .and_then(|_| begin_children(n))
            .as_deref()
        {
            self.handle_node(only, false);
        }
    }

    fn on_send(&mut self, c: &CallNode<'pr>) {
        if c.name().as_slice() != b"!" || c.is_safe_navigation() {
            return;
        }
        let Some(cond) = c.receiver() else { return };
        if self.lit(&cond).is_some() {
            self.add(range(&cond), |_| None);
        } else {
            self.check_node(&cond);
        }
    }
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn enter(&mut self, node: &Node<'pr>) {
        match node {
            Node::AndNode { .. } => {
                let n = node.as_and_node().unwrap();
                self.on_and_or(node, n.left(), n.right(), Lit::Truthy);
            }
            Node::OrNode { .. } => {
                let n = node.as_or_node().unwrap();
                self.on_and_or(node, n.left(), n.right(), Lit::Falsey);
            }
            // A guard (`in pattern if cond`) is Parser's `if_guard` /
            // `unless_guard`, which `on_if` never sees.
            Node::IfNode { .. } | Node::UnlessNode { .. }
                if !self.stack.last().is_some_and(|p| {
                    p.as_in_node()
                        .is_some_and(|i| i.pattern().location().start() == node.location().start())
                }) =>
            {
                self.on_if(node)
            }
            Node::WhileNode { .. } | Node::UntilNode { .. } => self.on_while(node),
            Node::CaseNode { .. } => self.on_case(node),
            Node::CaseMatchNode { .. } => self.on_case_match(node),
            Node::CallNode { .. } => self.on_send(&node.as_call_node().unwrap()),
            _ => {}
        }
    }
}
