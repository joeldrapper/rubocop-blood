//! `Style/TernaryParentheses`, matched directly on Prism's AST.
//!
//! Parser shapes this relies on:
//!
//! * A ternary is an `IfNode` without `if_keyword_loc`; its condition is
//!   `predicate`. A parenthesized condition is a Parser `begin` (Prism
//!   `ParenthesesNode`), whose children are the body's statements.
//! * `equals_asgn?`: `lvasgn ivasgn cvasgn gvasgn casgn masgn` (Prism's
//!   `*WriteNode`s and `MultiWriteNode`); `setter_method?` is a call with
//!   `loc.operator` (Prism `equal_loc`).
//! * A call with a literal block is a Parser `block`, not a `call`.
//!
//! The parenthesized correction is gated by `ReparsedEquivalence`: upstream
//! applies the correction, reparses the innermost `def`/`class`/`module`/
//! `sclass` holding the condition (or the whole file) and compares the
//! trees with single-child `begin`s collapsed. The port does the same with
//! Prism: [`fingerprint`] flattens a tree to node kinds plus each node's own
//! source text (whitespace and parentheses dropped, since Parser's tree
//! records neither), with single-statement `ParenthesesNode`s transparent.
//! Upstream's fragment cut is off by one character per CRLF in the file
//! (the corrected buffer has LF endings, the delta is taken against the raw
//! source); that truncation is reproduced.

use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, ParenthesesNode, Visit};
use std::hash::{Hash, Hasher};

pub const COP_NAME: &str = "Style/TernaryParentheses";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&TernaryParentheses),
    notes: "0 diffs incl. -a/-A: spec corpus (86 offenses, 6 groups), default+src corpus, all 3 styles and AllowSafeAssignment false on rails/discourse/mastodon; ReparsedEquivalence gate via Prism reparse (CRLF fragment truncation reproduced)",
};

pub struct TernaryParentheses;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Parens,
    NoParens,
    ParensWhenComplex,
}

struct Configured {
    style: Style,
    allow_safe_assignment: bool,
    ruby30: bool,
}

impl super::NativeCop for TernaryParentheses {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.str("EnforcedStyle") {
            Some("require_parentheses") => Style::Parens,
            Some("require_no_parentheses") => Style::NoParens,
            Some("require_parentheses_when_complex") => Style::ParensWhenComplex,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let allow_safe_assignment = cop_config
            .get("AllowSafeAssignment")
            .is_some_and(|v| v.truthy());
        Ok(Box::new(Configured {
            style,
            allow_safe_assignment,
            ruby30: config.target_ruby_version() >= 3.0,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let root = file.parse.node();
        let mut v = Checker {
            cop: self,
            file,
            src: &file.source.raw,
            scopes: vec![],
            program: None,
            offenses: vec![],
        };
        v.visit(&root);
        v.offenses
    }
}

struct Checker<'a, 'f, 'pr> {
    cop: &'a Configured,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    /// Enclosing `def`/`defs`/`class`/`module`/`sclass` nodes (reparse scopes).
    scopes: Vec<Node<'pr>>,
    /// The whole file's fingerprint, once computed.
    program: Option<Vec<Entry>>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// A Parser `begin`'s children: the parenthesized statements.
fn begin_children<'pr>(p: &ParenthesesNode<'pr>) -> Vec<Node<'pr>> {
    match p.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    }
}

/// A call that is a Parser `send`/`csend` (no literal block).
fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    node.as_call_node()
        .filter(|c| c.block().is_none_or(|b| b.as_block_node().is_none()))
}

const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

fn is_match_pattern(node: &Node<'_>, ruby30: bool) -> bool {
    // Target 3.0+: `in` is `match_pattern_p`, `=>` is `match_pattern`.
    // Ruby 2.7's Parser gives `match_pattern` for `in`.
    node.as_match_predicate_node().is_some() || (!ruby30 && node.as_match_required_node().is_some())
}

/// `safe_assignment?`: `(begin {equals_asgn? #setter_method?})`.
fn safe_assignment(cond: &Node<'_>) -> bool {
    let Some(p) = cond.as_parentheses_node() else {
        return false;
    };
    let kids = begin_children(&p);
    if kids.len() != 1 {
        return false;
    }
    let k = &kids[0];
    k.as_local_variable_write_node().is_some()
        || k.as_instance_variable_write_node().is_some()
        || k.as_class_variable_write_node().is_some()
        || k.as_global_variable_write_node().is_some()
        || k.as_constant_write_node().is_some()
        || k.as_constant_path_write_node().is_some()
        || k.as_multi_write_node().is_some()
        || as_send(k).is_some_and(|c| c.equal_loc().is_some())
}

fn complex_condition(cond: &Node<'_>) -> bool {
    if let Some(p) = cond.as_parentheses_node() {
        begin_children(&p).iter().any(complex_condition)
    } else {
        !non_complex_expression(cond)
    }
}

fn non_complex_expression(node: &Node<'_>) -> bool {
    if node.as_local_variable_read_node().is_some()
        || node.as_it_local_variable_read_node().is_some()
        || node.as_instance_variable_read_node().is_some()
        || node.as_class_variable_read_node().is_some()
        || node.as_global_variable_read_node().is_some()
        || node.as_constant_read_node().is_some()
        || node.as_constant_path_node().is_some()
        || node.as_defined_node().is_some()
        || node.as_yield_node().is_some()
    {
        return true;
    }
    match as_send(node) {
        Some(c) => {
            let name = c.name().as_slice();
            !OPERATOR_METHODS.contains(&name) || name == b"[]"
        }
        None => false,
    }
}

/// `below_ternary_precedence?`: English `or`/`and`, prefix `not`.
fn below_ternary_precedence(child: &Node<'_>) -> bool {
    if let Some(o) = child.as_or_node() {
        return o.operator_loc().as_slice() == b"or";
    }
    if let Some(a) = child.as_and_node() {
        return a.operator_loc().as_slice() == b"and";
    }
    if let Some(c) = as_send(child) {
        let csend = c.call_operator_loc().is_some_and(|l| l.as_slice() == b"&.");
        return !csend
            && c.name().as_slice() == b"!"
            && c.message_loc().is_some_and(|m| m.as_slice() == b"not");
    }
    false
}

impl<'pr> Checker<'_, '_, 'pr> {
    fn style(&self) -> Style {
        self.cop.style
    }

    fn on_ternary(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let cond = node.predicate();
        let (cb, ce) = range(&cond);
        // `only_closing_parenthesis_is_last_line?`
        let text = &self.src[cb..ce];
        let last_line = text.split(|&b| b == b'\n').rev().find(|l| !l.is_empty());
        if last_line == Some(b")") {
            return;
        }
        if self.parenthesized_one_line_pattern_matching(&cond) {
            return;
        }
        if !self.offense(&cond) {
            return;
        }
        let parens = cond.as_parentheses_node().is_some();
        let message = if self.style() == Style::ParensWhenComplex {
            let command = if parens { "Only use" } else { "Use" };
            format!("{command} parentheses for ternary expressions with complex conditions.")
        } else {
            let command = if self.style() == Style::Parens {
                "Use"
            } else {
                "Omit"
            };
            format!("{command} parentheses for ternary conditions.")
        };
        let corrector = self.autocorrect(&cond);
        let loc = node.location();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: loc.start() as usize,
            end: loc.end() as usize,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }

    /// `condition_as_parenthesized_one_line_pattern_matching?`: a condition
    /// with `loc.begin == '('` whose first child is a one-line pattern match.
    fn parenthesized_one_line_pattern_matching(&self, cond: &Node<'pr>) -> bool {
        let ruby30 = self.cop.ruby30;
        let first: Option<Node<'pr>> = if let Some(p) = cond.as_parentheses_node() {
            begin_children(&p).into_iter().next()
        } else if let Some(d) = cond.as_defined_node() {
            d.lparen_loc().map(|_| d.value())
        } else if let Some(s) = cond.as_super_node() {
            s.lparen_loc()
                .and_then(|_| s.arguments())
                .and_then(|a| a.arguments().iter().next())
        } else if let Some(y) = cond.as_yield_node() {
            y.lparen_loc()
                .and_then(|_| y.arguments())
                .and_then(|a| a.arguments().iter().next())
        } else {
            None
        };
        first.is_some_and(|f| is_match_pattern(&f, ruby30))
    }

    fn offense(&self, cond: &Node<'pr>) -> bool {
        let paren = cond.as_parentheses_node();
        // `parenthesized_modifier_condition?`
        if let Some(p) = &paren
            && let Some(first) = begin_children(p).into_iter().next()
        {
            let modifier = first
                .as_if_node()
                .is_some_and(|i| i.if_keyword_loc().is_some() && i.end_keyword_loc().is_none())
                || first
                    .as_unless_node()
                    .is_some_and(|u| u.end_keyword_loc().is_none());
            if modifier {
                return false;
            }
        }
        if safe_assignment(cond) {
            return !self.cop.allow_safe_assignment;
        }
        let parens = paren.is_some();
        match self.style() {
            Style::ParensWhenComplex => {
                if complex_condition(cond) {
                    !parens
                } else {
                    parens
                }
            }
            Style::Parens => !parens,
            Style::NoParens => parens,
        }
    }

    fn autocorrect(&mut self, cond: &Node<'pr>) -> Option<Corrector> {
        let len = self.src.len();
        let mut c = Corrector::new(len);
        if let Some(p) = cond.as_parentheses_node() {
            if safe_assignment(cond)
                || begin_children(&p).iter().any(below_ternary_precedence)
                || !self.verified_by_reparse(&p)
            {
                return None;
            }
            self.correct_parenthesized(&mut c, &p).ok()?;
        } else {
            let (b, e) = range(cond);
            c.wrap(b, e, "(", ")").ok()?;
        }
        (!c.is_empty()).then_some(c)
    }

    fn correct_parenthesized(
        &self,
        c: &mut Corrector,
        p: &ParenthesesNode<'pr>,
    ) -> Result<(), CorrectorError> {
        let open = p.opening_loc();
        let close = p.closing_loc();
        let (ob, oe) = (open.start() as usize, open.end() as usize);
        let (clb, cle) = (close.start() as usize, close.end() as usize);
        c.remove(ob, oe)?;
        c.remove(clb, cle)?;
        if !self.whitespace_after(p.location().end() as usize) {
            c.insert_after(clb, cle, " ")?;
        }
        if let Some(last) = begin_children(p).pop()
            && let Some((sel_end, first_begin, last_end)) = node_args_need_parens(&last)
        {
            c.replace(sel_end, first_begin, "(")?;
            c.insert_after(last_end, last_end, ")")?;
        }
        Ok(())
    }

    /// `processed_source.last_token_of(node).space_after?`.
    fn whitespace_after(&self, end: usize) -> bool {
        let tokens = self.file.tokens();
        match tokens.last_index_of(end) {
            Some(i) => tokens.space_after(tokens.sorted_at(i)),
            None => false,
        }
    }

    /// `verified_by_reparse([condition])` (`oversized: :report`).
    fn verified_by_reparse(&mut self, p: &ParenthesesNode<'pr>) -> bool {
        let src = self.src;
        let scope = self.scopes.last().map(range);
        let too_large = match scope {
            Some((b, e)) => chars(&src[b..e]) - crlfs(&src[b..e]) > MAX_FRAGMENT,
            None => chars(src) > MAX_FRAGMENT,
        };
        if too_large {
            return true;
        }
        let mut c = Corrector::new(src.len());
        if self.correct_parenthesized(&mut c, p).is_err() {
            return false;
        }
        let corrected = c.rewrite(src);
        let delta = corrected.len() as isize - src.len() as isize;
        match scope {
            Some((b, e)) => {
                let end = (e as isize + delta).max(b as isize) as usize;
                let mut frag = corrected[b..end.min(corrected.len())].to_vec();
                let n = crlfs(src);
                if n > 0 {
                    frag = lf_normalize(&frag);
                    truncate_chars(&mut frag, n);
                }
                let parse = ruby_prism::parse(&frag);
                if parse.errors().next().is_some() {
                    return false;
                }
                let program = parse.node();
                let Some(program) = program.as_program_node() else {
                    return false;
                };
                let stmts: Vec<Node<'_>> = program.statements().body().iter().collect();
                if stmts.len() != 1 {
                    return false;
                }
                let original = fingerprint(src, self.scopes.last().unwrap());
                fingerprint(&frag, &stmts[0]) == original
            }
            None => {
                let parse = ruby_prism::parse(&corrected);
                if parse.errors().next().is_some() {
                    return false;
                }
                let rewritten = fingerprint(&corrected, &parse.node());
                if self.program.is_none() {
                    self.program = Some(fingerprint(src, &self.file.parse.node()));
                }
                self.program.as_ref() == Some(&rewritten)
            }
        }
    }
}

/// `node_args_need_parens?` for the condition's last child: the ranges
/// `parenthesize_condition_arguments` edits (selector end, first argument
/// begin, last argument end).
fn node_args_need_parens(node: &Node<'_>) -> Option<(usize, usize, usize)> {
    if let Some(d) = node.as_defined_node() {
        if d.rparen_loc().is_some_and(|l| l.as_slice() == b")") {
            return None;
        }
        let (vb, ve) = range(&d.value());
        return Some((d.keyword_loc().end() as usize, vb, ve));
    }
    let c = as_send(node)?;
    let mut args: Vec<(usize, usize)> = c
        .arguments()
        .map(|a| a.arguments().iter().map(|n| range(&n)).collect())
        .unwrap_or_default();
    if let Some(b) = c.block() {
        args.push(range(&b));
    }
    if args.is_empty() {
        return None;
    }
    let parenthesized = c.closing_loc().is_some_and(|l| l.as_slice() == b")");
    if parenthesized {
        return None;
    }
    let op = c.call_operator_loc().map(|l| l.as_slice());
    let dot = op == Some(b".");
    let safe_nav = op == Some(b"&.");
    let letter = c
        .name()
        .as_slice()
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic());
    if !(dot || safe_nav || letter) {
        return None;
    }
    // Upstream would raise on a call without a selector; no such call has
    // unparenthesized arguments.
    let sel_end = c.message_loc()?.end() as usize;
    Some((sel_end, args[0].0, args[args.len() - 1].1))
}

/// `ReparsedEquivalence::MAX_VERIFICATION_FRAGMENT_SIZE`, in characters.
const MAX_FRAGMENT: usize = 64 * 1024;

fn chars(s: &[u8]) -> usize {
    s.iter().filter(|&&b| b & 0xC0 != 0x80).count()
}

fn crlfs(s: &[u8]) -> usize {
    s.windows(2).filter(|w| w == b"\r\n").count()
}

fn lf_normalize(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    for (i, &b) in s.iter().enumerate() {
        if b == b'\r' && s.get(i + 1) == Some(&b'\n') {
            continue;
        }
        out.push(b);
    }
    out
}

/// Drops the last `n` characters.
fn truncate_chars(s: &mut Vec<u8>, n: usize) {
    for _ in 0..n {
        if s.is_empty() {
            return;
        }
        let mut i = s.len() - 1;
        while i > 0 && s[i] & 0xC0 == 0x80 {
            i -= 1;
        }
        s.truncate(i);
    }
}

/// One node of a [`fingerprint`]: its kind, own text and child count.
#[derive(Debug, PartialEq, Eq)]
struct Entry {
    kind: u64,
    text: Vec<u8>,
    children: u32,
}

/// A tree's structure in preorder, comparable across parses: each node's
/// kind, the source text not covered by its children (whitespace and
/// parentheses dropped) and its number of children. A `ParenthesesNode`
/// holding exactly one statement is transparent, as `normalize_reparsed_ast`
/// collapses a one-child `begin`.
fn fingerprint(src: &[u8], node: &Node<'_>) -> Vec<Entry> {
    let mut fp = Fingerprint {
        src,
        out: vec![],
        stack: vec![],
        skip_statements: false,
    };
    fp.visit(node);
    fp.out
}

struct Frame {
    idx: usize,
    begin: usize,
    end: usize,
    kids: Vec<(usize, usize)>,
}

struct Fingerprint<'s> {
    src: &'s [u8],
    out: Vec<Entry>,
    stack: Vec<Option<Frame>>,
    skip_statements: bool,
}

impl Fingerprint<'_> {
    fn enter(&mut self, node: Node<'_>) {
        let skip = std::mem::take(&mut self.skip_statements);
        let transparent = if skip && node.as_statements_node().is_some() {
            true
        } else if let Some(p) = node.as_parentheses_node()
            && let Some(body) = p.body()
            && let Some(s) = body.as_statements_node()
            && s.body().len() == 1
        {
            self.skip_statements = true;
            true
        } else {
            false
        };
        if transparent {
            self.stack.push(None);
            return;
        }
        let (begin, end) = range(&node);
        if let Some(parent) = self.stack.iter_mut().rev().find_map(|f| f.as_mut()) {
            parent.kids.push((begin, end));
            self.out[parent.idx].children += 1;
        }
        let mut h = std::hash::DefaultHasher::new();
        std::mem::discriminant(&node).hash(&mut h);
        self.out.push(Entry {
            kind: h.finish(),
            text: vec![],
            children: 0,
        });
        self.stack.push(Some(Frame {
            idx: self.out.len() - 1,
            begin,
            end,
            kids: vec![],
        }));
    }

    fn leave(&mut self) {
        let Some(Some(mut f)) = self.stack.pop() else {
            return;
        };
        f.kids.sort_unstable();
        let mut text = vec![];
        let mut pos = f.begin;
        let mut push = |from: usize, to: usize| {
            text.extend(self.src[from..to].iter().filter(|b| {
                !matches!(b, b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c | b'(' | b')')
            }));
        };
        for (kb, ke) in f.kids {
            let kb = kb.clamp(pos, f.end);
            if kb > pos {
                push(pos, kb);
            }
            pos = pos.max(ke.min(f.end));
        }
        if f.end > pos {
            push(pos, f.end);
        }
        self.out[f.idx].text = text;
    }
}

impl<'pr> Visit<'pr> for Fingerprint<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }
    fn visit_branch_node_leave(&mut self) {
        self.leave();
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }
    fn visit_leaf_node_leave(&mut self) {
        self.leave();
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_, 'pr> {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        if node.if_keyword_loc().is_none() {
            self.on_ternary(node);
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.scopes.push(node.as_node());
        ruby_prism::visit_def_node(self, node);
        self.scopes.pop();
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.scopes.push(node.as_node());
        ruby_prism::visit_class_node(self, node);
        self.scopes.pop();
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.scopes.push(node.as_node());
        ruby_prism::visit_module_node(self, node);
        self.scopes.pop();
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.scopes.push(node.as_node());
        ruby_prism::visit_singleton_class_node(self, node);
        self.scopes.pop();
    }
}
