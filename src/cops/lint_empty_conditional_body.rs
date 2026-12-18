//! `Lint/EmptyConditionalBody`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` for every Parser `if` node and
//! flags one whose `body` (the swap-aware `if_branch`) is nil, unless
//! `loc.begin` and `loc.end` share a line or `AllowComments` finds a comment
//! (and no `# rubocop:disable` of the cop) in `CommentsHelp`'s line range.
//! Ternaries and modifier forms always have a body. Parser-vs-Prism mapping:
//!
//! * The Parser `if` nodes are Prism's `IfNode`s with an `if`/`elsif`
//!   keyword at their start and `UnlessNode`s with `unless` there; the body
//!   is the node's `statements` (nil when absent or empty).
//! * `loc.begin` is the `then` token, or the `;` ending the condition.
//!   Under `parser_whitequark` that is a `then` after the condition (Prism
//!   hands an `elsif` without one a stale earlier `then`), else a `;` after
//!   blanks and line continuations. Under `parser_prism` the translation
//!   takes `then_keyword_loc` as is (stale or not), else `\A\s*;` up to the
//!   body. An `elsif` has no `loc.end` (`same_line?` is false).
//! * An `elsif`'s expression is `condition_map`'s join of the keyword with
//!   its else part, body, `loc.begin` or condition; only a stale `then` (or
//!   a nested `elsif` that starts at one) can move its start before the
//!   keyword.
//! * `find_end_line`: the `else`/`elsif` keyword's line; for an `elsif`
//!   without one, the chain head's `end`; for an `if` whose Parser parent
//!   ends in `)` (a parenthesized `begin`, a call/`super`/`yield`/`defined?`
//!   with parentheses, holding it as receiver or argument), that `)`;
//!   else the node's last line.
//! * The correction (only for an `if`/`unless` with a non-empty plain
//!   `else`) replaces `else` with the inverse keyword and the condition's
//!   source, and removes the empty branch as upstream does. `parent` is nil
//!   for the program's only statement; an `if`-type parent is the
//!   conditional whose predicate, sole then-statement or sole else-statement
//!   the node is; its `if_branch` is its sole then-statement (a `begin` for
//!   two or more).

use super::nodes::Kind;
use super::util::{line0, offense};
use crate::config::value::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{IfNode, Location, Node, StatementsNode, UnlessNode};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Lint/EmptyConditionalBody";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyConditionalBody),
    notes: "0 diffs: spec corpus, 5 repos own+default config, AllowComments: false, \
            parser_prism/Ruby 3.4, edge cases (elsif chains, then/;, parens, &., numblock/itblock, \
            heredocs, CRLF, multibyte, disable directives), autocorrect -a/-A on rails/mastodon/\
            discourse and the rubocop specs; a `ParserEngine` other than \
            `parser_whitequark`/`parser_prism` goes to the bridge",
};

pub struct EmptyConditionalBody;

struct Settings {
    allow_comments: bool,
}

impl super::NativeCop for EmptyConditionalBody {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let engine = config.parser_engine();
        if engine != "parser_prism" && engine != "parser_whitequark" {
            return Err("unsupported ParserEngine".into());
        }
        Ok(Box::new(Settings {
            allow_comments: cop_config.get("AllowComments").is_some_and(Value::truthy),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            src: &file.source.raw,
            allow_comments: self.allow_comments,
            prism: file.config.parser_engine() == "parser_prism",
            comment_lines: file
                .parse
                .comments()
                .map(|c| line0(file.source, c.location().start() as usize))
                .collect(),
            parents: HashMap::new(),
            head_end: HashMap::new(),
            seen: HashSet::new(),
            out: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::ProgramNode,
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::ParenthesesNode,
            Kind::CallNode,
            Kind::SuperNode,
            Kind::YieldNode,
            Kind::DefinedNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_program_node() {
                w.enter_program_node(&n);
            } else if let Some(n) = node.as_if_node() {
                w.enter_if_node(&n);
            } else if let Some(n) = node.as_unless_node() {
                w.enter_unless_node(&n);
            } else if let Some(n) = node.as_parentheses_node() {
                w.enter_parentheses_node(&n);
            } else if let Some(n) = node.as_call_node() {
                w.enter_call_node(&n);
            } else if let Some(n) = node.as_super_node() {
                w.enter_super_node(&n);
            } else if let Some(n) = node.as_yield_node() {
                w.enter_yield_node(&n);
            } else if let Some(n) = node.as_defined_node() {
                w.enter_defined_node(&n);
            }
        }
        w.out
    }
}

/// A Parser `if` node's `if_branch`, as `empty_if_branch?` reads it.
#[derive(Clone, Copy)]
enum Branch {
    Nil,
    /// An `if` node without a body.
    EmptyIf,
    Other,
}

/// A conditional's Parser parent.
#[derive(Clone, Copy)]
enum Parent {
    /// None: the program's only statement.
    Root,
    /// An `if` node, with its `if_branch`.
    If(Branch),
    /// A node whose `loc.end` is a `)` (starting at the given byte).
    Paren(usize),
    Other,
}

fn is_conditional(n: &Node<'_>) -> bool {
    n.as_if_node().is_some() || n.as_unless_node().is_some()
}

fn key(n: &Node<'_>) -> (usize, usize) {
    (n.location().start() as usize, n.location().end() as usize)
}

fn stmts<'pr>(s: Option<StatementsNode<'pr>>) -> Vec<Node<'pr>> {
    s.map(|s| s.body().iter().collect()).unwrap_or_default()
}

fn branch(body: &[Node<'_>]) -> Branch {
    match body {
        [] => Branch::Nil,
        [one] => {
            let empty = if let Some(i) = one.as_if_node() {
                stmts(i.statements()).is_empty()
            } else if let Some(u) = one.as_unless_node() {
                stmts(u.statements()).is_empty()
            } else {
                false
            };
            if empty {
                Branch::EmptyIf
            } else {
                Branch::Other
            }
        }
        _ => Branch::Other,
    }
}

/// The parts of a Parser `if` node (not a ternary or modifier) the cop reads.
struct Cond<'pr> {
    kw: Location<'pr>,
    keyword: &'static str,
    predicate: Node<'pr>,
    then_loc: Option<Location<'pr>>,
    body: Vec<Node<'pr>>,
    /// `loc.else`: the `else` or `elsif` keyword.
    else_kw: Option<Location<'pr>>,
    /// The body of a plain `else`.
    else_body: Vec<Node<'pr>>,
    elsif: Option<IfNode<'pr>>,
    /// Start of Prism's `statements`, `subsequent` or `end` (the limit of
    /// the translation's `;` search).
    limit: usize,
    end_kw: Option<Location<'pr>>,
    loc: (usize, usize),
}

impl<'pr> Cond<'pr> {
    fn of_if(node: &IfNode<'pr>) -> Option<Cond<'pr>> {
        let kw = node.if_keyword_loc()?;
        if kw.start() != node.location().start() {
            return None;
        }
        let keyword = if kw.as_slice() == b"elsif" {
            "elsif"
        } else {
            "if"
        };
        let (else_kw, else_body, elsif) = match node.subsequent() {
            Some(sub) => match sub.as_else_node() {
                Some(e) => (Some(e.else_keyword_loc()), stmts(e.statements()), None),
                None => {
                    let e = sub.as_if_node()?;
                    (e.if_keyword_loc(), vec![], Some(e))
                }
            },
            None => (None, vec![], None),
        };
        let limit = node
            .statements()
            .map(|s| s.location().start())
            .or_else(|| node.subsequent().map(|s| s.location().start()))
            .or_else(|| node.end_keyword_loc().map(|l| l.start()))
            .unwrap_or(node.location().end()) as usize;
        Some(Cond {
            kw,
            keyword,
            predicate: node.predicate(),
            then_loc: node.then_keyword_loc(),
            body: stmts(node.statements()),
            else_kw,
            else_body,
            elsif,
            limit,
            end_kw: node.end_keyword_loc(),
            loc: (
                node.location().start() as usize,
                node.location().end() as usize,
            ),
        })
    }

    fn of_unless(node: &UnlessNode<'pr>) -> Option<Cond<'pr>> {
        let kw = node.unless_keyword_loc();
        if kw.start() != node.location().start() {
            return None;
        }
        let (else_kw, else_body) = match node.else_clause() {
            Some(e) => (Some(e.else_keyword_loc()), stmts(e.statements())),
            None => (None, vec![]),
        };
        let limit = node
            .statements()
            .map(|s| s.location().start())
            .or_else(|| node.else_clause().map(|s| s.location().start()))
            .or_else(|| node.end_keyword_loc().map(|l| l.start()))
            .unwrap_or(node.location().end()) as usize;
        Some(Cond {
            kw,
            keyword: "unless",
            predicate: node.predicate(),
            then_loc: node.then_keyword_loc(),
            body: stmts(node.statements()),
            else_kw,
            else_body,
            elsif: None,
            limit,
            end_kw: node.end_keyword_loc(),
            loc: (
                node.location().start() as usize,
                node.location().end() as usize,
            ),
        })
    }

    fn pred(&self) -> (usize, usize) {
        key(&self.predicate)
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    allow_comments: bool,
    prism: bool,
    /// 0-based first line of every comment (`comment_index`).
    comment_lines: HashSet<usize>,
    parents: HashMap<(usize, usize), Parent>,
    /// `elsif` keyword start => its chain head's `end` keyword start.
    head_end: HashMap<usize, usize>,
    seen: HashSet<(usize, usize)>,
    out: Vec<Offense>,
}

impl Walker<'_, '_> {
    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    fn set_parent(&mut self, n: &Node<'_>, p: Parent) {
        if is_conditional(n) {
            self.parents.insert(key(n), p);
        }
    }

    /// Records the conditional `pred`/`then`/`else` children's parent.
    fn record_if_children(&mut self, pred: &Node<'_>, body: &[Node<'_>], else_body: &[Node<'_>]) {
        let p = Parent::If(branch(body));
        self.set_parent(pred, p);
        for b in [body, else_body] {
            if let [one] = b {
                self.set_parent(one, p);
            }
        }
    }

    fn record_paren_args(&mut self, args: Option<ruby_prism::ArgumentsNode<'_>>, close: usize) {
        if let Some(a) = args {
            for n in a.arguments().iter() {
                self.set_parent(&n, Parent::Paren(close));
            }
        }
    }

    /// `loc.begin`: the `then` or `;` token.
    fn parser_begin(&self, c: &Cond<'_>) -> Option<(usize, usize)> {
        let pred_end = c.pred().1;
        if let Some(t) = &c.then_loc
            && (self.prism || t.start() as usize >= pred_end)
        {
            return Some((t.start() as usize, t.end() as usize));
        }
        let mut i = pred_end;
        if self.prism {
            // `srange_semicolon`: `\A\s*;` before the body.
            while i < c.limit && super::util::is_space(self.src[i]) {
                i += 1;
            }
        } else {
            loop {
                match self.src.get(i) {
                    Some(b' ' | b'\t' | b'\x0b' | b'\x0c' | b'\r') => i += 1,
                    Some(b'\\') if self.src.get(i + 1) == Some(&b'\n') => i += 2,
                    Some(b'\\') if self.src[i + 1..].starts_with(b"\r\n") => i += 3,
                    _ => break,
                }
            }
        }
        (i < c.limit && self.src.get(i) == Some(&b';')).then_some((i, i + 1))
    }

    /// Start of an `elsif`'s Parser expression (`condition_map`'s join).
    fn elsif_begin(&self, c: &Cond<'_>) -> usize {
        let kw = c.kw.start() as usize;
        let end_l = if let Some(e) = &c.elsif {
            Cond::of_if(e).map_or(kw, |ec| self.elsif_begin(&ec))
        } else if c.else_kw.is_some() || !c.body.is_empty() {
            kw
        } else {
            self.parser_begin(c).map_or(c.pred().0, |b| b.0)
        };
        kw.min(end_l)
    }

    fn on_if(&mut self, c: &Cond<'_>) {
        if !c.body.is_empty() {
            return;
        }
        let elsif = c.keyword == "elsif";
        if !elsif
            && let (Some(b), Some(e)) = (self.parser_begin(c), &c.end_kw)
            && self.line(b.0) == self.line(e.start() as usize)
        {
            return;
        }
        let (begin, end) = if elsif {
            let end_l = self.parser_begin(c).unwrap_or(c.pred());
            (self.elsif_begin(c), (c.kw.end() as usize).max(end_l.1))
        } else {
            (
                c.loc.0,
                c.end_kw.as_ref().map_or(c.loc.1, |e| e.end() as usize),
            )
        };
        if self.allow_comments && self.has_comments(c, begin) {
            return;
        }
        let range_end = c.else_kw.as_ref().map_or(end, |e| e.start() as usize);
        if !self.seen.insert((begin, range_end)) {
            return;
        }
        let edits = self.correction(c, begin);
        self.out.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("Avoid `{}` branches without a body.", c.keyword),
            begin,
            range_end,
            (!edits.is_empty()).then_some(edits),
        ));
    }

    /// `contains_comments?(node) && !comments_contain_disables?(node, name)`.
    fn has_comments(&self, c: &Cond<'_>, begin: usize) -> bool {
        let start = self.line(begin);
        let end = if let Some(e) = &c.else_kw {
            self.line(e.start() as usize)
        } else if c.keyword == "elsif" {
            let head = self.head_end.get(&(c.kw.start() as usize)).copied();
            self.line(head.unwrap_or(c.loc.1))
        } else if let (true, Some(Parent::Paren(close))) =
            (c.keyword == "if", self.parents.get(&c.loc).copied())
        {
            self.line(close)
        } else {
            self.line(c.end_kw.as_ref().map_or(c.loc.1, |e| e.start() as usize))
        };
        if !(start..end).any(|l| self.comment_lines.contains(&l)) {
            return false;
        }
        // Lines 1-based; the node's range is exclusive, a directive's inclusive.
        let (s, e) = (start as i64 + 1, end as i64 + 1);
        let disabled = self
            .file
            .comment_config
            .and_then(|cc| cc.disabled_ranges_for(COP_NAME))
            .is_some_and(|ranges| {
                ranges.iter().any(|r| {
                    let (a, b) = (r.begin, r.end);
                    (s < e && a <= s && b >= e - 1) || (a <= b && s <= a && b < e)
                })
            });
        !disabled
    }

    /// `flip_orphaned_else` when `can_simplify_conditional?`.
    fn correction(&self, c: &Cond<'_>, begin: usize) -> Vec<Edit> {
        let Some(else_kw) = &c.else_kw else {
            return vec![];
        };
        if c.keyword == "elsif" || c.elsif.is_some() || c.else_body.is_empty() {
            return vec![];
        }
        let inverse = if c.keyword == "if" { "unless" } else { "if" };
        let (ps, pe) = c.pred();
        let cond = String::from_utf8_lossy(&self.src[ps..pe]).replace("\r\n", "\n");
        let else_start = else_kw.start() as usize;
        let empty_if_branch = match self.parents.get(&c.loc).copied().unwrap_or(Parent::Other) {
            Parent::Root => false,
            Parent::If(Branch::Other) => false,
            Parent::If(_) | Parent::Paren(_) | Parent::Other => true,
        };
        let else_branch = match c.else_body.as_slice() {
            [one] => !is_conditional(one),
            body => !body.is_empty(),
        };
        let remove_end =
            if (empty_if_branch && else_branch) || self.line(pe) == self.line(else_start) {
                else_start
            } else {
                // `deletion_range`: through the newline ending the condition's
                // last line.
                match self.src[pe..].iter().position(|&b| b == b'\n') {
                    Some(i) => pe + i + 1,
                    None => self.src.len(),
                }
            };
        // Upstream removes the empty branch before rewriting the `else`.
        vec![
            Edit {
                begin,
                end: remove_end,
                replacement: vec![],
                replacement_json: None,
            },
            Edit {
                begin: else_start,
                end: else_kw.end() as usize,
                replacement: format!("{inverse} {cond}").into_bytes(),
                replacement_json: None,
            },
        ]
    }
}

impl Walker<'_, '_> {
    fn enter_program_node(&mut self, node: &ruby_prism::ProgramNode<'_>) {
        if let [one] = stmts(Some(node.statements())).as_slice() {
            self.set_parent(one, Parent::Root);
        }
    }

    fn enter_if_node(&mut self, node: &IfNode<'_>) {
        let body = stmts(node.statements());
        let else_body = match node.subsequent().and_then(|s| s.as_else_node()) {
            Some(e) => stmts(e.statements()),
            None => vec![],
        };
        self.record_if_children(&node.predicate(), &body, &else_body);
        if let Some(c) = Cond::of_if(node) {
            if c.keyword == "if"
                && let Some(end) = &c.end_kw
            {
                let mut sub = node.subsequent().and_then(|s| s.as_if_node());
                while let Some(e) = sub {
                    if let Some(k) = e.if_keyword_loc() {
                        self.head_end
                            .insert(k.start() as usize, end.start() as usize);
                    }
                    sub = e.subsequent().and_then(|s| s.as_if_node());
                }
            }
            self.on_if(&c);
        }
    }

    fn enter_unless_node(&mut self, node: &UnlessNode<'_>) {
        let body = stmts(node.statements());
        let else_body = stmts(node.else_clause().and_then(|e| e.statements()));
        self.record_if_children(&node.predicate(), &body, &else_body);
        if let Some(c) = Cond::of_unless(node) {
            self.on_if(&c);
        }
    }

    fn enter_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'_>) {
        let close = node.closing_loc().start() as usize;
        if let Some(b) = node.body() {
            match b.as_statements_node() {
                Some(s) => {
                    for n in s.body().iter() {
                        self.set_parent(&n, Parent::Paren(close));
                    }
                }
                None => self.set_parent(&b, Parent::Paren(close)),
            }
        }
    }

    fn enter_call_node(&mut self, node: &ruby_prism::CallNode<'_>) {
        if let Some(cl) = node.closing_loc()
            && cl.as_slice() == b")"
        {
            let close = cl.start() as usize;
            if let Some(r) = node.receiver() {
                self.set_parent(&r, Parent::Paren(close));
            }
            self.record_paren_args(node.arguments(), close);
        }
    }

    fn enter_super_node(&mut self, node: &ruby_prism::SuperNode<'_>) {
        if let Some(cl) = node.rparen_loc() {
            self.record_paren_args(node.arguments(), cl.start() as usize);
        }
    }

    fn enter_yield_node(&mut self, node: &ruby_prism::YieldNode<'_>) {
        if let Some(cl) = node.rparen_loc() {
            self.record_paren_args(node.arguments(), cl.start() as usize);
        }
    }

    fn enter_defined_node(&mut self, node: &ruby_prism::DefinedNode<'_>) {
        if let Some(cl) = node.rparen_loc() {
            self.set_parent(&node.value(), Parent::Paren(cl.start() as usize));
        }
    }
}
