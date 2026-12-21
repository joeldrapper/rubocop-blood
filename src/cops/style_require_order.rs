//! `Style/RequireOrder`, matched on a Parser-shaped tree rebuilt from Prism.
//!
//! Upstream (rubocop 1.92.3) `on_send` (`require`/`require_relative`, not
//! `csend`): a call with a Parser parent and arguments, whose parent is not
//! a non-modifier `if`, walks the left siblings of its "search node" (the
//! parent modifier `if`, or the call itself) backwards. Each sibling that is
//! an AST node must be (or, for a modifier `if`, have as its `else` or
//! `then` branch) a receiverless `send` of the same method with arguments,
//! in the same section (no blank line between it and the call) and both
//! first arguments Parser `str`s; the earliest one whose value sorts after
//! the call's is the offense's `previous_older_sibling`. The walk stops at
//! the first sibling that fails.
//!
//! Upstream looks at Parser's parents and child order, so the file's Prism
//! tree is rebuilt as a Parser-shaped tree (`Tree`), with the same shapes
//! `Lint/RedundantSafeNavigation`'s port uses (`begin` for 2+ statements
//! and parentheses, `block` = send, args, body with an `(args)` node even
//! when empty, `rescue`/`resbody`/`ensure`, `if` with swapped `unless`
//! branches, `op_asgn` holding a target `send`, `masgn` = `mlhs`, value).
//!
//! The correction (when both nodes own their lines) moves the call (with
//! its comments, whole lines) before the older sibling (with its comments).
//! `range_with_comments` needs `processed_source.ast_with_comments`, so
//! Parser's `Comment::Associator` is replayed on the tree; only leading
//! comments can extend a whole-line range.

use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::sync::OnceLock;

pub const COP_NAME: &str = "Style/RequireOrder";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RequireOrder),
    notes: "Verified 0 diffs vs 1.92.3: copdiff (spec+src+default, 5882), difftest native/specs, -a/-A on corpus+mini; no options; edge file (CRLF, multibyte, heredoc, &., numblock/itblock, modifier if/unless, rescue) at Ruby 2.7/3.3/3.4, parser_prism and parser_whitequark, and Enabled-only config without --only",
};

pub struct RequireOrder;

struct Cfg {
    ruby34: bool,
}

impl super::NativeCop for RequireOrder {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            ruby34: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw;
        if !memmem(src, b"require") {
            return vec![];
        }
        // An offense needs two `require`s (or `require_relative`s) without
        // `&.`: the call and an older sibling. Skip building the tree when
        // the file has fewer.
        let (mut req, mut rel) = (0u32, 0u32);
        for (_, c) in file.nodes().calls() {
            if c.is_safe_navigation() {
                continue;
            }
            match c.name().as_slice() {
                b"require" => req += 1,
                b"require_relative" => rel += 1,
                _ => {}
            }
        }
        if req < 2 && rel < 2 {
            return vec![];
        }
        let mut b = Builder {
            nodes: vec![],
            ruby34: self.ruby34,
        };
        let root = b.program(file.parse.node());
        let tree = Tree { nodes: b.nodes };
        let path = file.path.as_os_str().as_encoded_bytes();
        let mut assoc: Option<Vec<Option<usize>>> = None;
        let mut out = vec![];
        for i in 0..tree.nodes.len() {
            let Some(call) = tree.plain_call(i) else {
                continue;
            };
            let name = call.name().as_slice();
            // Upstream defines only `on_send`, so `&.require` is never checked.
            if call.is_safe_navigation() || (name != b"require" && name != b"require_relative") {
                continue;
            }
            let Some(older) = self.find_previous_older_sibling(file, &tree, i, &call, path) else {
                continue;
            };
            let (begin, end) = tree.nodes[i].range.expect("a send has a range");
            let search = tree.search_node(i);
            let corrector = if own_lines(file, &tree, older) && own_lines(file, &tree, search) {
                let firsts = assoc.get_or_insert_with(|| associate(file, &tree, root));
                autocorrect(file, &tree, firsts, search, older)
            } else {
                None
            };
            out.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: format!(
                    "Sort `{}` in alphabetical order.",
                    String::from_utf8_lossy(name)
                ),
                begin,
                end,
                correctable: corrector.is_some(),
                corrector,
                ..Default::default()
            });
        }
        out
    }
}

impl Cfg {
    fn find_previous_older_sibling(
        &self,
        file: &super::FileContext<'_>,
        t: &Tree<'_>,
        node: usize,
        call: &CallNode<'_>,
        path: &[u8],
    ) -> Option<usize> {
        let parent = t.nodes[node].parent?;
        if t.args(node).is_empty() {
            return None;
        }
        if t.not_modifier_form(parent) {
            return None;
        }
        let search = t.search_node(node);
        let name = call.name().as_slice();
        let node_args = super::util::parser_args(call.arguments(), call.block());
        let node_end = t.nodes[node].range?.1;
        let mut oldest = None;
        for &sibling in t.left_siblings(search).iter().rev() {
            let Some(required) = t.sibling_node(sibling) else {
                break;
            };
            let Some(rcall) = t.plain_call(required) else {
                break;
            };
            if rcall.is_safe_navigation() || rcall.name().as_slice() != name {
                break;
            }
            if t.args(required).is_empty() || rcall.receiver().is_some() {
                break;
            }
            let (rb, re) = t.nodes[required].range?;
            if !in_same_section(&file.source.raw, rb.min(node_end), re.max(node_end)) {
                break;
            }
            let rargs = super::util::parser_args(rcall.arguments(), rcall.block());
            let str_of = |n: &Node<'_>| {
                super::bundler_ordered_gems::ordered_gem_node::parser_str(file.source, n, path)
            };
            let (Some(nv), Some(rv)) = (str_of(&node_args[0]), str_of(&rargs[0])) else {
                break;
            };
            if nv < rv {
                oldest = Some(sibling);
            }
        }
        oldest
    }
}

fn memmem(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

/// `!source.include?("\n\n")` on the buffer source (CRLF is LF there).
fn in_same_section(src: &[u8], begin: usize, end: usize) -> bool {
    let s = &src[begin..end];
    !(memmem(s, b"\n\n") || memmem(s, b"\n\r\n"))
}

/// `own_lines?`: the node begins its line and only whitespace or a comment
/// follows it on its last line.
fn own_lines(file: &super::FileContext<'_>, t: &Tree<'_>, n: usize) -> bool {
    let Some((begin, end)) = t.nodes[n].range else {
        return false;
    };
    let src = &file.source.raw;
    if !super::util::begins_its_line(file.source, begin) {
        return false;
    }
    let stop = src[end..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(src.len(), |i| end + i);
    let rest = &src[end..stop];
    let ws = rest
        .iter()
        .take_while(|&&b| matches!(b, b' ' | b'\t' | b'\r' | b'\x0b' | b'\x0c'))
        .count();
    ws == rest.len() || rest[ws] == b'#'
}

/// `range_with_comments_and_lines(node)` as raw byte offsets.
fn range_with_comments_and_lines(
    src: &[u8],
    t: &Tree<'_>,
    firsts: &[Option<usize>],
    n: usize,
) -> (usize, usize) {
    let (mut begin, end) = t.nodes[n].range.expect("ranged node");
    if let Some(c) = firsts[n] {
        begin = begin.min(c);
    }
    let e = super::util::whole_lines_removal(src, begin, end);
    (e.begin, e.end)
}

fn autocorrect(
    file: &super::FileContext<'_>,
    t: &Tree<'_>,
    firsts: &[Option<usize>],
    search: usize,
    older: usize,
) -> Option<Corrector> {
    let src = &file.source.raw;
    let range1 = range_with_comments_and_lines(src, t, firsts, older);
    let mut range2 = range_with_comments_and_lines(src, t, firsts, search);
    let mut source = vec![];
    file.source.buffer_bytes(range2.0, range2.1, &mut source);
    if !source.ends_with(b"\n") {
        source.push(b'\n');
        let mut b = range2.0.checked_sub(1)?;
        if src[b] == b'\n' && b > 0 && src[b - 1] == b'\r' {
            b -= 1;
        }
        range2.0 = b;
    }
    let mut c = Corrector::new(src.len());
    c.remove(range2.0, range2.1).ok()?;
    c.insert_before(range1.0, range1.0, source).ok()?;
    Some(c)
}

// ---------------------------------------------------------------------------
// Parser's `Comment::Associator` (`associate_by_identity`), replayed on the
// tree: for each node, the start of the first comment associated with it.

/// Parser's `MAGIC_COMMENT_RE`.
fn magic_re() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    C.get_or_init(|| {
        crate::config::regex::compile(
            r"^#\s*(-\*-|)\s*(frozen_string_literal|warn_indent|warn_past_scope):.*\1$",
            0,
        )
        .expect("built-in regexp")
    })
}

/// Parser's `Buffer::ENCODING_RE`.
fn encoding_re() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    C.get_or_init(|| {
        crate::config::regex::compile(
            r"[\s#](en)?coding\s*[:=]\s*((utf8-mac)|([A-Za-z0-9_-]+?)(-unix|-dos|-mac)|([A-Za-z0-9_-]+))",
            0,
        )
        .expect("built-in regexp")
    })
}

struct Assoc<'a, 'f> {
    file: &'a super::FileContext<'f>,
    t: &'a Tree<'a>,
    comments: Vec<(usize, usize)>,
    cur: usize,
    firsts: Vec<Option<usize>>,
}

fn associate(
    file: &super::FileContext<'_>,
    t: &Tree<'_>,
    root: Option<usize>,
) -> Vec<Option<usize>> {
    let src = &file.source.raw;
    let comments: Vec<(usize, usize)> = file
        .parse
        .comments()
        .map(|c| {
            let l = c.location();
            (l.start() as usize, l.end() as usize)
        })
        .collect();
    let text = |i: usize| {
        comments.get(i).map(|&(s, e)| {
            let t = &src[s..e];
            String::from_utf8_lossy(t.strip_suffix(b"\r").unwrap_or(t)).into_owned()
        })
    };
    let mut cur = 0;
    if text(cur).is_some_and(|t| t.starts_with("#!")) {
        cur += 1;
    }
    if text(cur).is_some_and(|t| magic_re().find(&t).is_some()) {
        cur += 1;
    }
    if text(cur).is_some_and(|t| encoding_re().find(&t).is_some()) {
        cur += 1;
    }
    let mut a = Assoc {
        file,
        t,
        comments,
        cur,
        firsts: vec![None; t.nodes.len()],
    };
    if let Some(r) = root
        && t.nodes[r].range.is_some()
    {
        a.visit(r);
    }
    a.firsts
}

impl Assoc<'_, '_> {
    fn line(&self, pos: usize) -> usize {
        self.file.source.line_index().line_of(pos)
    }

    fn current(&self) -> Option<(usize, usize)> {
        self.comments.get(self.cur).copied()
    }

    fn take(&mut self, n: usize) {
        let (s, _) = self.comments[self.cur];
        if self.firsts[n].is_none() {
            self.firsts[n] = Some(s);
        }
        self.cur += 1;
    }

    fn visit(&mut self, n: usize) {
        let (begin, end) = self.t.nodes[n].range.expect("visited nodes have a range");
        if !matches!(self.t.nodes[n].kind, Kind::Begin) {
            while self.current().is_some_and(|c| c.1 <= begin) {
                self.take(n);
            }
        }
        let Some(c) = self.current() else {
            return;
        };
        if self.line(c.0) <= self.line(end) || self.t.nodes[n].heredoc {
            let mut kids: Vec<usize> = self.t.nodes[n]
                .kids
                .iter()
                .copied()
                .filter(|&k| self.t.nodes[k].range.is_some())
                .collect();
            if self.t.nodes[n].postfix {
                kids.sort_by_key(|&k| self.t.nodes[k].range.map(|r| r.0));
            }
            for k in kids {
                self.visit(k);
            }
            while self.current().is_some_and(|c| c.1 <= end) {
                self.take(n);
            }
            let last = self.line(end);
            while self.current().is_some_and(|c| self.line(c.0) == last) {
                self.take(n);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The Parser-shaped tree.

#[derive(Debug)]
enum Kind {
    /// `send`/`csend`; `recv` is the first child when present.
    Send {
        recv: Option<usize>,
    },
    Begin,
    If {
        modifier: bool,
        then: Option<usize>,
        els: Option<usize>,
    },
    Other,
}

struct PNode<'pr> {
    kind: Kind,
    /// The call of a Parser `send` (its literal block stripped).
    call: Option<Node<'pr>>,
    /// `loc.expression`.
    range: Option<(usize, usize)>,
    parent: Option<usize>,
    kids: Vec<usize>,
    /// `if`/`while`/`until`/`masgn`: the associator visits children in
    /// source order.
    postfix: bool,
    heredoc: bool,
}

struct Tree<'pr> {
    nodes: Vec<PNode<'pr>>,
}

impl<'pr> Tree<'pr> {
    /// The call of a Parser `send`/`csend` with a Prism call.
    fn plain_call(&self, i: usize) -> Option<CallNode<'pr>> {
        match self.nodes[i].kind {
            Kind::Send { .. } => self.nodes[i].call.as_ref().and_then(|n| n.as_call_node()),
            _ => None,
        }
    }

    fn args(&self, i: usize) -> &[usize] {
        match &self.nodes[i].kind {
            Kind::Send { recv: Some(_) } => &self.nodes[i].kids[1..],
            _ => &self.nodes[i].kids,
        }
    }

    fn not_modifier_form(&self, i: usize) -> bool {
        matches!(
            self.nodes[i].kind,
            Kind::If {
                modifier: false,
                ..
            }
        )
    }

    fn search_node(&self, i: usize) -> usize {
        match self.nodes[i].parent {
            Some(p) if matches!(self.nodes[p].kind, Kind::If { .. }) => p,
            _ => i,
        }
    }

    fn left_siblings(&self, i: usize) -> &[usize] {
        let Some(p) = self.nodes[i].parent else {
            return &[];
        };
        let kids = &self.nodes[p].kids;
        let idx = kids.iter().position(|&k| k == i).unwrap_or(0);
        &kids[..idx]
    }

    /// `(send nil? {:require :require_relative} _)`.
    fn single_require(&self, i: usize) -> bool {
        self.plain_call(i).is_some_and(|c| {
            !c.is_safe_navigation()
                && c.receiver().is_none()
                && matches!(c.name().as_slice(), b"require" | b"require_relative")
                && self.args(i).len() == 1
        })
    }

    /// `sibling_node`.
    fn sibling_node(&self, i: usize) -> Option<usize> {
        match self.nodes[i].kind {
            Kind::If {
                modifier: false, ..
            } => None,
            Kind::If { then, els, .. } => {
                if let Some(e) = els
                    && self.single_require(e)
                {
                    return Some(e);
                }
                then.filter(|&t| self.single_require(t))
            }
            _ => Some(i),
        }
    }
}

// Building the tree from Prism.

struct Builder<'pr> {
    nodes: Vec<PNode<'pr>>,
    ruby34: bool,
}

/// The direct child nodes of a Prism node, in Prism's order.
struct Kids<'pr> {
    depth: usize,
    out: Vec<Node<'pr>>,
}

impl<'pr> Visit<'pr> for Kids<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(node);
        }
        self.depth += 1;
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

fn prism_kids<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    let mut k = Kids {
        depth: 0,
        out: vec![],
    };
    k.visit(node);
    k.out
}

fn loc(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn nloc(n: &Node<'_>) -> Option<(usize, usize)> {
    Some(loc(&n.location()))
}

fn stmts_node<'pr>(s: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    s.map(|s| s.as_node())
}

fn is_heredoc(node: &Node<'_>) -> bool {
    let opening = if let Some(s) = node.as_string_node() {
        s.opening_loc()
    } else if let Some(s) = node.as_interpolated_string_node() {
        s.opening_loc()
    } else if let Some(s) = node.as_x_string_node() {
        Some(s.opening_loc())
    } else {
        node.as_interpolated_x_string_node()
            .map(|s| s.opening_loc())
    };
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

impl<'pr> Builder<'pr> {
    fn push(&mut self, kind: Kind, range: Option<(usize, usize)>, kids: Vec<usize>) -> usize {
        let i = self.nodes.len();
        for &k in &kids {
            self.nodes[k].parent = Some(i);
        }
        self.nodes.push(PNode {
            kind,
            call: None,
            range,
            parent: None,
            kids,
            postfix: false,
            heredoc: false,
        });
        i
    }

    fn other(&mut self, range: Option<(usize, usize)>, kids: Vec<usize>) -> usize {
        self.push(Kind::Other, range, kids)
    }

    /// The span of some nodes' ranges, widened by `extra`.
    fn span(&self, kids: &[usize], extra: &[(usize, usize)]) -> Option<(usize, usize)> {
        kids.iter()
            .filter_map(|&k| self.nodes[k].range)
            .chain(extra.iter().copied())
            .reduce(|a, b| (a.0.min(b.0), a.1.max(b.1)))
    }

    fn program(&mut self, node: Node<'pr>) -> Option<usize> {
        let p = node.as_program_node()?;
        self.body(Some(p.statements().as_node()))
    }

    /// A body slot: `nil`, its one statement, or a `begin`.
    fn body(&mut self, node: Option<Node<'pr>>) -> Option<usize> {
        let node = node?;
        let Some(stmts) = node.as_statements_node() else {
            return self.conv(node);
        };
        let mut body: Vec<Node<'pr>> = stmts.body().iter().collect();
        match body.len() {
            0 => None,
            1 => self.conv(body.pop().expect("one statement")),
            _ => {
                let kids = self.all(body);
                let r = self.span(&kids, &[]);
                Some(self.push(Kind::Begin, r, kids))
            }
        }
    }

    fn all(&mut self, nodes: impl IntoIterator<Item = Node<'pr>>) -> Vec<usize> {
        let mut v = vec![];
        for n in nodes {
            self.conv_into(n, &mut v);
        }
        v
    }

    fn opt(&mut self, node: Option<Node<'pr>>, v: &mut Vec<usize>) -> Option<usize> {
        let node = node?;
        let before = v.len();
        self.conv_into(node, v);
        (v.len() > before).then(|| v[v.len() - 1])
    }

    /// Converts `node` as a child, splicing nodes Parser does not have.
    fn conv_into(&mut self, node: Node<'pr>, v: &mut Vec<usize>) {
        if let Some(a) = node.as_arguments_node() {
            for arg in &a.arguments() {
                self.conv_into(arg, v);
            }
            return;
        }
        if let Some(i) = self.conv(node) {
            v.push(i);
        }
    }

    /// The statements of a `kwbegin` or a `begin` (spliced).
    fn stmts(&mut self, s: Option<ruby_prism::StatementsNode<'pr>>) -> Vec<usize> {
        match s {
            Some(s) => self.all(s.body().iter()),
            None => vec![],
        }
    }

    fn conv(&mut self, node: Node<'pr>) -> Option<usize> {
        if node.as_statements_node().is_some() {
            return self.body(Some(node));
        }
        if let Some(c) = node.as_call_node() {
            return Some(self.call(&c));
        }
        if let Some(p) = node.as_parentheses_node() {
            let kids = match p.body() {
                Some(b) => match b.as_statements_node() {
                    Some(s) => self.stmts(Some(s)),
                    None => self.conv(b).into_iter().collect(),
                },
                None => vec![],
            };
            return Some(self.push(Kind::Begin, nloc(&node), kids));
        }
        if let Some(e) = node.as_embedded_statements_node() {
            let kids = self.stmts(e.statements());
            return Some(self.push(Kind::Begin, nloc(&node), kids));
        }
        if let Some(e) = node.as_embedded_variable_node() {
            return self.conv(e.variable());
        }
        if let Some(i) = node.as_implicit_node() {
            return self.conv(i.value());
        }
        if let Some(s) = node.as_shareable_constant_node() {
            return self.conv(s.write());
        }
        if let Some(b) = node.as_begin_node() {
            return Some(self.begin(&b));
        }
        if let Some(i) = node.as_if_node() {
            let mut kids = vec![];
            self.opt(Some(i.predicate()), &mut kids)?;
            let then = self.body(stmts_node(i.statements()));
            kids.extend(then);
            let els = match i.subsequent() {
                Some(s) => match s.as_else_node() {
                    Some(e) => self.body(stmts_node(e.statements())),
                    None => self.conv(s),
                },
                None => None,
            };
            kids.extend(els);
            let modifier = i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
                && i.end_keyword_loc().is_none();
            let n = self.push(
                Kind::If {
                    modifier,
                    then,
                    els,
                },
                nloc(&node),
                kids,
            );
            self.nodes[n].postfix = true;
            return Some(n);
        }
        if let Some(u) = node.as_unless_node() {
            let mut kids = vec![];
            self.opt(Some(u.predicate()), &mut kids)?;
            let then = u
                .else_clause()
                .and_then(|e| self.body(stmts_node(e.statements())));
            kids.extend(then);
            let els = self.body(stmts_node(u.statements()));
            kids.extend(els);
            let modifier = u.end_keyword_loc().is_none();
            let n = self.push(
                Kind::If {
                    modifier,
                    then,
                    els,
                },
                nloc(&node),
                kids,
            );
            self.nodes[n].postfix = true;
            return Some(n);
        }
        if let Some(c) = node.as_case_node() {
            let mut kids = vec![];
            self.opt(c.predicate(), &mut kids);
            for w in &c.conditions() {
                kids.extend(self.conv(w));
            }
            if let Some(e) = c.else_clause() {
                kids.extend(self.body(stmts_node(e.statements())));
            }
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(c) = node.as_case_match_node() {
            let mut kids = vec![];
            self.opt(c.predicate(), &mut kids);
            for w in &c.conditions() {
                kids.extend(self.conv(w));
            }
            if let Some(e) = c.else_clause() {
                match e.statements() {
                    Some(s) => kids.extend(self.body(Some(s.as_node()))),
                    // `empty_else`
                    None => kids.push(self.other(Some(loc(&e.else_keyword_loc())), vec![])),
                }
            }
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(w) = node.as_when_node() {
            let mut kids = self.all(w.conditions().iter());
            kids.extend(self.body(stmts_node(w.statements())));
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(i) = node.as_in_node() {
            let pattern = i.pattern();
            let mut kids = vec![];
            // `in pat if guard`: (in_pattern pat (if_guard guard) body).
            let guard = match (pattern.as_if_node(), pattern.as_unless_node()) {
                (Some(g), _) => Some((g.statements(), g.predicate(), g.if_keyword_loc())),
                (_, Some(g)) => Some((g.statements(), g.predicate(), Some(g.unless_keyword_loc()))),
                _ => None,
            };
            match guard {
                Some((stmts, pred, kw)) => {
                    kids.extend(self.body(stmts_node(stmts)));
                    let g: Vec<usize> = self.conv(pred).into_iter().collect();
                    let extra: Vec<(usize, usize)> = kw.iter().map(loc).collect();
                    let r = self.span(&g, &extra);
                    kids.push(self.other(r, g));
                }
                None => kids.extend(self.conv(pattern)),
            }
            kids.extend(self.body(stmts_node(i.statements())));
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(w) = node.as_while_node() {
            let (pred, stmts) = (w.predicate(), w.statements());
            return Some(self.loop_node(node, pred, stmts));
        }
        if let Some(w) = node.as_until_node() {
            let (pred, stmts) = (w.predicate(), w.statements());
            return Some(self.loop_node(node, pred, stmts));
        }
        if let Some(r) = node.as_rescue_modifier_node() {
            let mut kids = vec![];
            kids.extend(self.conv(r.expression()));
            let rb: Vec<usize> = self.conv(r.rescue_expression()).into_iter().collect();
            let range = self.span(&rb, &[loc(&r.keyword_loc())]);
            kids.push(self.other(range, rb));
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(w) = node.as_constant_path_write_node() {
            let mut kids = vec![];
            self.opt(w.target().parent(), &mut kids);
            self.opt(Some(w.value()), &mut kids);
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(w) = node.as_call_operator_write_node() {
            let r = Self::target_range(&node, w.message_loc(), None);
            let send = self.target_send(w.receiver(), None, None, r);
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_call_or_write_node() {
            let r = Self::target_range(&node, w.message_loc(), None);
            let send = self.target_send(w.receiver(), None, None, r);
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_call_and_write_node() {
            let r = Self::target_range(&node, w.message_loc(), None);
            let send = self.target_send(w.receiver(), None, None, r);
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_index_operator_write_node() {
            let r = Self::target_range(&node, None, Some(w.closing_loc()));
            let send = self.target_send(w.receiver(), w.arguments(), w.block(), r);
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_index_or_write_node() {
            let r = Self::target_range(&node, None, Some(w.closing_loc()));
            let send = self.target_send(w.receiver(), w.arguments(), w.block(), r);
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_index_and_write_node() {
            let r = Self::target_range(&node, None, Some(w.closing_loc()));
            let send = self.target_send(w.receiver(), w.arguments(), w.block(), r);
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_call_target_node() {
            return Some(self.target_send(Some(w.receiver()), None, None, nloc(&node)));
        }
        if let Some(w) = node.as_index_target_node() {
            return Some(self.target_send(
                Some(w.receiver()),
                w.arguments(),
                w.block(),
                nloc(&node),
            ));
        }
        if let Some(m) = node.as_multi_write_node() {
            let mut targets = self.all(m.lefts().iter());
            if let Some(r) = m.rest()
                && r.as_implicit_rest_node().is_none()
            {
                self.conv_into(r, &mut targets);
            }
            for r in &m.rights() {
                self.conv_into(r, &mut targets);
            }
            let mlhs_range = match (m.lparen_loc(), m.rparen_loc()) {
                (Some(l), Some(r)) => Some((l.start() as usize, r.end() as usize)),
                _ => self.span(&targets, &[]),
            };
            let mlhs = self.other(mlhs_range, targets);
            let mut kids = vec![mlhs];
            kids.extend(self.conv(m.value()));
            let n = self.other(nloc(&node), kids);
            self.nodes[n].postfix = true;
            return Some(n);
        }
        if let Some(m) = node.as_match_write_node() {
            let call = m.call();
            let mut kids = vec![];
            self.opt(call.receiver(), &mut kids);
            if let Some(a) = call.arguments() {
                self.conv_into(a.as_node(), &mut kids);
            }
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(l) = node.as_lambda_node() {
            let send = self.other(Some(loc(&l.operator_loc())), vec![]);
            let mut kids = vec![send];
            self.block_params(l.parameters(), &mut kids);
            kids.extend(self.body(l.body()));
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(s) = node.as_super_node() {
            let mut kids = vec![];
            if let Some(a) = s.arguments() {
                self.conv_into(a.as_node(), &mut kids);
            }
            if let Some(b) = s.block().filter(|b| b.as_block_argument_node().is_some()) {
                self.conv_into(b, &mut kids);
            }
            return Some(match s.block().and_then(|b| b.as_block_node()) {
                Some(b) => {
                    let mut extra = vec![loc(&s.keyword_loc())];
                    extra.extend(s.rparen_loc().map(|r| loc(&r)));
                    let r = self.span(&kids, &extra);
                    let sup = self.other(r, kids);
                    self.block_of(node, sup, &b)
                }
                None => self.other(nloc(&node), kids),
            });
        }
        if let Some(s) = node.as_forwarding_super_node() {
            return Some(match s.block() {
                Some(b) => {
                    let start = node.location().start() as usize;
                    let sup = self.other(Some((start, start + 5)), vec![]);
                    self.block_of(node, sup, &b)
                }
                None => self.other(nloc(&node), vec![]),
            });
        }
        if let Some(d) = node.as_def_node() {
            let mut kids = vec![];
            self.opt(d.receiver(), &mut kids);
            let args_range = match (d.lparen_loc(), d.rparen_loc()) {
                (Some(l), Some(r)) => Some((l.start() as usize, r.end() as usize)),
                _ => d.parameters().map(|p| loc(&p.location())),
            };
            let pk = match d.parameters() {
                Some(p) => self.all(prism_kids(&p.as_node())),
                None => vec![],
            };
            kids.push(self.other(args_range, pk));
            kids.extend(self.body(d.body()));
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(c) = node.as_class_node() {
            let mut kids = vec![];
            self.opt(Some(c.constant_path()), &mut kids);
            self.opt(c.superclass(), &mut kids);
            kids.extend(self.body(c.body()));
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(m) = node.as_module_node() {
            let mut kids = vec![];
            self.opt(Some(m.constant_path()), &mut kids);
            kids.extend(self.body(m.body()));
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(s) = node.as_singleton_class_node() {
            let mut kids = vec![];
            self.opt(Some(s.expression()), &mut kids);
            kids.extend(self.body(s.body()));
            return Some(self.other(nloc(&node), kids));
        }
        if let Some(r) = node.as_rescue_node() {
            return Some(self.resbody(&r));
        }
        // Everything else keeps Prism's children.
        let heredoc = is_heredoc(&node);
        let kids_nodes = prism_kids(&node);
        let kids = self.all(kids_nodes);
        let n = self.other(nloc(&node), kids);
        self.nodes[n].heredoc = heredoc;
        Some(n)
    }

    fn loop_node(
        &mut self,
        n: Node<'pr>,
        pred: Node<'pr>,
        stmts: Option<ruby_prism::StatementsNode<'pr>>,
    ) -> usize {
        let mut kids = vec![];
        self.opt(Some(pred), &mut kids);
        kids.extend(self.body(stmts_node(stmts)));
        let i = self.other(nloc(&n), kids);
        self.nodes[i].postfix = true;
        i
    }

    /// `op_asgn`/`or_asgn`/`and_asgn` of a call target and a value.
    fn op_asgn(&mut self, n: Node<'pr>, send: usize, value: Node<'pr>) -> usize {
        let mut kids = vec![send];
        kids.extend(self.conv(value));
        self.other(nloc(&n), kids)
    }

    /// The range of an operator-assignment's target `send`: from the node's
    /// start to the method name or the closing bracket.
    fn target_range(
        node: &Node<'_>,
        message: Option<ruby_prism::Location<'_>>,
        closing: Option<ruby_prism::Location<'_>>,
    ) -> Option<(usize, usize)> {
        let start = node.location().start() as usize;
        let end = closing.or(message).map(|l| l.end() as usize)?;
        Some((start, end))
    }

    /// The `send` Parser makes of an assignment target.
    fn target_send(
        &mut self,
        receiver: Option<Node<'pr>>,
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        block: Option<ruby_prism::BlockArgumentNode<'pr>>,
        range: Option<(usize, usize)>,
    ) -> usize {
        let mut kids = vec![];
        let recv = self.opt(receiver, &mut kids);
        if let Some(a) = args {
            self.conv_into(a.as_node(), &mut kids);
        }
        if let Some(b) = block {
            self.conv_into(b.as_node(), &mut kids);
        }
        let range = range.or_else(|| self.span(&kids, &[]));
        self.push(Kind::Send { recv }, range, kids)
    }

    fn call(&mut self, c: &CallNode<'pr>) -> usize {
        let mut kids = vec![];
        let recv = self.opt(c.receiver(), &mut kids);
        if let Some(a) = c.arguments() {
            self.conv_into(a.as_node(), &mut kids);
        }
        if let Some(b) = c.block().filter(|b| b.as_block_argument_node().is_some()) {
            self.conv_into(b, &mut kids);
        }
        let send = self.push(Kind::Send { recv }, Some(super::util::send_range(c)), kids);
        self.nodes[send].call = Some(c.as_node());
        match c.block().and_then(|b| b.as_block_node()) {
            Some(b) => self.block_of(c.as_node(), send, &b),
            None => send,
        }
    }

    /// A block's `args` child: none for numbered parameters (and `it` from
    /// Ruby 3.4, an `itblock`), an empty `(args)` without parameters.
    fn block_params(&mut self, params: Option<Node<'pr>>, kids: &mut Vec<usize>) {
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() => {}
            Some(p) if p.as_it_parameters_node().is_some() => {
                if !self.ruby34 {
                    kids.push(self.other(None, vec![]));
                }
            }
            Some(p) => {
                let pk = self.all(prism_kids(&p));
                kids.push(self.other(nloc(&p), pk));
            }
            None => kids.push(self.other(None, vec![])),
        }
    }

    /// A call (`send`, `super`, `zsuper`) with its literal block.
    fn block_of(&mut self, n: Node<'pr>, send: usize, b: &ruby_prism::BlockNode<'pr>) -> usize {
        let mut kids = vec![send];
        self.block_params(b.parameters(), &mut kids);
        kids.extend(self.body(b.body()));
        self.other(nloc(&n), kids)
    }

    /// A BeginNode: a `kwbegin`, or (implicit) its `rescue`/`ensure`.
    fn begin(&mut self, b: &ruby_prism::BeginNode<'pr>) -> usize {
        let explicit = b.begin_keyword_loc().is_some();
        let compound =
            b.rescue_clause().is_some() || b.ensure_clause().is_some() || b.else_clause().is_some();
        if explicit && !compound {
            let kids = self.stmts(b.statements());
            return self.other(nloc(&b.as_node()), kids);
        }
        let mut inner = self.body(stmts_node(b.statements()));
        if b.rescue_clause().is_some() || b.else_clause().is_some() {
            let mut kids: Vec<usize> = inner.into_iter().collect();
            let mut r = b.rescue_clause();
            while let Some(rc) = r {
                kids.push(self.resbody(&rc));
                r = rc.subsequent();
            }
            if let Some(e) = b.else_clause() {
                kids.extend(self.body(stmts_node(e.statements())));
            }
            let range = self.span(&kids, &[]);
            inner = Some(self.other(range, kids));
        }
        if let Some(e) = b.ensure_clause() {
            let mut kids: Vec<usize> = inner.into_iter().collect();
            kids.extend(self.body(stmts_node(e.statements())));
            let range = self.span(&kids, &[loc(&e.ensure_keyword_loc())]);
            inner = Some(self.other(range, kids));
        }
        let inner = inner.expect("a compound begin has a rescue or an ensure");
        if explicit {
            self.other(nloc(&b.as_node()), vec![inner])
        } else {
            inner
        }
    }

    fn resbody(&mut self, r: &ruby_prism::RescueNode<'pr>) -> usize {
        let mut kids = vec![];
        let excs = self.all(r.exceptions().iter());
        if !excs.is_empty() {
            let range = self.span(&excs, &[]);
            kids.push(self.other(range, excs));
        }
        self.opt(r.reference(), &mut kids);
        kids.extend(self.body(stmts_node(r.statements())));
        let range = self.span(&kids, &[loc(&r.keyword_loc())]);
        self.other(range, kids)
    }
}
