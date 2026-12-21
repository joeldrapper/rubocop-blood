//! `Lint/DuplicateElsifCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` on every Parser `if` node: from
//! an `if`/`elsif` keyword node it walks `else_branch` while that is an
//! `if` node with an `if`/`elsif` keyword, and reports each condition that
//! is `==` to an earlier one. Parser-vs-Prism mapping:
//!
//! * `else_branch` is the `subsequent` `elsif` `IfNode`, or the single
//!   statement of an `else` (so `else if ...` and `else x if ...` continue
//!   the chain; a ternary, an `unless` or several statements stop it).
//! * Every `if`/`elsif` starts its own walk, as `on_if` does; a range is
//!   reported once (`current_offense_locations`).
//! * Parser's structural `Node#==` is a fingerprint of the Prism node in
//!   Parser's shape:
//!   - calls are `send`/`csend` with receiver, name, arguments and block
//!     argument (parentheses, `.`/`::`, `not`/`!` and operator spelling
//!     ignored), as are `super`/`zsuper`/`yield`; a literal block adds its
//!     parameters and body (`numblock`; `itblock` from Ruby 3.4, where
//!     `it` is a variable, and below it a plain block and a call);
//!     `-> {}` is `lambda {}` (RuboCop emits no `lambda` nodes); block
//!     parameters ignore `|...|` vs `(...)` and a trailing comma;
//!   - `and`/`or` ignore the spelling; `{a: 1}`/`a: 1`/`:a => 1` are the
//!     same `hash`, `{a:}` holds its implicit value; `defined?(x)` drops
//!     the parentheses; `if`/ternary/`unless` are `if` with its branches,
//!     `case`/`when` and a plain `begin ... end` are their statements;
//!     a body of several statements is a `begin`;
//!   - literals compare by value: integers, floats, rationals, imaginaries
//!     (numerically, `1i == 1.0i`), strings, backticks and symbols
//!     (unescaped), `__LINE__` as its line, regexps (and the
//!     `match_current_line` of a bare regexp condition) by source (an
//!     escaped `/` delimiter unescaped) and sorted options;
//!   - a string whose content spans several source lines is a Parser
//!     `dstr` with a `str` per line, inline in an interpolated string or
//!     heredoc (so a squiggly heredoc, an `InterpolatedStringNode` in
//!     Prism, equals a plain one); a `\` line continuation in an
//!     interpolating literal joins lines. When escapes add line breaks to
//!     such content the per-line split is not reconstructed and the string
//!     only equals one with the same source;
//!   - under parser_whitequark a spaced sign folds into the numeric literal
//!     below any postfix calls (`- 1` is `(int -1)`, `- 1.abs` is `(send
//!     (int -1) :abs)`), where Prism has a `-@`/`+@` call around the
//!     operand (`util::signed_numeric_operand`): the operand is
//!     fingerprinted with the literal negated;
//!   - any other node compares its type, its children and the source
//!     between them (child positions kept; whitespace, `;` and comments
//!     dropped).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    ArgumentsNode, IfNode, Location, Node, NodeList, StatementsNode, StringNode, Visit,
};
use std::cell::RefCell;
use std::collections::HashSet;
use std::hash::{DefaultHasher, Hash, Hasher};

pub const COP_NAME: &str = "Lint/DuplicateElsifCondition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicateElsifCondition),
    notes: "structural `==` via a fingerprint of the Prism condition in Parser's shape",
};

const MSG: &str = "Duplicate `elsif` condition detected.";

pub struct DuplicateElsifCondition;

pub struct Cfg {
    /// Target Ruby >= 3.4: `it` is a local variable, `it` blocks are
    /// `itblock`s.
    ruby34: bool,
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for DuplicateElsifCondition {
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
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let index = file.nodes();
        let ifs = index.of(super::nodes::Kind::IfNode).map(|(_, n)| n);
        check(
            &file.source.raw,
            file.parse,
            ifs,
            self.ruby34,
            self.whitequark,
        )
    }
}

/// Runs the cop over one parsed file, whose `IfNode`s are `ifs` (in
/// preorder: the order the old walk's `visit_if_node` reached them).
pub fn check<'n, 'pr: 'n>(
    src: &[u8],
    parse: &ruby_prism::ParseResult<'_>,
    ifs: impl IntoIterator<Item = &'n Node<'pr>>,
    ruby34: bool,
    whitequark: bool,
) -> Vec<Offense> {
    let comments = parse.comments().map(|c| span(&c.location())).collect();
    let mut w = Walker {
        fp: Fingerprint {
            src,
            comments,
            ruby34,
            whitequark,
            negated: RefCell::new(HashSet::new()),
        },
        offenses: vec![],
        seen: HashSet::new(),
    };
    for node in ifs {
        if let Some(n) = node.as_if_node() {
            w.on_if(&n);
        }
    }
    w.offenses
}

fn span(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

struct Walker<'a> {
    fp: Fingerprint<'a>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

/// `if?` or `elsif?`: the node's keyword is `if` or `elsif` (not a ternary).
fn keyword_if(src: &[u8], node: &IfNode<'_>) -> bool {
    node.if_keyword_loc().is_some_and(|l| {
        let (s, e) = span(&l);
        matches!(&src[s..e], b"if" | b"elsif")
    })
}

/// Parser's `else_branch` of an `if`, when it is an `if` node.
fn else_if<'pr>(node: &IfNode<'pr>) -> Option<IfNode<'pr>> {
    let sub = node.subsequent()?;
    if let Some(n) = sub.as_if_node() {
        return Some(n);
    }
    let body = sub.as_else_node()?.statements()?.body();
    if body.len() != 1 {
        return None;
    }
    body.iter().next()?.as_if_node()
}

impl Walker<'_> {
    fn on_if(&mut self, node: &IfNode<'_>) {
        let src = self.fp.src;
        let mut previous: Vec<Vec<u8>> = vec![];
        let mut cur = node.as_node().as_if_node();
        while let Some(n) = cur.filter(|n| keyword_if(src, n)) {
            let cond = n.predicate();
            let mut fp = vec![];
            self.fp.node(&cond, &mut fp);
            if previous.contains(&fp) {
                let (s, e) = span(&cond.location());
                if self.seen.insert((s, e)) {
                    self.offenses.push(offense(
                        COP_NAME,
                        Severity::Warning,
                        MSG.to_string(),
                        s,
                        e,
                        None,
                    ));
                }
            }
            previous.push(fp);
            cur = else_if(&n);
        }
    }
}

/// Builds a byte string standing in for Parser's structural `Node#==`.
struct Fingerprint<'a> {
    src: &'a [u8],
    comments: Vec<(usize, usize)>,
    ruby34: bool,
    whitequark: bool,
    /// Starts of the literals a folded `-` sign negates (whitequark).
    negated: RefCell<HashSet<usize>>,
}

fn push_bytes(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&(b.len() as u64).to_le_bytes());
    out.extend_from_slice(b);
}

/// The direct children of a node, as Prism's visitor reaches them (the
/// items of an `ArgumentsNode`/`StatementsNode`/parameters list are
/// children of the node holding it).
struct Children<'pr> {
    depth: usize,
    nodes: Vec<Node<'pr>>,
}

impl<'pr> Visit<'pr> for Children<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.nodes.push(node);
        }
        self.depth += 1;
    }
    fn visit_branch_node_leave(&mut self) {
        self.depth -= 1;
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.nodes.push(node);
        }
        self.depth += 1;
    }
    fn visit_leaf_node_leave(&mut self) {
        self.depth -= 1;
    }
}

impl Fingerprint<'_> {
    fn text(&self, (start, end): (usize, usize)) -> &[u8] {
        &self.src[start..end]
    }

    fn opt(&self, node: Option<Node<'_>>, out: &mut Vec<u8>) {
        match node {
            Some(n) => self.node(&n, out),
            None => out.extend_from_slice(b"nil;"),
        }
    }

    fn each<'pr>(&self, nodes: impl Iterator<Item = Node<'pr>>, out: &mut Vec<u8>) {
        for n in nodes {
            self.node(&n, out);
        }
    }

    fn list<'pr>(&self, tag: &[u8], nodes: impl Iterator<Item = Node<'pr>>, out: &mut Vec<u8>) {
        out.extend_from_slice(tag);
        out.push(b'(');
        self.each(nodes, out);
        out.push(b')');
    }

    /// A body (`then`/`else` branch, `when` body): `nil`, its statement,
    /// or a `begin` of its statements.
    fn stmts(&self, stmts: Option<StatementsNode<'_>>, out: &mut Vec<u8>) {
        self.opt(stmts.map(|s| s.as_node()), out);
    }

    /// Opens a literal block (`block`/`numblock`/`itblock`) and returns the
    /// parameters as Parser has them.
    fn block_open<'pr>(&self, params: Option<Node<'pr>>, out: &mut Vec<u8>) -> Option<Node<'pr>> {
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() => {
                out.extend_from_slice(b"numblock(");
                Some(p)
            }
            Some(p) if p.as_it_parameters_node().is_some() => {
                if self.ruby34 {
                    out.extend_from_slice(b"itblock(");
                } else {
                    out.extend_from_slice(b"block(");
                }
                None
            }
            p => {
                out.extend_from_slice(b"block(");
                p
            }
        }
    }

    /// A call-like node (`send`, `super`, `yield`): receiver and name when
    /// it has them, arguments with the block argument last, wrapped in its
    /// literal block.
    fn call(
        &self,
        tag: &[u8],
        receiver: Option<Option<Node<'_>>>,
        name: Option<&[u8]>,
        args: Option<ArgumentsNode<'_>>,
        block: Option<Node<'_>>,
        out: &mut Vec<u8>,
    ) {
        let blk = block.as_ref().and_then(|b| b.as_block_node());
        let params = blk.as_ref().map(|b| self.block_open(b.parameters(), out));
        out.extend_from_slice(tag);
        if let Some(r) = receiver {
            self.opt(r, out);
        }
        if let Some(n) = name {
            push_bytes(out, n);
        }
        if let Some(a) = args {
            self.each(a.arguments().iter(), out);
        }
        if let Some(b) = block.filter(|b| b.as_block_argument_node().is_some()) {
            self.node(&b, out);
        }
        out.push(b')');
        if let (Some(b), Some(p)) = (blk, params) {
            self.opt(p, out);
            self.opt(b.body(), out);
            out.push(b')');
        }
    }

    fn node(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        if self.whitequark
            && let Some(c) = node.as_call_node()
            && let Some((operand, lit)) = super::util::signed_numeric_operand(&c)
        {
            if c.name().as_slice() == b"-@" {
                self.negated
                    .borrow_mut()
                    .insert(lit.location().start() as usize);
            }
            return self.node(&operand, out);
        }
        if let Some(c) = node.as_call_node() {
            let tag: &[u8] = if c.is_safe_navigation() {
                b"csend("
            } else {
                b"send("
            };
            let name = c.name();
            let args = c.arguments();
            self.call(
                tag,
                Some(c.receiver()),
                Some(name.as_slice()),
                args,
                c.block(),
                out,
            );
            return;
        }
        if let Some(s) = node.as_super_node() {
            self.call(b"super(", None, None, s.arguments(), s.block(), out);
            return;
        }
        if let Some(s) = node.as_forwarding_super_node() {
            let block = s.block().map(|b| b.as_node());
            self.call(b"zsuper(", None, None, None, block, out);
            return;
        }
        if let Some(y) = node.as_yield_node() {
            self.call(b"yield(", None, None, y.arguments(), None, out);
            return;
        }
        if let Some(l) = node.as_lambda_node() {
            let params = self.block_open(l.parameters(), out);
            out.extend_from_slice(b"send(nil;");
            push_bytes(out, b"lambda");
            out.push(b')');
            self.opt(params, out);
            self.opt(l.body(), out);
            out.push(b')');
            return;
        }
        if let Some(p) = node.as_block_parameters_node() {
            out.extend_from_slice(b"args(");
            self.opt(p.parameters().map(|p| p.as_node()), out);
            self.each(p.locals().iter(), out);
            out.push(b')');
            return;
        }
        if let Some(p) = node.as_parameters_node() {
            out.extend_from_slice(b"params(");
            self.each(p.requireds().iter(), out);
            self.each(p.optionals().iter(), out);
            // `|a,|` is `|a|` in Parser.
            if let Some(r) = p.rest().filter(|r| r.as_implicit_rest_node().is_none()) {
                self.node(&r, out);
            }
            self.each(p.posts().iter(), out);
            self.each(p.keywords().iter(), out);
            if let Some(r) = p.keyword_rest() {
                self.node(&r, out);
            }
            if let Some(b) = p.block() {
                self.node(&b, out);
            }
            out.push(b')');
            return;
        }
        if let Some(p) = node.as_numbered_parameters_node() {
            out.extend_from_slice(b"numargs");
            out.push(p.maximum());
            return;
        }
        if node.as_it_local_variable_read_node().is_some() && !self.ruby34 {
            out.extend_from_slice(b"send(nil;");
            push_bytes(out, b"it");
            out.push(b')');
            return;
        }
        if let Some(n) = node.as_and_node() {
            out.extend_from_slice(b"and(");
            self.node(&n.left(), out);
            self.node(&n.right(), out);
            out.push(b')');
            return;
        }
        if let Some(n) = node.as_or_node() {
            out.extend_from_slice(b"or(");
            self.node(&n.left(), out);
            self.node(&n.right(), out);
            out.push(b')');
            return;
        }
        if let Some(p) = node.as_parentheses_node() {
            out.extend_from_slice(b"begin(");
            if let Some(b) = p.body() {
                match b.as_statements_node() {
                    Some(s) => self.each(s.body().iter(), out),
                    None => self.node(&b, out),
                }
            }
            out.push(b')');
            return;
        }
        if let Some(s) = node.as_statements_node() {
            let body = s.body();
            if body.len() == 1 {
                self.each(body.iter(), out);
            } else {
                self.list(b"begin", body.iter(), out);
            }
            return;
        }
        if let Some(b) = node.as_begin_node().filter(|b| {
            b.rescue_clause().is_none() && b.else_clause().is_none() && b.ensure_clause().is_none()
        }) {
            out.extend_from_slice(b"kwbegin(");
            if let Some(s) = b.statements() {
                self.each(s.body().iter(), out);
            }
            out.push(b')');
            return;
        }
        if let Some(n) = node.as_if_node() {
            out.extend_from_slice(b"if(");
            self.node(&n.predicate(), out);
            self.stmts(n.statements(), out);
            match n.subsequent() {
                Some(s) => match s.as_else_node() {
                    Some(e) => self.stmts(e.statements(), out),
                    None => self.node(&s, out),
                },
                None => self.opt(None, out),
            }
            out.push(b')');
            return;
        }
        if let Some(n) = node.as_unless_node() {
            out.extend_from_slice(b"if(");
            self.node(&n.predicate(), out);
            self.stmts(n.else_clause().and_then(|e| e.statements()), out);
            self.stmts(n.statements(), out);
            out.push(b')');
            return;
        }
        if let Some(n) = node.as_case_node() {
            out.extend_from_slice(b"case(");
            self.opt(n.predicate(), out);
            self.each(n.conditions().iter(), out);
            self.stmts(n.else_clause().and_then(|e| e.statements()), out);
            out.push(b')');
            return;
        }
        if let Some(n) = node.as_when_node() {
            out.extend_from_slice(b"when(");
            self.each(n.conditions().iter(), out);
            self.stmts(n.statements(), out);
            out.push(b')');
            return;
        }
        let negate = self
            .negated
            .borrow()
            .contains(&(node.location().start() as usize));
        if let Some(n) = node.as_integer_node() {
            out.extend_from_slice(b"int");
            int_bytes_signed(&n.value(), negate, out);
            return;
        }
        if let Some(n) = node.as_float_node() {
            out.extend_from_slice(b"float");
            f64_bytes(if negate { -n.value() } else { n.value() }, out);
            return;
        }
        if let Some(n) = node.as_rational_node() {
            out.extend_from_slice(b"rational");
            int_bytes_signed(&n.numerator(), negate, out);
            int_bytes(&n.denominator(), out);
            return;
        }
        if let Some(n) = node.as_imaginary_node() {
            // `Complex#==` compares the parts numerically (`1i == 1.0i`).
            let v = n.numeric();
            let value = if let Some(i) = v.as_integer_node() {
                int_f64(&i.value())
            } else if let Some(f) = v.as_float_node() {
                f.value()
            } else if let Some(r) = v.as_rational_node() {
                int_f64(&r.numerator()) / int_f64(&r.denominator())
            } else {
                self.generic(node, out);
                return;
            };
            out.extend_from_slice(b"complex");
            f64_bytes(if negate { -value } else { value }, out);
            return;
        }
        if let Some(n) = node.as_source_line_node() {
            out.extend_from_slice(b"int+");
            let line = self.src[..span(&n.location()).0]
                .iter()
                .filter(|&&b| b == b'\n')
                .count() as u32
                + 1;
            out.extend_from_slice(&line.to_le_bytes());
            out.push(b';');
            return;
        }
        if let Some(s) = node.as_string_node() {
            self.string(&s, interpolates(self.opening(s.opening_loc())), out);
            return;
        }
        if let Some(s) = node.as_x_string_node() {
            out.extend_from_slice(b"xstr(");
            self.str_parts(span(&s.content_loc()), s.unescaped(), true, out);
            out.push(b')');
            return;
        }
        if let Some(s) = node.as_interpolated_string_node() {
            let interp = interpolates(self.opening(s.opening_loc()));
            out.extend_from_slice(b"dstr(");
            self.dstr_parts(s.parts(), interp, out);
            out.push(b')');
            return;
        }
        if let Some(s) = node.as_interpolated_x_string_node() {
            out.extend_from_slice(b"xstr(");
            self.dstr_parts(s.parts(), true, out);
            out.push(b')');
            return;
        }
        if let Some(s) = node.as_symbol_node() {
            out.extend_from_slice(b"sym");
            push_bytes(out, s.unescaped());
            return;
        }
        if let Some(s) = node.as_interpolated_symbol_node() {
            self.list(b"dsym", s.parts().iter(), out);
            return;
        }
        if let Some(r) = node.as_regular_expression_node() {
            self.regexp(r.opening_loc(), r.content_loc(), r.closing_loc(), out);
            return;
        }
        if let Some(r) = node.as_match_last_line_node() {
            out.extend_from_slice(b"match_current_line(");
            self.regexp(r.opening_loc(), r.content_loc(), r.closing_loc(), out);
            out.push(b')');
            return;
        }
        if let Some(r) = node.as_interpolated_regular_expression_node() {
            self.list(b"dregexp", r.parts().iter(), out);
            self.regopt(r.closing_loc(), out);
            return;
        }
        if let Some(r) = node.as_interpolated_match_last_line_node() {
            out.extend_from_slice(b"match_current_line(");
            self.list(b"dregexp", r.parts().iter(), out);
            self.regopt(r.closing_loc(), out);
            out.push(b')');
            return;
        }
        if let Some(a) = node.as_array_node() {
            self.list(b"array", a.elements().iter(), out);
            return;
        }
        if let Some(h) = node.as_hash_node() {
            self.list(b"hash", h.elements().iter(), out);
            return;
        }
        if let Some(h) = node.as_keyword_hash_node() {
            self.list(b"hash", h.elements().iter(), out);
            return;
        }
        if let Some(a) = node.as_assoc_node() {
            out.extend_from_slice(b"pair(");
            self.node(&a.key(), out);
            self.node(&a.value(), out);
            out.push(b')');
            return;
        }
        if let Some(i) = node.as_implicit_node() {
            self.node(&i.value(), out);
            return;
        }
        if let Some(d) = node.as_defined_node() {
            out.extend_from_slice(b"defined(");
            self.node(&d.value(), out);
            out.push(b')');
            return;
        }
        self.generic(node, out);
    }

    fn opening(&self, loc: Option<Location<'_>>) -> &[u8] {
        loc.map_or(b"", |l| self.text(span(&l)))
    }

    /// A string literal: a `str`, or a `dstr` of one `str` per line.
    fn string(&self, s: &StringNode<'_>, interp: bool, out: &mut Vec<u8>) {
        let value = s.unescaped();
        match self.lines(span(&s.content_loc()), value, interp) {
            Some(lines) if lines.len() > 1 => {
                out.extend_from_slice(b"dstr(");
                for l in lines {
                    out.extend_from_slice(b"str");
                    push_bytes(out, l);
                }
                out.push(b')');
            }
            Some(_) => {
                out.extend_from_slice(b"str");
                push_bytes(out, value);
            }
            None => self.unsplit(span(&s.content_loc()), value, out),
        }
    }

    /// The `str` children a string part contributes to its `dstr`.
    fn str_parts(&self, content: (usize, usize), value: &[u8], interp: bool, out: &mut Vec<u8>) {
        match self.lines(content, value, interp) {
            Some(lines) => {
                for l in lines {
                    out.extend_from_slice(b"str");
                    push_bytes(out, l);
                }
            }
            None => self.unsplit(content, value, out),
        }
    }

    /// The parts of an interpolated string: content without its own quotes
    /// (heredoc lines, the text around `#{}`) is split into the `dstr`
    /// itself; a quoted literal (`"a" "b"`) is a child of its own.
    fn dstr_parts(&self, parts: NodeList<'_>, interp: bool, out: &mut Vec<u8>) {
        for part in parts.iter() {
            match part.as_string_node() {
                Some(p) if p.opening_loc().is_none() => {
                    self.str_parts(span(&p.content_loc()), p.unescaped(), interp, out);
                }
                _ => self.node(&part, out),
            }
        }
    }

    /// A string whose per-line split is not reconstructed: equal only to
    /// the same source and value.
    fn unsplit(&self, content: (usize, usize), value: &[u8], out: &mut Vec<u8>) {
        out.extend_from_slice(b"strlines");
        push_bytes(out, value);
        push_bytes(out, self.text(content));
    }

    /// Parser's per-line values of a string's content: the whole value for
    /// content on one source line; otherwise the value split after each
    /// line break, when every source line break (but a `\` line
    /// continuation in an interpolating literal) is one in the value and
    /// escapes add none; `None` otherwise.
    fn lines<'v>(
        &self,
        content: (usize, usize),
        value: &'v [u8],
        interp: bool,
    ) -> Option<Vec<&'v [u8]>> {
        let content = self.text(content);
        let inner = content.strip_suffix(b"\n").unwrap_or(content);
        if !inner.contains(&b'\n') {
            // One source line: a single `str`, whatever its escapes.
            return Some(vec![value]);
        }
        let mut breaks = 0;
        for (i, &b) in content.iter().enumerate() {
            if b != b'\n' {
                continue;
            }
            let mut j = i;
            if j > 0 && content[j - 1] == b'\r' {
                j -= 1;
            }
            let slashes = content[..j]
                .iter()
                .rev()
                .take_while(|&&c| c == b'\\')
                .count();
            if !(interp && slashes % 2 == 1) {
                breaks += 1;
            }
        }
        if value.iter().filter(|&&b| b == b'\n').count() != breaks {
            return None;
        }
        if value.is_empty() {
            return Some(vec![value]);
        }
        Some(value.split_inclusive(|&b| b == b'\n').collect())
    }

    fn regexp(
        &self,
        opening: Location<'_>,
        content: Location<'_>,
        closing: Location<'_>,
        out: &mut Vec<u8>,
    ) {
        out.extend_from_slice(b"regexp");
        let content = self.text(span(&content));
        if self.text(span(&opening)) == b"/" {
            // Parser drops the backslash of an escaped `/` delimiter.
            let mut s = Vec::with_capacity(content.len());
            let mut i = 0;
            while i < content.len() {
                if content[i] == b'\\' && i + 1 < content.len() {
                    if content[i + 1] != b'/' {
                        s.push(b'\\');
                    }
                    s.push(content[i + 1]);
                    i += 2;
                } else {
                    s.push(content[i]);
                    i += 1;
                }
            }
            push_bytes(out, &s);
        } else {
            push_bytes(out, content);
        }
        self.regopt(closing, out);
    }

    /// Regexp options, as Parser's sorted `regopt`.
    fn regopt(&self, closing: Location<'_>, out: &mut Vec<u8>) {
        let text = self.text(span(&closing));
        let mut opts = text.get(1..).unwrap_or_default().to_vec();
        opts.sort_unstable();
        push_bytes(out, &opts);
    }

    /// Any other node: its type, its children and the source between them
    /// (a placeholder for each child; whitespace, `;` and comments
    /// dropped).
    fn generic(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        let mut h = DefaultHasher::new();
        std::mem::discriminant(node).hash(&mut h);
        out.push(0);
        out.extend_from_slice(&h.finish().to_le_bytes());
        let mut kids = Children {
            depth: 0,
            nodes: vec![],
        };
        kids.visit(node);
        let (start, end) = span(&node.location());
        let mut cut: Vec<(usize, usize)> = kids.nodes.iter().map(|k| span(&k.location())).collect();
        cut.sort_unstable();
        let mut own = vec![];
        let push_text = |from: usize, to: usize, own: &mut Vec<u8>| {
            for i in from..to {
                let b = self.src[i];
                if b.is_ascii_whitespace()
                    || b == b';'
                    || self.comments.iter().any(|&(s, e)| s <= i && i < e)
                {
                    continue;
                }
                own.push(b);
            }
        };
        let mut pos = start;
        for (s, e) in cut {
            if s > pos {
                push_text(pos, s.min(end), &mut own);
            }
            own.push(1);
            pos = pos.max(e);
        }
        if end > pos {
            push_text(pos, end, &mut own);
        }
        push_bytes(out, &own);
        out.push(b'(');
        self.each(kids.nodes.into_iter(), out);
        out.push(b')');
    }
}

/// Whether a string literal's opening interpolates (`'`, `%q` and quoted
/// heredoc identifiers do not).
fn interpolates(opening: &[u8]) -> bool {
    !(opening.starts_with(b"'")
        || opening.starts_with(b"%q")
        || (opening.starts_with(b"<<") && opening.contains(&b'\'')))
}

fn int_bytes(value: &ruby_prism::Integer<'_>, out: &mut Vec<u8>) {
    int_bytes_signed(value, false, out);
}

/// [`int_bytes`] of the value, negated when `negate`.
fn int_bytes_signed(value: &ruby_prism::Integer<'_>, negate: bool, out: &mut Vec<u8>) {
    let (neg, digits) = value.to_u32_digits();
    let neg = neg != negate;
    let mut digits = digits.to_vec();
    while digits.len() > 1 && digits.last() == Some(&0) {
        digits.pop();
    }
    let zero = digits.iter().all(|&d| d == 0);
    out.push(if neg && !zero { b'-' } else { b'+' });
    for d in digits {
        out.extend_from_slice(&d.to_le_bytes());
    }
    out.push(b';');
}

fn int_f64(value: &ruby_prism::Integer<'_>) -> f64 {
    let (neg, digits) = value.to_u32_digits();
    let v = digits
        .iter()
        .rev()
        .fold(0.0, |acc, &d| acc * 4_294_967_296.0 + f64::from(d));
    if neg { -v } else { v }
}

/// A float's value (`-0.0 == 0.0`).
fn f64_bytes(v: f64, out: &mut Vec<u8>) {
    let v = if v == 0.0 { 0.0 } else { v };
    out.extend_from_slice(&v.to_bits().to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offsets(code: &str) -> Vec<(usize, usize)> {
        offsets_engine(code, false)
    }

    fn offsets_engine(code: &str, whitequark: bool) -> Vec<(usize, usize)> {
        let parse = ruby_prism::parse(code.as_bytes());
        let index = crate::cops::nodes::NodeIndex::build(&parse.node());
        let ifs = index.of(crate::cops::nodes::Kind::IfNode).map(|(_, n)| n);
        let mut v: Vec<_> = check(code.as_bytes(), &parse, ifs, true, whitequark)
            .iter()
            .map(|o| (o.begin, o.end))
            .collect();
        v.sort();
        v
    }

    fn dup(a: &str, b: &str) -> bool {
        !offsets(&format!("if {a}\nelsif {b}\nend\n")).is_empty()
    }

    #[test]
    fn spaced_signs_fold_under_whitequark() {
        let wq = |a: &str, b: &str| {
            !offsets_engine(&format!("if {a}\nelsif {b}\nend\n"), true).is_empty()
        };
        assert!(wq("x == - 1", "x == -1"));
        assert!(wq("x == + 1.5", "x == 1.5"));
        assert!(wq("x == - 1r", "x == -1r"));
        assert!(wq("x == - 1.abs", "x == -1.abs"));
        assert!(!wq("x == - 1", "x == 1"));
        assert!(!wq("x == - -1", "x == 1"));
        assert!(!dup("x == - 1", "x == -1"));
        assert!(!dup("x == - 1.abs", "x == -1.abs"));
    }

    #[test]
    fn repeated_conditions() {
        assert_eq!(
            offsets("if x == 1\nelsif x == 2\nelsif x == 1\nelsif x == 2\nend\n"),
            vec![(29, 35), (42, 48)]
        );
        assert!(offsets("if x == 1\nelsif x == 1 && x == 2\nend\n").is_empty());
    }

    #[test]
    fn structural_equality() {
        assert!(dup("foo(a: 1)", "foo :a => 1"));
        assert!(dup("x and y", "x && y"));
        assert!(dup("'a'", "\"a\""));
        assert!(dup("0x10", "16"));
        assert!(dup("1i", "1.0i"));
        assert!(!dup("(x)", "x"));
        assert!(!dup("__LINE__", "__LINE__"));
        assert!(!dup("1..2", "1...2"));
        assert!(!dup("(1..)", "(..1)"));
        assert!(dup("1..2", "1 .. 2 # c"));
        assert!(dup("lambda { b }", "-> { b }"));
        assert!(dup("lambda { |x| x }", "->(x) { x }"));
        assert!(dup("foo { |x| x }", "foo { |x,| x }"));
        assert!(dup("/a/mi", "%r{a}im"));
        assert!(dup("/\\//", "%r{/}"));
        assert!(dup("(a ? b : c)", "(if a then b else c end)"));
        assert!(dup("begin; a; end", "begin\n a\nend"));
        assert!(dup("yield(1)", "yield 1"));
    }

    #[test]
    fn strings_split_per_line() {
        assert!(!dup("\"a\nb\"", "\"a\\nb\""));
        assert!(dup("\"a\nb\"", "'a\nb'"));
        assert!(dup("\"a\\\nb\"", "\"ab\""));
        assert!(!dup("'a\\\nb'", "'ab'"));
        assert!(dup("x == <<~A\n  a\n  b\nA", "x == <<-B\na\nb\nB"));
        assert!(!dup("x == \"a\nb\" \"c\"", "x == \"a\nbc\""));
        assert!(dup("x == <<~A\n  foo\nA", "x == \"foo\\n\""));
    }

    #[test]
    fn else_if_continues_the_chain() {
        assert_eq!(offsets("if a\nelse\n  if a\n  end\nend\n").len(), 1);
        assert_eq!(offsets("if a\nelse\n  b if a\nend\n").len(), 1);
        assert!(offsets("if a\nelse\n  b\n  b if a\nend\n").is_empty());
        assert!(offsets("if a\nelse\n  a ? 1 : 2\nend\n").is_empty());
        assert!(offsets("unless a\nelse\n  b if a\nend\n").is_empty());
    }
}
