//! `Layout/EmptyLineAfterGuardClause`, matched on Prism's AST.
//!
//! Upstream's `on_if` only gets past `correct_style?` for a Parser `if`
//! (Prism `IfNode`/`UnlessNode`, ternaries included) whose parent is a
//! `begin`/`kwbegin` and that has a right sibling: in Prism terms, an
//! element of a `StatementsNode` with two or more statements that is not
//! the last one. Every other `if` returns there without side effects, so
//! only those are checked. Parser shapes reproduced:
//!
//! * `if_branch` is the `if`'s (or `unless`'s) statements: `nil` when there
//!   are none, the statement itself when there is one, and a `begin` of
//!   them when there are more; parentheses are a `begin` too.
//! * `guard_clause?` is `(send nil? {:raise :fail} ...)` (a call with a
//!   literal block is a Parser `block`), `return`, `break` or `next`, on one
//!   line, or an `and`/`or` whose right-hand side is one.
//! * `last_heredoc_argument` follows Parser's children: a call's arguments
//!   (a `&blk` included) left to right, then its receiver; `return`'s
//!   wrapped arguments (a leading parenthesized one stands for its
//!   statements, the rest dropped); a block only looks at its call's
//!   receiver (its block arguments can't hold a heredoc); `begin`s unwrap
//!   to their first child; a nested `if` with no `if_branch` raises
//!   `NoMethodError` (reported as a cop error, as Commissioner does).
//!   `children.last` of a nested `if`'s branch is reproduced for the common
//!   node kinds (calls, blocks, assignments, `and`/`or`, `return`, arrays,
//!   `if`/`unless`, ...); rarer ones count as holding no heredoc.
//! * `heredoc_body` runs from the first part (or the closing, when empty)
//!   to the closing's line start; `heredoc_end` is Prism's closing without
//!   its line break.
//!
//! No tokens: `processed_source[line]` is `Buffer#source_lines`, cut at
//! `__END__` (consulting tokens) only in files with such a line. A guard
//! clause has a right sibling, so the lines it looks at are at or before
//! the last token's line; they can only reach a `__END__` line there when
//! it is the data marker (cut here as upstream), or a `__END__` line of a
//! heredoc or `=begin` block after the last token, which is not reproduced.
//! Indexing past the lines is `nil.blank?`, a `NoMethodError` reported as a
//! cop error. `blank?` is `empty? || lstrip.empty?` (NUL counts as space).

use super::nodes::Kind;
use super::util::{column, line_end_of, line_start_of, line0, literal_block, parser_args};
use crate::corrector::Corrector;
use crate::directives::{Comment, DirectiveComment};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Node, StatementsNode, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/EmptyLineAfterGuardClause";

const MSG: &str = "Add empty line after guard clause.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyLineAfterGuardClause),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (g01-g02, 21 offenses), 10 corpus variants (6616 offenses), rubocop spec suite (219; -a/-A mini corpus 240), --preview disabling it; edge cases at TargetRubyVersion 2.7 and 3.4 (heredoc guards in args/receivers/blocks/parens/conditions, and/or guards, directive and simplecov comments, ternaries, numblock/itblock, &., __END__, CRLF, ISO-8859-1, Shift_JIS, binary, NoMethodError on a branchless nested if); no options",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyLineAfterGuardClause;

struct Configured;

impl super::NativeCop for EmptyLineAfterGuardClause {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No options of its own; `Severity` and `AutoCorrect` are the runner's.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        // `comment_index`: the last comment starting on each line.
        let mut comments = HashMap::new();
        for c in crate::directives::comments(file.parse) {
            comments.insert(line0(src, c.begin), c);
        }
        // `ProcessedSource#lines`: up to the data marker.
        let nlines = match file.parse.data_loc() {
            Some(d) => line0(src, d.start() as usize),
            None => src.line_count(),
        };
        let mut v = Checker {
            src,
            comments,
            nlines,
            offenses: vec![],
            seen: HashSet::new(),
            errors: vec![],
        };
        // The old walk's `visit_statements_node`: each `if`/`unless` in a
        // `StatementsNode` with a right sibling (the next node in preorder
        // after its subtree, when it has the same parent), in preorder.
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]) {
            let Some(parent) = nodes.parent(id) else {
                continue;
            };
            if nodes.kind(parent) != Kind::StatementsNode {
                continue;
            }
            let next = nodes.subtree(id).end;
            if next as usize >= nodes.len() || nodes.parent(next) != Some(parent) {
                continue;
            }
            let el = nodes.node(id);
            let start = el.location().start() as usize;
            if let Err(Raised(m)) = v.on_if(el, nodes.node(next)) {
                v.errors.push((start, m));
            }
        }
        for (byte, message) in v.errors {
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line0(src, byte) as u64 + 1),
                column: Some(column(src, byte) as u64),
                class: "NoMethodError".into(),
                message,
            });
        }
        v.offenses
    }
}

/// A Parser child: `nil`, a non-node value (a symbol, a string, ...), a
/// node, or the `begin` of two or more statements (a `StatementsNode`).
enum PVal<'pr> {
    Nil,
    Other,
    Node(Node<'pr>),
    Begin(Vec<Node<'pr>>),
}

/// A copy of a Prism node handle (Prism nodes are pointers into the parse
/// result without `Drop`, but not `Clone`).
fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the parse
    // result's lifetime and has no `Drop`; a bitwise copy is another handle.
    unsafe { std::ptr::read(n) }
}

/// The Parser node for a list of statements.
fn stmts_val<'pr>(s: Option<StatementsNode<'pr>>) -> PVal<'pr> {
    let Some(s) = s else {
        return PVal::Nil;
    };
    let mut v: Vec<Node<'pr>> = s.body().iter().collect();
    match v.len() {
        0 => PVal::Nil,
        1 => PVal::Node(v.remove(0)),
        _ => PVal::Begin(v),
    }
}

/// The Parser node for a body (`StatementsNode`, or an implicit `BeginNode`
/// holding a `rescue`/`ensure`).
fn body_val<'pr>(body: Option<Node<'pr>>) -> PVal<'pr> {
    match body {
        None => PVal::Nil,
        Some(b) => match b.as_statements_node() {
            Some(s) => stmts_val(Some(s)),
            None => PVal::Node(b),
        },
    }
}

fn opt_val<'pr>(n: Option<Node<'pr>>) -> PVal<'pr> {
    n.map_or(PVal::Nil, PVal::Node)
}

/// A Parser `if` node.
fn is_if(n: &Node<'_>) -> bool {
    n.as_if_node().is_some() || n.as_unless_node().is_some()
}

/// `IfNode#if_branch`.
fn if_branch<'pr>(n: &Node<'pr>) -> PVal<'pr> {
    if let Some(i) = n.as_if_node() {
        stmts_val(i.statements())
    } else if let Some(u) = n.as_unless_node() {
        stmts_val(u.statements())
    } else {
        PVal::Nil
    }
}

fn condition<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(i) = n.as_if_node() {
        Some(i.predicate())
    } else {
        n.as_unless_node().map(|u| u.predicate())
    }
}

/// `{(send nil? {:raise :fail} ...) return break next}`.
fn guard_match(n: &Node<'_>) -> bool {
    if let Some(c) = n.as_call_node() {
        return c.receiver().is_none()
            && matches!(c.name().as_slice(), b"raise" | b"fail")
            && literal_block(&c).is_none();
    }
    n.as_return_node().is_some() || n.as_break_node().is_some() || n.as_next_node().is_some()
}

/// The children of a Parser `begin` (parentheses or statements).
fn begin_children<'pr>(v: &PVal<'pr>) -> Option<Vec<Node<'pr>>> {
    match v {
        PVal::Begin(v) => Some(v.iter().map(dup).collect()),
        PVal::Node(n) => {
            let p = n.as_parentheses_node()?;
            Some(match p.body() {
                None => vec![],
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().collect(),
                    None => vec![b],
                },
            })
        }
        _ => None,
    }
}

/// `StrNode#heredoc?`: a string or xstring opened with `<<`.
fn is_heredoc(n: &Node<'_>) -> bool {
    let opening = if let Some(s) = n.as_string_node() {
        s.opening_loc()
    } else if let Some(s) = n.as_interpolated_string_node() {
        s.opening_loc()
    } else if let Some(s) = n.as_x_string_node() {
        Some(s.opening_loc())
    } else {
        n.as_interpolated_x_string_node().map(|s| s.opening_loc())
    };
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

/// A heredoc's `heredoc_body` begin, and its `heredoc_end` (the closing,
/// without the line break).
fn heredoc_locs(n: &Node<'_>) -> (usize, usize, usize) {
    let (body, closing) = if let Some(s) = n.as_string_node() {
        (Some(s.content_loc().start()), s.closing_loc().unwrap())
    } else if let Some(s) = n.as_interpolated_string_node() {
        (
            s.parts().iter().next().map(|p| p.location().start()),
            s.closing_loc().unwrap(),
        )
    } else if let Some(s) = n.as_x_string_node() {
        (Some(s.content_loc().start()), s.closing_loc())
    } else {
        let s = n.as_interpolated_x_string_node().unwrap();
        (
            s.parts().iter().next().map(|p| p.location().start()),
            s.closing_loc(),
        )
    };
    let (cb, ce) = (closing.start() as usize, closing.end() as usize);
    let raw = closing.as_slice();
    let mut end = ce;
    if raw.ends_with(b"\n") {
        end -= 1;
        if raw[..raw.len() - 1].ends_with(b"\r") {
            end -= 1;
        }
    }
    (body.map_or(cb, |b| b as usize), cb, end)
}

/// Whether a strict descendant of `n` is a heredoc.
fn heredoc_in_descendants(n: &Node<'_>) -> bool {
    struct Finder {
        entered: usize,
        found: bool,
    }
    impl<'pr> Visit<'pr> for Finder {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.enter(&node);
        }
        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            self.enter(&node);
        }
    }
    impl Finder {
        fn enter(&mut self, node: &Node<'_>) {
            if self.entered > 0 && is_heredoc(node) {
                self.found = true;
            }
            self.entered += 1;
        }
    }
    let mut f = Finder {
        entered: 0,
        found: false,
    };
    f.visit(n);
    f.found
}

/// `arguments` for the node classes that respond to it, as Parser
/// children; `None` for the others.
fn parser_arguments<'pr>(n: &Node<'pr>) -> Option<Vec<PVal<'pr>>> {
    let nodes = |v: Vec<Node<'pr>>| v.into_iter().map(PVal::Node).collect();
    if let Some(c) = n.as_call_node() {
        // A literal block is a Parser block: its arguments are `args`
        // children, which never hold a heredoc.
        if literal_block(&c).is_some() {
            return Some(vec![]);
        }
        return Some(nodes(parser_args(c.arguments(), c.block())));
    }
    if let Some(s) = n.as_super_node() {
        if s.block().is_some_and(|b| b.as_block_node().is_some()) {
            return Some(vec![]);
        }
        return Some(nodes(parser_args(s.arguments(), s.block())));
    }
    if n.as_forwarding_super_node().is_some()
        || n.as_lambda_node().is_some()
        || n.as_def_node().is_some()
    {
        return Some(vec![]);
    }
    if let Some(y) = n.as_yield_node() {
        return Some(nodes(parser_args(y.arguments(), None)));
    }
    if let Some(d) = n.as_defined_node() {
        return Some(vec![PVal::Node(d.value())]);
    }
    let wrapped = if let Some(r) = n.as_return_node() {
        r.arguments()
    } else if let Some(b) = n.as_break_node() {
        b.arguments()
    } else {
        n.as_next_node()?.arguments()
    };
    // `WrappedArguments#arguments`.
    let children = parser_args(wrapped, None);
    if let Some(first) = children.first()
        && let Some(inner) = begin_children(&PVal::Node(dup(first)))
    {
        return Some(nodes(inner));
    }
    Some(nodes(children))
}

/// `receiver` for a node with `arguments`.
fn parser_receiver<'pr>(n: &Node<'pr>) -> PVal<'pr> {
    if let Some(c) = n.as_call_node() {
        return opt_val(c.receiver());
    }
    if let Some(d) = n.as_def_node() {
        return opt_val(d.receiver());
    }
    PVal::Nil
}

/// `children.last` of a Parser node, for the node kinds where it can lead
/// to a heredoc.
fn parser_last_child<'pr>(n: &Node<'pr>) -> PVal<'pr> {
    let last = |v: Vec<Node<'pr>>| v.last().map(dup).map_or(PVal::Nil, PVal::Node);
    if let Some(c) = n.as_call_node() {
        if let Some(b) = literal_block(&c) {
            return body_val(b.body());
        }
        let args = parser_args(c.arguments(), c.block());
        // A call without arguments ends with its method name.
        return args.last().map(dup).map_or(PVal::Other, PVal::Node);
    }
    if let Some(ch) = begin_children(&PVal::Node(dup(n))) {
        return last(ch);
    }
    macro_rules! value_of {
        ($($m:ident),*) => {
            $(if let Some(w) = n.$m() { return PVal::Node(w.value()); })*
        };
    }
    value_of!(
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
        as_multi_write_node,
        as_defined_node,
        as_assoc_node
    );
    if let Some(a) = n.as_and_node() {
        return PVal::Node(a.right());
    }
    if let Some(o) = n.as_or_node() {
        return PVal::Node(o.right());
    }
    if let Some(r) = n.as_return_node() {
        return last(parser_args(r.arguments(), None));
    }
    if let Some(b) = n.as_break_node() {
        return last(parser_args(b.arguments(), None));
    }
    if let Some(x) = n.as_next_node() {
        return last(parser_args(x.arguments(), None));
    }
    if let Some(y) = n.as_yield_node() {
        return last(parser_args(y.arguments(), None));
    }
    if let Some(s) = n.as_super_node() {
        if let Some(b) = s.block().and_then(|b| b.as_block_node()) {
            return body_val(b.body());
        }
        return last(parser_args(s.arguments(), s.block()));
    }
    if let Some(s) = n.as_forwarding_super_node() {
        return match s.block() {
            Some(b) => body_val(b.body()),
            None => PVal::Nil,
        };
    }
    if let Some(i) = n.as_if_node() {
        return match i.subsequent() {
            None => PVal::Nil,
            Some(s) => match s.as_else_node() {
                Some(e) => stmts_val(e.statements()),
                None => PVal::Node(s),
            },
        };
    }
    if let Some(u) = n.as_unless_node() {
        return stmts_val(u.statements());
    }
    if let Some(a) = n.as_array_node() {
        return last(a.elements().iter().collect());
    }
    if let Some(s) = n.as_splat_node() {
        return opt_val(s.expression());
    }
    if let Some(s) = n.as_assoc_splat_node() {
        return opt_val(s.value());
    }
    if let Some(b) = n.as_block_argument_node() {
        return opt_val(b.expression());
    }
    if let Some(w) = n.as_while_node() {
        return stmts_val(w.statements());
    }
    if let Some(w) = n.as_until_node() {
        return stmts_val(w.statements());
    }
    if let Some(l) = n.as_lambda_node() {
        return body_val(l.body());
    }
    if let Some(d) = n.as_def_node() {
        return body_val(d.body());
    }
    PVal::Other
}

struct Checker<'a> {
    src: &'a SourceFile,
    /// `comment_index`, by 0-based line.
    comments: HashMap<usize, Comment>,
    /// The number of `processed_source.lines`.
    nlines: usize,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
    /// `NoMethodError`s: the byte of the `if` whose `on_if` raised.
    errors: Vec<(usize, String)>,
}

/// An upstream `NoMethodError`, by its message.
struct Raised(String);

impl Checker<'_> {
    fn on_if<'pr>(&mut self, node: &Node<'pr>, sibling: &Node<'pr>) -> Result<(), Raised> {
        // correct_style?
        if !self.guard_clause(&if_branch(node)) {
            return Ok(());
        }
        if is_if(sibling) && self.contains_guard_clause(sibling) {
            return Ok(());
        }
        // multiple_statements_on_line?
        let loc = node.location();
        let last0 = line0(self.src, loc.end() as usize);
        if last0 == line0(self.src, sibling.location().start() as usize) {
            return Ok(());
        }
        if self.modifier_form(node)
            && let Some(h) = self.last_heredoc_argument(PVal::Node(dup(node)))?
        {
            let (body_begin, end_begin, end_end) = heredoc_locs(&h);
            let num = line0(self.src, end_begin) - line0(self.src, body_begin);
            // `heredoc_line`: node.last_line + lines + 1 (1-based).
            let line = last0 + 1 + num + 1;
            if self.next_line_empty_or_allowed_directive_comment(line)? {
                return Ok(());
            }
            let (b, e) = (
                line_start_of(self.src, body_begin),
                self.line_end(end_begin),
            );
            let c = self.correction(b, e);
            self.add_offense(end_begin, end_end, c);
            return Ok(());
        }
        if self.next_line_empty_or_allowed_directive_comment(last0 + 1)? {
            return Ok(());
        }
        let (ob, oe) = match self.end_keyword(node) {
            Some(l) => (l.start() as usize, l.end() as usize),
            None => (loc.start() as usize, loc.end() as usize),
        };
        let start = loc.start() as usize;
        let c = self.correction(
            line_start_of(self.src, start),
            self.line_end(loc.end() as usize),
        );
        self.add_offense(ob, oe, c);
        Ok(())
    }

    /// `guard_clause?` on an `if_branch`.
    fn guard_clause(&self, v: &PVal<'_>) -> bool {
        let PVal::Node(n) = v else {
            return false;
        };
        let t = if let Some(a) = n.as_and_node() {
            a.right()
        } else if let Some(o) = n.as_or_node() {
            o.right()
        } else {
            dup(n)
        };
        let l = t.location();
        guard_match(&t) && line0(self.src, l.start() as usize) == line0(self.src, l.end() as usize)
    }

    fn contains_guard_clause(&self, node: &Node<'_>) -> bool {
        let branch = if_branch(node);
        self.guard_clause(&branch) || matches!(&branch, PVal::Node(n) if guard_match(n))
    }

    /// `IfNode#modifier_form?`: an `if`/`unless` without `end`.
    fn modifier_form(&self, node: &Node<'_>) -> bool {
        if let Some(i) = node.as_if_node() {
            i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
                && i.end_keyword_loc().is_none()
        } else if let Some(u) = node.as_unless_node() {
            u.end_keyword_loc().is_none()
        } else {
            false
        }
    }

    /// `loc.end` of an `if`/`unless` that has one.
    fn end_keyword<'pr>(&self, node: &Node<'pr>) -> Option<ruby_prism::Location<'pr>> {
        if let Some(i) = node.as_if_node() {
            i.if_keyword_loc()?;
            i.end_keyword_loc()
        } else {
            node.as_unless_node()?.end_keyword_loc()
        }
    }

    fn last_heredoc_argument<'pr>(&self, x: PVal<'pr>) -> Result<Option<Node<'pr>>, Raised> {
        let mut n = self.last_heredoc_argument_node(x)?;
        while let Some(ch) = begin_children(&n) {
            n = ch.first().map(dup).map_or(PVal::Nil, PVal::Node);
        }
        let PVal::Node(n) = n else {
            return Ok(None);
        };
        if is_heredoc(&n) {
            return Ok(Some(n));
        }
        let Some(args) = parser_arguments(&n) else {
            return Ok(None);
        };
        for a in args {
            if let Some(h) = self.last_heredoc_argument(a)? {
                return Ok(Some(h));
            }
        }
        self.last_heredoc_argument(parser_receiver(&n))
    }

    fn last_heredoc_argument_node<'pr>(&self, x: PVal<'pr>) -> Result<PVal<'pr>, Raised> {
        let PVal::Node(node) = &x else {
            return Ok(x);
        };
        if !is_if(node) {
            return Ok(x);
        }
        let branch = if_branch(node);
        match &branch {
            PVal::Nil => {
                return Err(Raised("undefined method `and_type?' for nil".to_string()));
            }
            PVal::Node(b) if b.as_and_node().is_some() => {
                return Ok(PVal::Node(b.as_and_node().unwrap().left()));
            }
            _ => {}
        }
        let cond = condition(node).unwrap();
        if heredoc_in_descendants(&cond) {
            return Ok(PVal::Node(cond));
        }
        Ok(match branch {
            PVal::Begin(v) => PVal::Node(dup(v.last().unwrap())),
            PVal::Node(b) => parser_last_child(&b),
            other => other,
        })
    }

    /// `next_line_empty_or_allowed_directive_comment?(line)`.
    fn next_line_empty_or_allowed_directive_comment(&self, line: usize) -> Result<bool, Raised> {
        if self.next_line_empty(line)? {
            return Ok(true);
        }
        let next = line + 1;
        Ok(self.allowed_directive_comment(next).is_some() && self.next_line_empty(next)?)
    }

    /// `processed_source[line].blank?`.
    fn next_line_empty(&self, line: usize) -> Result<bool, Raised> {
        if line >= self.nlines {
            return Err(Raised("undefined method `blank?' for nil".to_string()));
        }
        Ok(self
            .src
            .line_bytes(line)
            .iter()
            .all(|&b| matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')))
    }

    /// `next_line_allowed_directive_comment?(line)` (1-based): the comment
    /// when it holds.
    fn allowed_directive_comment(&self, line: usize) -> Option<Comment> {
        let c = *self.comments.get(&(line.checked_sub(1)?))?;
        let text = self.src.text(c.begin, c.end);
        let enabled =
            DirectiveComment::new(Some(c), text.as_bytes().to_vec(), line as i64).enabled();
        (enabled || simplecov_directive(&text)).then_some(c)
    }

    /// End of the line holding `byte` (`range_by_whole_lines`).
    fn line_end(&self, byte: usize) -> usize {
        line_end_of(&self.src.raw, byte)
    }

    /// `autocorrect`: a line break after the whole lines `begin..end`, or
    /// after a directive comment on the next line.
    fn correction(&self, begin: usize, end: usize) -> Corrector {
        let next = line0(self.src, end) + 2;
        let (b, e) = match self.allowed_directive_comment(next) {
            Some(c) => (c.begin, c.end),
            None => (begin, end),
        };
        let mut c = Corrector::new(self.src.raw.len());
        let _ = c.insert_after(b, e, b"\n".to_vec());
        c
    }

    fn add_offense(&mut self, begin: usize, end: usize, corrector: Corrector) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        });
    }
}

/// `SIMPLECOV_COMMENT_PATTERN`:
/// `/\A#\s*(?::nocov:|simplecov\s*:\s*(?:disable|enable)\b)/`.
fn simplecov_directive(text: &str) -> bool {
    let skip_space =
        |s: &str| -> usize { s.bytes().take_while(|&b| super::util::is_space(b)).count() };
    let Some(rest) = text.strip_prefix('#') else {
        return false;
    };
    let rest = &rest[skip_space(rest)..];
    if rest.starts_with(":nocov:") {
        return true;
    }
    let Some(rest) = rest.strip_prefix("simplecov") else {
        return false;
    };
    let rest = &rest[skip_space(rest)..];
    let Some(rest) = rest.strip_prefix(':') else {
        return false;
    };
    let rest = &rest[skip_space(rest)..];
    ["disable", "enable"].iter().any(|w| {
        rest.strip_prefix(w).is_some_and(|tail| {
            !tail
                .chars()
                .next()
                .is_some_and(crate::unicode::is_boundary_word)
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simplecov() {
        assert!(simplecov_directive("# :nocov:"));
        assert!(simplecov_directive("#simplecov : disable"));
        assert!(simplecov_directive("# simplecov:enable foo"));
        assert!(!simplecov_directive("# simplecov:enabled"));
        assert!(!simplecov_directive("# simplecov:disableé"));
        assert!(!simplecov_directive("x # :nocov:"));
    }
}
