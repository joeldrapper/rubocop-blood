//! `Lint/Void`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_begin`/`on_kwbegin`, `on_block` (for
//! single-statement `tap` bodies) and `on_ensure` over Parser's AST. The
//! Parser shapes are rebuilt from Prism as follows:
//!
//! * Parser `begin` is a `StatementsNode` with two or more statements (a
//!   body), a `ParenthesesNode` (`()` has no children) or an
//!   `EmbeddedStatementsNode` (`#{...}`); `kwbegin` is a `BeginNode` with a
//!   `begin` keyword and neither `rescue` nor `ensure` (with one, its only
//!   Parser child is the `rescue`/`ensure` node, which no check matches).
//!   The statements inside parentheses, interpolation and `kwbegin` belong
//!   to that node and are not a second `begin`.
//! * `in_void_context?` of a `begin`: whether its Parser parent responds to
//!   `void_context?` with true and the `begin` is that parent's last child.
//!   That holds only in the body slot of an `initialize` `def` or an
//!   assignment method (`def`/`defs`), of an `each`/`tap` block, of a `for`,
//!   and of an `ensure` clause. Each of those passes the context to its body
//!   (`Next::Body`); a single-statement body hands it on to a parenthesised
//!   or `begin ... end` statement, since Parser drops the one-statement
//!   wrapper. Upstream compares children with structural `==`, so a `begin`
//!   that is not the last child but equals it counts too. Of those parents
//!   only two can hold a `begin` before their last child: a `for` whose
//!   collection is a `begin` (parentheses or `begin ... end`) and an
//!   `ensure` whose body is a `begin` (no `rescue`). Those compare the two
//!   children with `parser_sexp` (`slot_sexp`) and pass the void context on
//!   when they are equal. Where `parser_sexp` compares by source text (a
//!   `def`, a `class`, ...), the Prism node kinds and string contents inside
//!   are compared too (`opaque_fingerprint`), so `def a; x; end` with `x` a
//!   method call differs from one with `x` a local. Such parts that differ
//!   only in layout (`def a; v; end` vs `def a;  v; end`) still compare
//!   unequal, unlike upstream.
//! * `inside_each_block`: the nearest enclosing Parser `any_block`, i.e. a
//!   call with a literal block (its receiver and arguments included), a
//!   lambda, or `super`/`zsuper` with a block, is an `each` call.
//! * The correction's `each_ancestor(:any_def)` is the nearest enclosing
//!   `DefNode`; `parent.type?(:if, :case, :when, :case_match, :in_pattern)`
//!   is the path through `check_if_expression`/`check_case_*`.
//! * `if_node.body` is `if_branch`: the `then` branch of an `if` (ternary,
//!   modifier) and the body of an `unless`.
//! * `it` reads are Parser `lvar`s from Ruby 3.4 under `parser_prism` (Prism
//!   translation); below 3.4, and under `parser_whitequark` at any version,
//!   they are method calls and `it` blocks are plain blocks (`proc?`).
//! * `__FILE__` is a `str`, `__LINE__` an `int` and `__ENCODING__` a `const`
//!   whose source is a special keyword (`Variable` message, corrected).
//! * Under parser_whitequark a spaced sign folds into the numeric literal
//!   below any postfix calls (`- 1` is `(int -1)`, `- 1.abs` is `(send
//!   (int -1) :abs)`), where Prism has a `-@`/`+@` CallNode around the
//!   operand (`util::signed_numeric_operand`): that operand, starting at the
//!   sign, is the Parser node, so `- 1` is a literal and not a `-@`
//!   operation.
//! * Ranges for `RangeHelp#range_with_surrounding_space` are computed on the
//!   raw source; a `\r\n` counts as one newline, as in Parser's buffer.
//!   A heredoc's `heredoc_end` is Prism's closing location without its
//!   line break.

use super::util::{
    BlockKind, block_kind, has_parser_args, is_global_const, literal_block, offense, parser_sexp,
    send_range, signed_numeric_operand,
};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use crate::source::{Quote, SourceFile};
use ruby_prism::{
    BeginNode, CallNode, DefNode, EmbeddedStatementsNode, EnsureNode, ForNode, ForwardingSuperNode,
    LambdaNode, Node, ParenthesesNode, StatementsNode, SuperNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/Void";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&Void),
    notes: "0 diffs: spec corpus, src+default repos, CheckForMethodsWithNoSideEffects true, difftest -a/-A (rails, mastodon, discourse) and specs -A; structural `==` in `in_void_context?` (for collection, ensure body) reproduced except for blocks/`if`s etc. that are equal but laid out differently (`foo { v }` vs `foo {  v  }`)",
};

const BINARY: &[&[u8]] = &[
    b"*", b"/", b"%", b"+", b"-", b"==", b"===", b"!=", b"<", b">", b"<=", b">=", b"<=>",
];
const UNARY: &[&[u8]] = &[b"+@", b"-@", b"~", b"!"];
const NONMUTATING: &[&[u8]] = &[
    b"capitalize",
    b"chomp",
    b"chop",
    b"compact",
    b"delete_prefix",
    b"delete_suffix",
    b"downcase",
    b"encode",
    b"flatten",
    b"gsub",
    b"lstrip",
    b"merge",
    b"next",
    b"reject",
    b"reverse",
    b"rotate",
    b"rstrip",
    b"scrub",
    b"select",
    b"shuffle",
    b"slice",
    b"sort",
    b"sort_by",
    b"squeeze",
    b"strip",
    b"sub",
    b"succ",
    b"swapcase",
    b"tr",
    b"tr_s",
    b"transform_values",
    b"unicode_normalize",
    b"uniq",
    b"upcase",
    b"collect",
    b"map",
];
const COMPARISON: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

pub struct Void;

pub struct Cfg {
    nonmutating: bool,
    /// Target Ruby >= 3.4 under `parser_prism`: `it` is a local variable,
    /// `it` blocks are `itblock`s (Parser keeps them a `send` and a `block`).
    ruby34: bool,
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for Void {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            nonmutating: cop_config
                .get("CheckForMethodsWithNoSideEffects")
                .is_some_and(Value::truthy),
            ruby34: config.it_block(),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            source: file.source,
            cfg: self,
            next: Next::None,
            blocks: vec![],
            defs: vec![],
            offenses: vec![],
            seen: HashSet::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// The Parser parent of a `begin`, as far as `check_begin` cares.
#[derive(Clone, Copy)]
struct Ctx {
    /// `in_void_context?`.
    void: bool,
    /// `setter_method?`.
    setter: bool,
}

const NONVOID: Ctx = Ctx {
    void: false,
    setter: false,
};

/// What the next body-like node visited is to its Parser parent.
#[derive(Clone, Copy)]
enum Next {
    /// A plain child (a `begin` there is not in void context).
    None,
    /// The body slot of a node with this context.
    Body(Ctx),
    /// The statements of a node that is itself the Parser `begin`.
    Transparent,
}

/// The Parser parent of an expression `check_expression` looks at.
#[derive(Clone, Copy, PartialEq)]
enum Parent {
    Begin,
    /// `if`, `case`, `when`, `case_match`, `in_pattern`: never corrected.
    Cond,
    /// A block or an `ensure`.
    Other,
}

struct Walker<'a> {
    src: &'a [u8],
    source: &'a SourceFile,
    cfg: &'a Cfg,
    next: Next,
    /// Enclosing Parser `any_block`s: whether each is an `each` block.
    blocks: Vec<bool>,
    /// Enclosing `def`/`defs`: whether each is an assignment method.
    defs: Vec<bool>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// The Parser node for a body: the single statement, or `None` for a
/// multi-statement (`begin`) or empty body.
fn single<'pr>(body: Option<Node<'pr>>) -> Option<Node<'pr>> {
    let body = body?;
    match body.as_statements_node() {
        Some(s) => {
            let list = s.body();
            if list.len() == 1 {
                list.iter().next()
            } else {
                None
            }
        }
        None => Some(body),
    }
}

fn is_parens(n: &Node<'_>) -> bool {
    n.as_parentheses_node().is_some()
}

fn is_kwbegin(n: &Node<'_>) -> bool {
    n.as_begin_node()
        .is_some_and(|b| b.begin_keyword_loc().is_some())
}

/// Parser `==` key of the Parser node a body slot holds: its single
/// statement, a `begin` of two or more, or `nil` (`None`).
fn slot_sexp(src: &[u8], slot: Option<Node<'_>>) -> Option<Vec<u8>> {
    let slot = slot?;
    let Some(s) = slot.as_statements_node() else {
        return Some(node_sexp(src, &slot));
    };
    let list: Vec<Node<'_>> = s.body().iter().collect();
    match list.as_slice() {
        [] => None,
        [one] => Some(node_sexp(src, one)),
        many => Some(children_sexp(src, b"(begin", many)),
    }
}

/// `parser_sexp`, with the parts it compares by source text fingerprinted.
/// Statement lists (`(a; b)`, and `begin ... end` with no `rescue`/`ensure`)
/// fingerprint each child, as `children_sexp` does for implicit bodies, so
/// both sides of a comparison agree.
fn node_sexp(src: &[u8], n: &Node<'_>) -> Vec<u8> {
    if let Some(p) = n.as_parentheses_node() {
        let list: Vec<Node<'_>> = match p.body() {
            None => vec![],
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![b],
            },
        };
        return children_sexp(src, b"(begin", &list);
    }
    if let Some(b) = n.as_begin_node()
        && b.begin_keyword_loc().is_some()
        && b.rescue_clause().is_none()
        && b.ensure_clause().is_none()
        && b.else_clause().is_none()
    {
        let list: Vec<Node<'_>> = b.statements().map_or(vec![], |s| s.body().iter().collect());
        return children_sexp(src, b"(kwbegin", &list);
    }
    let mut out = parser_sexp(src, n);
    let fp = opaque_fingerprint(src, n);
    out.extend_from_slice(format!("#{}:", fp.len()).as_bytes());
    out.extend(fp);
    out
}

/// What `parser_sexp` leaves out of the parts it compares by source text (a
/// call with a literal block, a node kind it has no case for): the Prism node
/// kinds in them, which tell an `lvar` from a method call of the same name
/// (`foo { x }` before and after `x = 1`), and their string contents, which
/// hold heredoc bodies lying outside the source text. Equal source text gives
/// equal kinds and contents unless the Parser nodes differ.
fn opaque_fingerprint(src: &[u8], n: &Node<'_>) -> Vec<u8> {
    struct Fp<'s> {
        src: &'s [u8],
        depth: usize,
        opaque_at: Option<usize>,
        out: Vec<u8>,
        // For each node entered in the opaque region: (cursor, start, end).
        // The source a node covers outside its children (call names,
        // operators, identifiers, literals) is recorded without whitespace,
        // so nodes Parser tells apart by a name or value are told apart here.
        gaps: Vec<(usize, usize, usize)>,
    }
    impl Fp<'_> {
        fn emit_gap(&mut self, from: usize, to: usize) {
            if from >= to {
                return;
            }
            self.out.push(b'[');
            self.out.extend(
                self.src[from..to]
                    .iter()
                    .filter(|b| !b.is_ascii_whitespace()),
            );
            self.out.push(b']');
        }
        fn enter(&mut self, node: &Node<'_>) {
            self.depth += 1;
            if self.opaque_at.is_none() && is_opaque(self.src, node) {
                self.opaque_at = Some(self.depth);
            }
            if self.opaque_at.is_none() {
                return;
            }
            let (start, end) = {
                let l = node.location();
                (l.start() as usize, l.end() as usize)
            };
            if let Some(&(cursor, _, pend)) = self.gaps.last() {
                // Heredoc bodies lie outside the parent's range; their nodes
                // record their own gaps.
                if start >= cursor && end <= pend {
                    self.emit_gap(cursor, start);
                    self.gaps.last_mut().unwrap().0 = end;
                }
            }
            self.gaps.push((start, start, end));
            let kind = format!("{:?};", std::mem::discriminant(node));
            self.out.extend_from_slice(kind.as_bytes());
            let content = if let Some(s) = node.as_string_node() {
                Some(s.unescaped().to_vec())
            } else {
                node.as_x_string_node().map(|s| s.unescaped().to_vec())
            };
            if let Some(c) = content {
                self.out
                    .extend_from_slice(format!("{}:", c.len()).as_bytes());
                self.out.extend(c);
            }
            // Parser resolves `__LINE__` to an integer, so equal source text
            // on different lines gives different nodes.
            if node.as_source_line_node().is_some() {
                let start = node.location().start() as usize;
                let line = self.src[..start].iter().filter(|&&b| b == b'\n').count();
                self.out.extend_from_slice(format!("L{line};").as_bytes());
            }
        }
        fn leave(&mut self) {
            if self.opaque_at.is_some() {
                if let Some((cursor, start, end)) = self.gaps.pop() {
                    if cursor == start {
                        // A node with no children in range (a literal,
                        // regexp, symbol, identifier): its whitespace can be
                        // significant, so keep it.
                        self.out.push(b'<');
                        self.out.extend_from_slice(&self.src[start..end]);
                        self.out.push(b'>');
                    } else {
                        self.emit_gap(cursor, end);
                    }
                }
            }
            if self.opaque_at == Some(self.depth) {
                self.opaque_at = None;
            }
            self.depth -= 1;
        }
    }
    impl<'pr> Visit<'pr> for Fp<'_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.enter(&node);
        }
        fn visit_branch_node_leave(&mut self) {
            self.leave();
        }
        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            self.enter(&node);
        }
        fn visit_leaf_node_leave(&mut self) {
            self.leave();
        }
    }
    let mut f = Fp {
        src,
        depth: 0,
        opaque_at: None,
        out: vec![],
        gaps: vec![],
    };
    f.visit(n);
    f.out
}

/// Whether `parser_sexp` compares `n` by its source text.
fn is_opaque(src: &[u8], n: &Node<'_>) -> bool {
    if matches!(
        n,
        Node::StatementsNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::EmbeddedStatementsNode { .. }
            | Node::EmbeddedVariableNode { .. }
    ) {
        return false;
    }
    parser_sexp(src, n).starts_with(b"(?")
}

fn children_sexp(src: &[u8], tag: &[u8], list: &[Node<'_>]) -> Vec<u8> {
    let mut out = tag.to_vec();
    for c in list {
        out.push(b' ');
        out.extend(node_sexp(src, c));
    }
    out.push(b')');
    out
}

const VOID: Ctx = Ctx {
    void: true,
    setter: false,
};

fn assignment_method(name: &[u8]) -> bool {
    name.ends_with(b"=") && !COMPARISON.contains(&name)
}

/// `heredoc?` for a `str`/`dstr`: the end of its `heredoc_end`.
fn heredoc_end(n: &Node<'_>, src: &[u8]) -> Option<usize> {
    let (open, close) = if let Some(s) = n.as_string_node() {
        (s.opening_loc()?, s.closing_loc()?)
    } else {
        let s = n.as_interpolated_string_node()?;
        (s.opening_loc()?, s.closing_loc()?)
    };
    if !open.as_slice().starts_with(b"<<") {
        return None;
    }
    let mut end = close.end() as usize;
    if end > 0 && src[end - 1] == b'\n' {
        end -= 1;
        if end > 0 && src[end - 1] == b'\r' {
            end -= 1;
        }
    }
    Some(end)
}

fn is_literal_type(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::XStringNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::RegularExpressionNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::NilNode { .. }
            | Node::RangeNode { .. }
            | Node::SourceFileNode { .. }
            | Node::SourceLineNode { .. }
    )
}

/// `entirely_literal?`; `whitequark` folds spaced signs into literals.
fn entirely_literal(n: &Node<'_>, whitequark: bool) -> bool {
    if whitequark
        && let Some((operand, _)) = n.as_call_node().and_then(|c| signed_numeric_operand(&c))
    {
        return entirely_literal(&operand, whitequark);
    }
    if let Some(a) = n.as_array_node() {
        return a
            .elements()
            .iter()
            .all(|e| entirely_literal(&e, whitequark));
    }
    let pairs = if let Some(h) = n.as_hash_node() {
        Some(h.elements())
    } else {
        n.as_keyword_hash_node().map(|h| h.elements())
    };
    if let Some(elements) = pairs {
        // `each_key`/`each_value` only see `pair`s; `**x` is ignored.
        return elements.iter().all(|e| {
            e.as_assoc_node().is_none_or(|p| {
                entirely_literal(&p.key(), whitequark) && entirely_literal(&p.value(), whitequark)
            })
        });
    }
    if let Some(c) = n.as_call_node() {
        return literal_block(&c).is_none()
            && c.name().as_slice() == b"freeze"
            && c.receiver()
                .is_some_and(|r| entirely_literal(&r, whitequark));
    }
    is_literal_type(n)
}

/// `each_descendant(:begin).any?` inside a literal: interpolation.
fn has_interpolation(n: &Node<'_>) -> bool {
    struct Find(bool);
    impl<'pr> Visit<'pr> for Find {
        fn visit_embedded_statements_node(&mut self, _: &EmbeddedStatementsNode<'pr>) {
            self.0 = true;
        }
    }
    let mut f = Find(false);
    f.visit(n);
    f.0
}

/// The Parser arguments of a call (a block-pass counts).
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map_or(vec![], |a| a.arguments().iter().collect());
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

impl<'a> Walker<'a> {
    /// `node.source` for a message (`format(MSG, x: node.source)`).
    fn text(&self, (b, e): (usize, usize)) -> Quote {
        self.source.quote(b, e)
    }

    fn add(&mut self, r: (usize, usize), message: String, edits: Option<Vec<Edit>>) {
        self.add_quoting(r, message, None, edits);
    }

    /// [`Self::add`] with the message's Ruby string state, for a message
    /// that `format` built from a quote of a binary source.
    fn add_quoting(
        &mut self,
        r: (usize, usize),
        message: String,
        quote: Option<&Quote>,
        edits: Option<Vec<Edit>>,
    ) {
        if self.seen.insert(r) {
            let mut o = offense(COP_NAME, Severity::Warning, message, r.0, r.1, edits);
            o.message_state = quote.and_then(|q| q.state(State::FORMATTED_BINARY));
            self.offenses.push(o);
        }
    }

    /// `range_with_surrounding_space` going left (`newlines: true`).
    fn left_space(&self, mut pos: usize) -> usize {
        while pos > 0 && matches!(self.src[pos - 1], b' ' | b'\t') {
            pos -= 1;
        }
        while pos > 0 && self.src[pos - 1] == b'\n' {
            pos -= 1;
            if pos > 0 && self.src[pos - 1] == b'\r' {
                pos -= 1;
            }
        }
        pos
    }

    fn take_next(&mut self) -> Next {
        std::mem::replace(&mut self.next, Next::None)
    }

    fn visit_with(&mut self, n: &Node<'_>, next: Next) {
        self.next = next;
        self.visit(n);
        self.next = Next::None;
    }

    fn ctx_of(next: Next) -> Ctx {
        match next {
            Next::Body(c) => c,
            _ => NONVOID,
        }
    }

    /// `check_begin` on a `begin`'s children.
    fn check_begin(&mut self, children: &[Node<'_>], ctx: Ctx) {
        let inside_each = self.blocks.last() == Some(&true);
        let n = if !ctx.void || inside_each || ctx.setter {
            children.len().saturating_sub(1)
        } else {
            children.len()
        };
        for expr in &children[..n] {
            if !inside_each {
                self.check_void_op(expr);
            }
            self.check_expression(expr, Parent::Begin);
        }
    }

    fn check_void_op(&mut self, node: &Node<'_>) {
        self.check_void_op_at(node, None);
    }

    /// `check_void_op` on a node whose Parser range starts at `sign` (a
    /// spaced sign folded into its leftmost literal) when given.
    fn check_void_op_at(&mut self, node: &Node<'_>, sign: Option<usize>) {
        if let Some((operand, _)) = self.fold(node) {
            // Parser's node is the operand: `- 1.abs` is no `-@` operation.
            return self.check_void_op_at(&operand, Some(node.location().start() as usize));
        }
        let shift = |start: usize| match sign {
            Some(s) if start == node.location().start() as usize => s,
            _ => start,
        };
        if let Some(p) = node.as_parentheses_node() {
            // `node = node.children.first while node&.begin_type?`
            if let Some(b) = p.body() {
                match b.as_statements_node() {
                    Some(s) => {
                        if let Some(first) = s.body().iter().next() {
                            self.check_void_op(&first);
                        }
                    }
                    None => self.check_void_op(&b),
                }
            }
            return;
        }
        let Some(call) = node.as_call_node() else {
            return;
        };
        let name = call.name().as_slice();
        if literal_block(&call).is_some() || !(BINARY.contains(&name) || UNARY.contains(&name)) {
            return;
        }
        let args = parser_args(&call);
        let dot = call.call_operator_loc();
        let operation = if args.is_empty() {
            UNARY.contains(&name) || dot.is_none()
        } else if args.len() != 1 || self.trailing_comma(&call, &args) {
            false
        } else {
            !matches!(
                args[0],
                Node::KeywordHashNode { .. }
                    | Node::SplatNode { .. }
                    | Node::BlockArgumentNode { .. }
                    | Node::ForwardingArgumentsNode { .. }
            )
        };
        if !operation {
            return;
        }
        let Some(sel) = call.message_loc() else {
            return;
        };
        let (sb, se) = (sel.start() as usize, sel.end() as usize);
        let edits = if args.is_empty() {
            call.receiver().map(|r| {
                let (b, e) = range(node);
                let b = shift(b);
                // `node.receiver.source`, from Parser's buffer (UTF-8, LF).
                let mut replacement = vec![];
                let rl = r.location();
                self.source.buffer_bytes(
                    shift(rl.start() as usize),
                    rl.end() as usize,
                    &mut replacement,
                );
                vec![Edit {
                    begin: b,
                    end: e,
                    replacement,
                    replacement_json: None,
                }]
            })
        } else {
            let mut edits = vec![];
            if let Some(d) = dot {
                edits.push(Edit {
                    begin: d.start() as usize,
                    end: d.end() as usize,
                    replacement: vec![],
                    replacement_json: None,
                });
            }
            let mut b = sb;
            while b > 0 && matches!(self.src[b - 1], b' ' | b'\t') {
                b -= 1;
            }
            let mut e = se;
            while e < self.src.len() && matches!(self.src[e], b' ' | b'\t') {
                e += 1;
            }
            edits.push(Edit {
                begin: b,
                end: e,
                replacement: b"\n".to_vec(),
                replacement_json: None,
            });
            Some(edits)
        };
        let msg = format!(
            "Operator `{}` used in void context.",
            String::from_utf8_lossy(name)
        );
        self.add((sb, se), msg, edits);
    }

    fn trailing_comma(&self, call: &CallNode<'_>, args: &[Node<'_>]) -> bool {
        let last_end = args
            .iter()
            .map(|a| a.location().end() as usize)
            .max()
            .unwrap_or(0);
        let end = send_range(call).1;
        last_end < end && self.src[last_end..end].contains(&b',')
    }

    fn check_expression(&mut self, expr: &Node<'_>, parent: Parent) {
        if let Some(i) = expr.as_if_node() {
            if let Some(b) = single(i.statements().map(|s| s.as_node())) {
                self.check_void_expression_nodes(&b, Parent::Cond);
            }
        } else if let Some(u) = expr.as_unless_node() {
            if let Some(b) = single(u.statements().map(|s| s.as_node())) {
                self.check_void_expression_nodes(&b, Parent::Cond);
            }
        } else if let Some(c) = expr.as_case_node() {
            for w in c.conditions().iter() {
                if let Some(b) = w
                    .as_when_node()
                    .and_then(|w| single(w.statements().map(|s| s.as_node())))
                {
                    self.check_expression(&b, Parent::Cond);
                }
            }
            let body = c
                .else_clause()
                .and_then(|e| e.statements())
                .map(|s| s.as_node());
            if let Some(b) = single(body) {
                self.check_expression(&b, Parent::Cond);
            }
        } else if let Some(c) = expr.as_case_match_node() {
            for w in c.conditions().iter() {
                if let Some(b) = w
                    .as_in_node()
                    .and_then(|w| single(w.statements().map(|s| s.as_node())))
                {
                    self.check_expression(&b, Parent::Cond);
                }
            }
            let body = c
                .else_clause()
                .and_then(|e| e.statements())
                .map(|s| s.as_node());
            if let Some(b) = single(body) {
                self.check_expression(&b, Parent::Cond);
            }
        } else {
            self.check_void_expression_nodes(expr, parent);
        }
    }

    fn check_void_expression_nodes(&mut self, node: &Node<'_>, parent: Parent) {
        // A spaced sign folded into a literal: Parser's node is the operand,
        // from the sign.
        let start = node.location().start() as usize;
        let folded = self.fold(node).map(|(operand, _)| operand);
        let node = folded.as_ref().unwrap_or(node);
        let r = (start, node.location().end() as usize);
        // check_literal
        if entirely_literal(node, self.cfg.whitequark)
            && !matches!(
                node,
                Node::XStringNode { .. }
                    | Node::InterpolatedXStringNode { .. }
                    | Node::RangeNode { .. }
                    | Node::NilNode { .. }
            )
        {
            let edits = if has_interpolation(node) {
                None
            } else {
                self.void_removal_from(node, r.0, parent)
            };
            let q = self.text(r);
            let msg = format!("Literal `{}` used in void context.", q.text);
            return self.add_quoting(r, msg, Some(&q), edits);
        }
        // check_var
        let var = match node {
            Node::LocalVariableReadNode { .. }
            | Node::InstanceVariableReadNode { .. }
            | Node::ClassVariableReadNode { .. }
            | Node::GlobalVariableReadNode { .. }
            | Node::SourceEncodingNode { .. } => true,
            Node::ItLocalVariableReadNode { .. } => self.cfg.ruby34,
            _ => false,
        };
        if var {
            let q = self.text(r);
            let msg = format!("Variable `{}` used in void context.", q.text);
            let edits = self.void_removal(node, parent);
            return self.add_quoting(r, msg, Some(&q), edits);
        }
        if matches!(
            node,
            Node::ConstantReadNode { .. } | Node::ConstantPathNode { .. }
        ) {
            let q = self.text(r);
            let msg = format!("Constant `{}` used in void context.", q.text);
            return self.add_quoting(r, msg, Some(&q), None);
        }
        // check_self
        if node.as_self_node().is_some() {
            let edits = self.void_removal(node, parent);
            return self.add(r, "`self` used in void context.".to_string(), edits);
        }
        // check_void_expression
        if node.as_defined_node().is_some() || self.lambda_or_proc(node) {
            let q = self.text(r);
            let msg = format!("`{}` used in void context.", q.text);
            let edits = self.void_removal(node, parent);
            return self.add_quoting(r, msg, Some(&q), edits);
        }
        // check_nonmutating
        if self.cfg.nonmutating
            && let Some(call) = node.as_call_node()
        {
            let name = call.name().as_slice();
            if !NONMUTATING.contains(&name) {
                return;
            }
            let suggest = if name == b"map" || name == b"collect" {
                "each".to_string()
            } else {
                format!("{}!", String::from_utf8_lossy(name))
            };
            let edits = call.message_loc().map(|m| {
                vec![Edit {
                    begin: m.start() as usize,
                    end: m.end() as usize,
                    replacement: suggest.clone().into_bytes(),
                    replacement_json: None,
                }]
            });
            let msg = format!(
                "Method `#{}` used in void context. Did you mean `#{}`?",
                String::from_utf8_lossy(name),
                suggest
            );
            self.add(r, msg, edits);
        }
    }

    /// `lambda_or_proc?`.
    fn lambda_or_proc(&self, node: &Node<'_>) -> bool {
        if node.as_lambda_node().is_some() {
            return true;
        }
        let Some(call) = node.as_call_node() else {
            return false;
        };
        if call.is_safe_navigation() || has_parser_args(&call) {
            return false;
        }
        let name = call.name().as_slice();
        let plain_block = literal_block(&call).map(|b| match block_kind(&b) {
            BlockKind::Block => true,
            BlockKind::Itblock => !self.cfg.ruby34,
            BlockKind::Numblock => false,
        });
        match (call.receiver(), name) {
            (None, b"lambda") => plain_block.is_some(),
            (None, b"proc") => plain_block == Some(true),
            (Some(r), b"new") => is_global_const(&r, &[b"Proc"]) && plain_block.is_none_or(|p| p),
            _ => false,
        }
    }

    /// Under parser_whitequark, a sign call Parser folds into the literal
    /// below it: the operand (Parser's node, from the sign) and the literal.
    fn fold<'pr>(&self, node: &Node<'pr>) -> Option<(Node<'pr>, Node<'pr>)> {
        if !self.cfg.whitequark {
            return None;
        }
        signed_numeric_operand(&node.as_call_node()?)
    }

    /// `autocorrect_void_expression`'s removal, if it makes one.
    fn void_removal(&self, node: &Node<'_>, parent: Parent) -> Option<Vec<Edit>> {
        self.void_removal_from(node, range(node).0, parent)
    }

    /// `void_removal` of a node whose Parser range starts at `b`.
    fn void_removal_from(&self, node: &Node<'_>, b: usize, parent: Parent) -> Option<Vec<Edit>> {
        if parent == Parent::Cond || self.defs.last() == Some(&true) {
            return None;
        }
        let mut e = range(node).1;
        if let Some(h) = heredoc_end(node, self.src) {
            e = e.max(h);
        }
        Some(vec![Edit {
            begin: self.left_space(b),
            end: e,
            replacement: vec![],
            replacement_json: None,
        }])
    }

    /// `on_block` for a call with a literal block named `name`.
    fn on_block(&mut self, name: &[u8], body: Option<Node<'_>>) {
        if name != b"tap" {
            return;
        }
        if let Some(b) = single(body)
            && !is_parens(&b)
        {
            self.check_void_op(&b);
            self.check_expression(&b, Parent::Other);
        }
    }

    fn with_block<F: FnOnce(&mut Self)>(&mut self, each: bool, f: F) {
        self.blocks.push(each);
        f(self);
        self.blocks.pop();
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let next = self.take_next();
        let list: Vec<Node<'pr>> = node.body().iter().collect();
        match next {
            Next::Transparent => {}
            _ if list.len() >= 2 => self.check_begin(&list, Self::ctx_of(next)),
            _ => {
                if let [one] = list.as_slice()
                    && (is_parens(one) || is_kwbegin(one))
                {
                    self.visit_with(one, next);
                    return;
                }
            }
        }
        for n in &list {
            self.visit(n);
        }
    }

    fn visit_parentheses_node(&mut self, node: &ParenthesesNode<'pr>) {
        let ctx = Self::ctx_of(self.take_next());
        match node.body() {
            None => {}
            Some(b) => match b.as_statements_node() {
                Some(s) => {
                    let list: Vec<Node<'pr>> = s.body().iter().collect();
                    self.check_begin(&list, ctx);
                    self.visit_with(&b, Next::Transparent);
                }
                None => {
                    self.check_begin(std::slice::from_ref(&b), ctx);
                    self.visit(&b);
                }
            },
        }
    }

    fn visit_embedded_statements_node(&mut self, node: &EmbeddedStatementsNode<'pr>) {
        self.next = Next::None;
        if let Some(s) = node.statements() {
            let list: Vec<Node<'pr>> = s.body().iter().collect();
            self.check_begin(&list, NONVOID);
            self.visit_with(&s.as_node(), Next::Transparent);
        }
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        let next = self.take_next();
        let kwbegin = node.begin_keyword_loc().is_some()
            && node.rescue_clause().is_none()
            && node.ensure_clause().is_none();
        if let Some(s) = node.statements() {
            if kwbegin {
                let list: Vec<Node<'pr>> = s.body().iter().collect();
                self.check_begin(&list, Self::ctx_of(next));
                self.visit_with(&s.as_node(), Next::Transparent);
            } else {
                // `(ensure (begin ...) ...)`: void when the body `==` the
                // ensure clause's body.
                if node.rescue_clause().is_none()
                    && node.else_clause().is_none()
                    && let Some(e) = node.ensure_clause()
                    && let Some(body) = slot_sexp(self.src, Some(s.as_node()))
                    && slot_sexp(self.src, e.statements().map(|s| s.as_node())) == Some(body)
                {
                    self.next = Next::Body(VOID);
                }
                self.visit_statements_node(&s);
            }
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

    fn visit_ensure_node(&mut self, node: &EnsureNode<'pr>) {
        self.next = Next::None;
        if let Some(s) = node.statements() {
            if let Some(b) = single(Some(s.as_node()))
                && !is_parens(&b)
            {
                self.check_expression(&b, Parent::Other);
            }
            self.visit_with(&s.as_node(), Next::Body(VOID));
        }
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.next = Next::None;
        let name = node.name();
        let assign = assignment_method(name.as_slice());
        let ctx = Ctx {
            void: (node.receiver().is_none() && name.as_slice() == b"initialize") || assign,
            setter: assign,
        };
        self.defs.push(assign);
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(p) = node.parameters() {
            self.visit_parameters_node(&p);
        }
        if let Some(b) = node.body() {
            self.visit_with(&b, Next::Body(ctx));
        }
        self.defs.pop();
    }

    fn visit_for_node(&mut self, node: &ForNode<'pr>) {
        self.next = Next::None;
        self.visit(&node.index());
        let coll = node.collection();
        // A `begin` collection `==` the body is in void context too.
        if (is_parens(&coll) || is_kwbegin(&coll))
            && slot_sexp(self.src, node.statements().map(|s| s.as_node()))
                == Some(node_sexp(self.src, &coll))
        {
            self.visit_with(&coll, Next::Body(VOID));
        } else {
            self.visit(&coll);
        }
        if let Some(s) = node.statements() {
            self.visit_with(&s.as_node(), Next::Body(VOID));
        }
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.next = Next::None;
        let Some(block) = literal_block(node) else {
            return ruby_prism::visit_call_node(self, node);
        };
        let name = node.name();
        let name = name.as_slice();
        self.with_block(name == b"each", |w| {
            if let Some(r) = node.receiver() {
                w.visit(&r);
            }
            if let Some(a) = node.arguments() {
                w.visit_arguments_node(&a);
            }
            w.on_block(name, block.body());
            if let Some(p) = block.parameters() {
                w.visit(&p);
            }
            if let Some(b) = block.body() {
                let ctx = Ctx {
                    void: name == b"each" || name == b"tap",
                    setter: false,
                };
                w.visit_with(&b, Next::Body(ctx));
            }
        });
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.next = Next::None;
        self.with_block(false, |w| ruby_prism::visit_lambda_node(w, node));
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        self.next = Next::None;
        let block = node.block().is_some_and(|b| b.as_block_node().is_some());
        if block {
            self.with_block(false, |w| ruby_prism::visit_super_node(w, node));
        } else {
            ruby_prism::visit_super_node(self, node);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        self.next = Next::None;
        if node.block().is_some() {
            self.with_block(false, |w| ruby_prism::visit_forwarding_super_node(w, node));
        } else {
            ruby_prism::visit_forwarding_super_node(self, node);
        }
    }
}
