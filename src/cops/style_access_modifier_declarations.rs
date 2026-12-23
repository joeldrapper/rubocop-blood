//! `Style/AccessModifierDeclarations`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every receiverless `private`,
//! `protected`, `public` and `module_function` send that is an access
//! modifier (`macro?`: in macro scope) and whose parent is not a `pair` or a
//! block. The Parser shapes this relies on:
//!
//! * `in_macro_scope?` walks Parser parents: the root, `class`/`module`/
//!   `sclass`, a class constructor (`Class.new ...` send or its block), or a
//!   `begin`/`kwbegin`/block/`if` (its condition only when equal to a branch) that is itself in macro
//!   scope. Prism's `StatementsNode` is transparent: a body of one statement
//!   is that statement, of two or more an implicit `begin`; `(...)` is a
//!   `begin`, `begin ... end` (without `rescue`/`else`/`ensure`) a `kwbegin`
//!   whose children are the statements; `else`/`elsif` belong to their `if`;
//!   a call with a literal block is the block's `send` (the block occupies the
//!   call's position), so such a modifier has a block parent.
//! * `right_siblings` are the following children of the Parser parent:
//!   statements of a `begin`/`kwbegin`, the `else` branch of an `if`
//!   (`unless` swaps the branches), nothing for a single-statement body.
//! * `processed_source.ast_with_comments` (Parser's associator) is only
//!   needed for statements and for the modifier's own argument: a statement
//!   gets the comments after its previous sibling's last line (or after its
//!   parent's header) as leading comments, and the comments after its last
//!   child that lie within it or on its last line.
//!
//! Upstream quirks kept: a single-statement block body is always accepted;
//! in inline style an `if` whose `else` branch is a `def` makes the modifier
//! in the `if` branch an offense; group corrections insert before the `end`
//! of the nearest `class`/`module`/`sclass` ancestor, however far up.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::{LineIndex, SourceFile};
use regex::bytes::Regex;
use ruby_prism::{CallNode, Node, StatementsNode, Visit};
use std::sync::LazyLock;

pub const COP_NAME: &str = "Style/AccessModifierDeclarations";

pub const COP: super::Cop = super::Cop {
    native: Some(&AccessModifierDeclarations),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 src + 5 default repos, difftest -a/-A (rails, mastodon, discourse, spec corpus); \
            copdiff and -a/-A file diffs under EnforcedStyle inline, each AllowModifiersOn* false, and inline \
            with each false (default repos, spec corpus, edge cases at Ruby 3.4 and 4.0: comments, CRLF, heredocs, \
            blocks, Struct.new, nested classes, attrs, alias_method, disable comments); Parser comment association \
            reproduced for statements only",
};

const MODIFIERS: [&[u8]; 4] = [b"private", b"protected", b"public", b"module_function"];
const ATTRS: [&[u8]; 4] = [b"attr", b"attr_reader", b"attr_writer", b"attr_accessor"];

/// The native-cop hook ([`super::NativeCop`]).
pub struct AccessModifierDeclarations;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Group,
    Inline,
}

struct Configured {
    style: Style,
    symbols: bool,
    attrs: bool,
    alias: bool,
    ruby_lt_4: bool,
    safe: bool,
}

impl super::NativeCop for AccessModifierDeclarations {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) {
            Some("group") => Style::Group,
            Some("inline") => Style::Inline,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        if cop_config.get("SupportedStyles").is_some() {
            let supported = cop_config.strings("SupportedStyles");
            let name = if style == Style::Group {
                "group"
            } else {
                "inline"
            };
            if !supported.iter().any(|s| s == name) {
                return Err("EnforcedStyle not in SupportedStyles".into());
            }
        }
        let truthy = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            style,
            symbols: truthy("AllowModifiersOnSymbols"),
            attrs: truthy("AllowModifiersOnAttrs"),
            alias: truthy("AllowModifiersOnAliasMethod"),
            ruby_lt_4: config.target_ruby_version() < 4.0,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if !file.nodes().calls().any(|(_, c)| candidate(&c)) {
            return vec![];
        }
        let src = file.source;
        let idx = src.line_index();
        let comments = associated_comments(&src.raw, &crate::directives::comments(file.parse), idx);
        let mut w = Walker {
            eq: super::util::ParserEq::for_file(file),
            cfg: self,
            src,
            raw: &src.raw,
            idx,
            comments,
            stack: vec![],
            out: vec![],
            errors: vec![],
        };
        let nodes = file.nodes();
        for (id, call) in nodes.calls() {
            if !candidate(&call) {
                continue;
            }
            // The old walk's stack: the branch nodes entered through
            // `visit`, plus the kinds it pushed when reached through typed
            // fields (unless the same node was on top), outermost first,
            // with the call (always entered: only `MatchWriteNode#call`, an
            // `=~`, is a typed field) on top.
            let mut chain: Vec<u32> = nodes.ancestors(id).collect();
            chain.reverse();
            chain.push(id);
            w.stack.clear();
            for a in chain {
                let n = nodes.node(a);
                let typed = matches!(
                    nodes.kind(a),
                    Kind::StatementsNode
                        | Kind::ArgumentsNode
                        | Kind::ElseNode
                        | Kind::BlockNode
                        | Kind::BlockArgumentNode
                        | Kind::EnsureNode
                        | Kind::RescueNode
                        | Kind::ParametersNode
                );
                if nodes.entered(a) || (typed && !w.stack.last().is_some_and(|t| same(t, n))) {
                    w.stack.push(dup(n));
                }
            }
            w.check(&call);
        }
        for begin in w.errors {
            if !file.enabled_lines(COP_NAME, begin.0, begin.1) {
                continue;
            }
            let (line, column) = idx.line_col(begin.2);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "Parser::ClobberingError".into(),
                message: "Parser::Source::TreeRewriter detected clobbering".into(),
            });
        }
        w.out
    }
}

// ---------------------------------------------------------------------------
// Comments.

/// One comment the associator may hand out.
#[derive(Clone, Copy, Debug)]
struct Cmt {
    begin: usize,
    end: usize,
    line: usize,
}

const WS: &str = r"[ \t\n\x0B\x0C\r]";

fn ascii_re(pat: &str) -> Regex {
    Regex::new(&format!("(?-u){pat}")).expect("static regex")
}

/// `Comment::Associator::MAGIC_COMMENT_RE`.
static MAGIC_RE: LazyLock<Regex> = LazyLock::new(|| {
    let names = "(?:frozen_string_literal|warn_indent|warn_past_scope)";
    ascii_re(&format!(
        r"(?m)^#{WS}*(?:-\*-{WS}*{names}:.*-\*-|{WS}*{names}:.*)$"
    ))
});
/// `Parser::Source::Buffer::ENCODING_RE`.
static ENCODING_RE: LazyLock<Regex> = LazyLock::new(|| {
    ascii_re(&format!(
        r"[ \t\n\x0B\x0C\r#](?:en)?coding{WS}*[:=]{WS}*[A-Za-z0-9_-]"
    ))
});

/// The file's comments minus those `advance_through_directives` skips
/// (never associated with any node).
fn associated_comments(
    raw: &[u8],
    all: &[crate::directives::Comment],
    idx: &LineIndex,
) -> Vec<Cmt> {
    let mut skip = 0;
    let text = |i: usize| all.get(i).map(|c| c.text(raw));
    if text(skip).is_some_and(|t| t.starts_with(b"#!")) {
        skip += 1;
    }
    if text(skip).is_some_and(|t| MAGIC_RE.is_match(t)) {
        skip += 1;
    }
    if text(skip).is_some_and(|t| ENCODING_RE.is_match(t)) {
        skip += 1;
    }
    all[skip..]
        .iter()
        .map(|c| Cmt {
            begin: c.begin,
            end: c.end,
            line: idx.line_of(c.begin),
        })
        .collect()
}

/// Where a node's leading comments may start.
#[derive(Clone, Copy, Debug)]
enum Bound {
    /// Anything before the node (the root).
    None,
    /// Comments on lines after this 0-based line (after the previous
    /// sibling, or the parent's header).
    AfterLine(usize),
    /// Comments starting at or after this offset (inside `(`/`begin`).
    AfterOffset(usize),
}

// ---------------------------------------------------------------------------
// Parser children.

/// A child of a Parser node.
enum PN<'pr> {
    Nil,
    N(Node<'pr>),
    /// An implicit `begin` (two or more statements) or a node that only
    /// matters by its position.
    R(usize, usize),
}

impl<'pr> PN<'pr> {
    fn range(&self) -> Option<(usize, usize)> {
        match self {
            PN::Nil => None,
            PN::N(n) => Some(loc(n)),
            PN::R(b, e) => Some((*b, *e)),
        }
    }

    fn node(&self) -> Option<&Node<'pr>> {
        match self {
            PN::N(n) => Some(n),
            _ => None,
        }
    }
}

fn loc(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// Whether `check` gets past its first returns (before it reads the stack).
fn candidate(call: &CallNode<'_>) -> bool {
    MODIFIERS.contains(&call.name().as_slice())
        && call.receiver().is_none()
        && !call.block().is_some_and(|b| b.as_block_node().is_some())
}

fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the
    // parse result's lifetime, and has no `Drop` impl; a bitwise copy is
    // just another handle to the same node.
    unsafe { std::ptr::read(n) }
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    loc(a) == loc(b) && std::mem::discriminant(a) == std::mem::discriminant(b)
}

/// A Parser `send` (not `csend`, not wrapped in a literal block).
fn as_send<'pr>(n: &Node<'pr>) -> Option<CallNode<'pr>> {
    let c = n.as_call_node()?;
    if c.is_safe_navigation() || c.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    Some(c)
}

/// A Parser `def` (no receiver).
fn is_def(n: &Node<'_>) -> bool {
    n.as_def_node().is_some_and(|d| d.receiver().is_none())
}

/// The call's Parser arguments (a block-pass counts).
fn parser_args<'pr>(c: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = c
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = c.block()
        && b.as_block_argument_node().is_some()
    {
        v.push(b);
    }
    v
}

fn stmts_pn<'pr>(s: Option<StatementsNode<'pr>>) -> PN<'pr> {
    let Some(s) = s else { return PN::Nil };
    let body: Vec<Node<'pr>> = s.body().iter().collect();
    match body.len() {
        0 => PN::Nil,
        1 => PN::N(body.into_iter().next().expect("one")),
        _ => {
            let (b, e) = loc(&s.as_node());
            PN::R(b, e)
        }
    }
}

fn body_pn<'pr>(body: Option<Node<'pr>>) -> PN<'pr> {
    match body {
        None => PN::Nil,
        Some(b) => match b.as_statements_node() {
            Some(s) => stmts_pn(Some(s)),
            None => PN::N(b),
        },
    }
}

/// `(send #global_const?({:Class :Module :Struct}) :new ...)` or
/// `(send #global_const?(:Data) :define ...)`.
fn ctor_send(n: &Node<'_>) -> bool {
    n.as_call_node()
        .is_some_and(|c| super::util::is_class_constructor_send(&c))
}

/// How a node hangs from its Parser parent, for `in_macro_scope?`.
#[derive(Clone, Copy, Debug)]
enum Link {
    /// The node is the root.
    Root,
    /// The parent is a `class`/`module`/`sclass`.
    Class,
    /// The parent is a class constructor send.
    Ctor,
    /// The parent is the node at this stack index (`(...)`, `kwbegin`,
    /// `if`).
    Wrapper(usize),
    /// The parent is a block at stack index `pos` (the call carrying it, or
    /// the lambda).
    Block {
        pos: usize,
        ctor: bool,
    },
    /// The parent is the implicit `begin` of the body owned by the node at
    /// this stack index.
    VirtualBegin(usize),
    Other,
}

// ---------------------------------------------------------------------------
// The walk.

struct Walker<'a, 'pr> {
    /// Parser node equality, for conditions ([`super::util::ParserEq::condition_is_branch`]).
    eq: super::util::ParserEq<'a>,
    cfg: &'a Configured,
    src: &'a SourceFile,
    raw: &'a [u8],
    idx: &'a LineIndex,
    comments: Vec<Cmt>,
    stack: Vec<Node<'pr>>,
    out: Vec<Offense>,
    /// Offense range and node start of each correction that raised.
    errors: Vec<(usize, usize, usize)>,
}

/// The Parser parent of a modifier, with what the cop asks of it.
struct Parent<'pr> {
    link: Link,
    children: Vec<PN<'pr>>,
    index: usize,
    first_bound: Bound,
    /// A Parser `begin` (not `kwbegin`).
    begin_type: bool,
}

impl<'a, 'pr> Walker<'a, 'pr> {
    fn line(&self, byte: usize) -> usize {
        self.idx.line_of(byte)
    }

    // -- Parser parents ----------------------------------------------------

    fn link(&self, i: usize) -> Link {
        if i == 0 {
            return Link::Root;
        }
        let me = &self.stack[i];
        let p = &self.stack[i - 1];
        if let Some(s) = p.as_statements_node() {
            if i < 2 {
                return Link::Other;
            }
            let o = i - 2;
            let owner = &self.stack[o];
            if owner.as_parentheses_node().is_some() {
                return Link::Wrapper(o);
            }
            if let Some(b) = owner.as_begin_node() {
                return if plain_kwbegin(&b) {
                    Link::Wrapper(o)
                } else {
                    Link::Other
                };
            }
            if s.body().iter().count() > 1 {
                return Link::VirtualBegin(o);
            }
            return self.owner_link(o);
        }
        if p.as_parentheses_node().is_some() {
            return Link::Wrapper(i - 1);
        }
        if p.as_if_node().is_some() || p.as_unless_node().is_some() {
            // An `elsif`, or the condition (or a pattern's guard).
            let elsif = p
                .as_if_node()
                .and_then(|f| f.subsequent())
                .is_some_and(|s| same(&s, me));
            if elsif || self.eq.condition_is_branch(p) {
                return Link::Wrapper(i - 1);
            }
            return Link::Other;
        }
        if p.as_arguments_node().is_some() && i >= 2 && ctor_send(&self.stack[i - 2]) {
            return Link::Ctor;
        }
        if p.as_class_node().is_some()
            || p.as_module_node().is_some()
            || p.as_singleton_class_node().is_some()
        {
            return Link::Class;
        }
        Link::Other
    }

    /// The link of a body owned by the node at `o` to that node.
    fn owner_link(&self, o: usize) -> Link {
        let owner = &self.stack[o];
        match owner {
            Node::ProgramNode { .. } => Link::Root,
            Node::ClassNode { .. } | Node::ModuleNode { .. } | Node::SingletonClassNode { .. } => {
                Link::Class
            }
            Node::BlockNode { .. } => {
                if o == 0 {
                    return Link::Other;
                }
                let call = &self.stack[o - 1];
                Link::Block {
                    pos: o - 1,
                    ctor: ctor_send(call),
                }
            }
            Node::LambdaNode { .. } => Link::Block {
                pos: o,
                ctor: false,
            },
            Node::IfNode { .. } | Node::UnlessNode { .. } => Link::Wrapper(o),
            Node::ElseNode { .. } => {
                if o > 0
                    && matches!(
                        &self.stack[o - 1],
                        Node::IfNode { .. } | Node::UnlessNode { .. }
                    )
                {
                    Link::Wrapper(o - 1)
                } else {
                    Link::Other
                }
            }
            _ => Link::Other,
        }
    }

    fn in_macro(&self, link: Link) -> bool {
        match link {
            Link::Root | Link::Class | Link::Ctor => true,
            Link::Other => false,
            Link::Wrapper(j) => self.in_macro(self.link(j)),
            Link::Block { pos, ctor } => ctor || self.in_macro(self.link(pos)),
            Link::VirtualBegin(o) => self.in_macro(self.owner_link(o)),
        }
    }

    /// The Parser children of the node owning a body (`class`, block, `if`
    /// ...), with the bound for a first child.
    fn owner_children(&self, o: usize) -> (Vec<PN<'pr>>, Bound) {
        let owner = &self.stack[o];
        if let Some(c) = owner.as_class_node() {
            let sup = c.superclass().map_or(PN::Nil, PN::N);
            return (
                vec![PN::N(c.constant_path()), sup, body_pn(c.body())],
                Bound::None,
            );
        }
        if let Some(m) = owner.as_module_node() {
            return (
                vec![PN::N(m.constant_path()), body_pn(m.body())],
                Bound::None,
            );
        }
        if let Some(s) = owner.as_singleton_class_node() {
            return (vec![PN::N(s.expression()), body_pn(s.body())], Bound::None);
        }
        if let Some(b) = owner.as_block_node() {
            let call = &self.stack[o - 1];
            let send = send_part_range(call);
            let mut v = vec![PN::R(send.0, send.1)];
            if let Some(p) = b.parameters()
                && p.as_block_parameters_node().is_some()
            {
                let (pb, pe) = loc(&p);
                v.push(PN::R(pb, pe));
            }
            v.push(body_pn(b.body()));
            return (v, Bound::None);
        }
        if let Some(l) = owner.as_lambda_node() {
            let op = l.operator_loc();
            let mut v = vec![PN::R(op.start() as usize, op.end() as usize)];
            if let Some(p) = l.parameters()
                && p.as_block_parameters_node().is_some()
            {
                let (pb, pe) = loc(&p);
                v.push(PN::R(pb, pe));
            }
            v.push(body_pn(l.body()));
            return (v, Bound::None);
        }
        if owner.as_if_node().is_some() || owner.as_unless_node().is_some() {
            return (if_children(owner), Bound::AfterOffset(loc(owner).0));
        }
        if owner.as_else_node().is_some() && o > 0 {
            return self.owner_children(o - 1);
        }
        (vec![], Bound::None)
    }

    /// The parent of the modifier at stack index `i`, given its link.
    fn parent(&self, i: usize, link: Link) -> Parent<'pr> {
        let me = &self.stack[i];
        let mut par = Parent {
            link,
            children: vec![],
            index: usize::MAX,
            first_bound: Bound::None,
            begin_type: false,
        };
        match link {
            Link::Root | Link::Other | Link::Block { .. } => {}
            Link::VirtualBegin(o) => {
                let s = self.stack[i - 1].as_statements_node().expect("statements");
                par.children = s.body().iter().map(PN::N).collect();
                par.begin_type = true;
                let (oc, ob) = self.owner_children(o);
                let (sb, se) = loc(&s.as_node());
                let k = oc.iter().position(|c| c.range() == Some((sb, se)));
                par.first_bound = match k {
                    Some(k) => bound_among(&oc, k, ob, self.idx),
                    None => Bound::AfterOffset(sb),
                };
            }
            Link::Wrapper(o) => {
                let w = &self.stack[o];
                if let Some(p) = w.as_parentheses_node() {
                    par.begin_type = true;
                    par.first_bound = Bound::AfterOffset(loc(w).0);
                    par.children = match p.body() {
                        Some(b) => match b.as_statements_node() {
                            Some(s) => s.body().iter().map(PN::N).collect(),
                            None => vec![PN::N(b)],
                        },
                        None => vec![],
                    };
                } else if let Some(b) = w.as_begin_node() {
                    par.first_bound = Bound::AfterOffset(loc(w).0);
                    par.children = b
                        .statements()
                        .map(|s| s.body().iter().map(PN::N).collect())
                        .unwrap_or_default();
                } else {
                    par.children = if_children(w);
                    par.first_bound = Bound::AfterOffset(loc(w).0);
                }
            }
            Link::Class => {
                // The class owns the statement through its statements node,
                // or directly (name, superclass).
                let o = if self.stack[i - 1].as_statements_node().is_some() {
                    i - 2
                } else {
                    i - 1
                };
                par.children = self.owner_children(o).0;
            }
            Link::Ctor => {
                let call = self.stack[i - 2].as_call_node().expect("call");
                par.children = call.receiver().map(PN::N).into_iter().collect();
                par.children
                    .extend(parser_args(&call).into_iter().map(PN::N));
                par.first_bound = Bound::AfterOffset(loc(&call.as_node()).0);
            }
        }
        par.index = par
            .children
            .iter()
            .position(|c| c.node().is_some_and(|n| same(n, me)))
            .unwrap_or(usize::MAX);
        par
    }

    // -- The cop -----------------------------------------------------------

    fn check(&mut self, call: &CallNode<'pr>) {
        let name = call.name().as_slice();
        if !MODIFIERS.contains(&name) || call.receiver().is_some() {
            return;
        }
        // A literal block makes the send the block's `send_node`: its parent
        // is the block (`allowed?`).
        if call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        let i = self.stack.len() - 1;
        let link = self.link(i);
        if !self.in_macro(link) {
            return;
        }
        if let Link::Block { .. } = link {
            return;
        }
        let args = parser_args(call);
        let with_symbol = with_symbol(&args);
        if args.iter().any(|a| a.as_splat_node().is_some()) && !with_symbol {
            return;
        }
        if self.allowed_by_options(&args, with_symbol) {
            return;
        }
        let par = self.parent(i, link);
        let offense = match self.cfg.style {
            Style::Group => {
                let early = match link {
                    Link::Root => with_symbol,
                    Link::Wrapper(j) => {
                        matches!(
                            &self.stack[j],
                            Node::IfNode { .. } | Node::UnlessNode { .. }
                        )
                    }
                    _ => false,
                };
                !early && !args.is_empty() && !self.right_siblings_same_inline_method(call, &par)
            }
            Style::Inline => args.is_empty() && self.inlinable(&par, &grouped_defs(&par)),
        };
        if !offense {
            return;
        }
        let sel = call.message_loc().expect("selector");
        let (sb, se) = (sel.start() as usize, sel.end() as usize);
        let selector = self.src.text(sb, se).into_owned();
        let message = match self.cfg.style {
            Style::Group => format!("`{selector}` should not be inlined in method definitions."),
            Style::Inline => format!("`{selector}` should be inlined in method definitions."),
        };
        let corrector = match self.cfg.style {
            Style::Group => self.correct_group(i, call, &args, with_symbol, &par),
            Style::Inline => self.correct_inline(call, &par),
        };
        let mut o = super::util::offense(COP_NAME, Severity::Convention, message, sb, se, None);
        o.correction_safe = self.cfg.safe;
        match corrector {
            Ok(c) if !c.is_empty() => {
                o.correctable = true;
                o.corrector = Some(c);
            }
            Ok(_) => {}
            Err(()) => {
                self.errors.push((sb, se, loc(&call.as_node()).0));
                return;
            }
        }
        self.out.push(o);
    }

    /// `allow_modifiers_on_symbols?`, `..._attrs?`, `..._alias_method?`.
    fn allowed_by_options(&self, args: &[Node<'pr>], with_symbol: bool) -> bool {
        if self.cfg.symbols && with_symbol {
            return true;
        }
        let single_send = || {
            if args.len() != 1 {
                return None;
            }
            as_send(&args[0]).filter(|c| c.receiver().is_none())
        };
        if self.cfg.attrs
            && let Some(c) = single_send()
            && ATTRS.contains(&c.name().as_slice())
            && !parser_args(&c).is_empty()
        {
            return true;
        }
        if self.cfg.alias
            && let Some(c) = single_send()
            && c.name().as_slice() == b"alias_method"
            && parser_args(&c).len() == 2
        {
            return true;
        }
        false
    }

    /// `find_corresponding_def_nodes`: each node's range, with its index
    /// among the parent's children for the definitions a symbol names.
    fn corresponding_defs(
        &self,
        args: &[Node<'pr>],
        with_symbol: bool,
        par: &Parent<'pr>,
    ) -> Vec<((usize, usize), Option<usize>)> {
        if with_symbol {
            let names: Vec<Vec<u8>> = args
                .iter()
                .filter_map(|a| a.as_symbol_node())
                .map(|s| s.unescaped().to_vec())
                .collect();
            let defs: Vec<((usize, usize), Option<usize>)> = par
                .children
                .iter()
                .enumerate()
                .filter_map(|(k, c)| c.node().map(|n| (k, n)))
                .filter(|(_, n)| {
                    is_def(n)
                        && n.as_def_node().is_some_and(|d| {
                            names.iter().any(|m| m.as_slice() == d.name().as_slice())
                        })
                })
                .map(|(k, n)| (loc(n), Some(k)))
                .collect();
            if defs.len() == names.len() {
                defs
            } else {
                vec![]
            }
        } else {
            args.first().map(|a| (loc(a), None)).into_iter().collect()
        }
    }

    /// `right_siblings_same_inline_method?`.
    fn right_siblings_same_inline_method(&self, call: &CallNode<'pr>, par: &Parent<'pr>) -> bool {
        if par.index == usize::MAX {
            return false;
        }
        par.children[par.index + 1..].iter().any(|sib| {
            let Some(s) = sib.node().and_then(as_send) else {
                return false;
            };
            if s.name().as_slice() != call.name().as_slice() {
                return false;
            }
            // `correctable_group_offense?`: not `allowed?` (the sibling shares
            // the modifier's parent, so only its receiver and arguments
            // matter), inlined, with corresponding definitions.
            if s.receiver().is_some() {
                return false;
            }
            let args = parser_args(&s);
            if args.is_empty() {
                return false;
            }
            let ws = with_symbol(&args);
            if args.iter().any(|a| a.as_splat_node().is_some()) && !ws {
                return false;
            }
            if self.allowed_by_options(&args, ws) {
                return false;
            }
            !self.corresponding_defs(&args, ws, par).is_empty()
        })
    }

    /// `inlinable?`.
    fn inlinable(&self, par: &Parent<'pr>, defs: &[usize]) -> bool {
        if defs.is_empty() {
            return false;
        }
        defs.iter().all(|&k| {
            let Some(d) = par.children[k].node().and_then(|n| n.as_def_node()) else {
                return true;
            };
            if d.end_keyword_loc().is_some() {
                return true;
            }
            match endless_body(&d) {
                Some(body) => !self.body_unsafe_to_inline(&body),
                None => true,
            }
        })
    }

    fn body_unsafe_to_inline(&self, body: &Node<'pr>) -> bool {
        let mut f = DoBlockFinder { found: false };
        f.visit(body);
        if f.found {
            return true;
        }
        self.cfg.ruby_lt_4 && command_body(body)
    }

    // -- Comments ----------------------------------------------------------

    /// Leading comments of a node starting at `start`.
    fn leading(&self, bound: Bound, start: usize) -> Vec<Cmt> {
        self.comments
            .iter()
            .filter(|c| c.end <= start)
            .filter(|c| match bound {
                Bound::None => true,
                Bound::AfterLine(l) => c.line > l,
                Bound::AfterOffset(o) => c.begin >= o,
            })
            .copied()
            .collect()
    }

    fn child_bound(&self, par: &Parent<'pr>, k: usize) -> Bound {
        bound_among(&par.children, k, par.first_bound, self.idx)
    }

    /// `RangeHelp#range_with_comments_and_lines` (only leading comments can
    /// widen the whole lines) for removal, or the node itself when it does
    /// not have its lines to itself (`remove_nodes`).
    fn removal(&self, b: usize, e: usize, leading: &[Cmt]) -> (usize, usize) {
        if !self.on_own_lines(b, e) {
            return (b, e);
        }
        let start = leading.first().map_or(b, |c| c.begin.min(b));
        let edit = super::util::whole_lines_removal(self.raw, start, e);
        (edit.begin, edit.end)
    }

    /// `on_own_lines?`.
    fn on_own_lines(&self, b: usize, e: usize) -> bool {
        let ls = super::util::line_start_of(self.src, b);
        let le = super::util::line_end_of(self.raw, e).max(e);
        let ws = |x: &u8| super::util::is_space(*x) || *x == 0;
        self.raw[ls..b].iter().all(ws) && self.raw[e..le].iter().all(ws)
    }

    fn text(&self, b: usize, e: usize) -> String {
        self.src.text(b, e).into_owned()
    }

    // -- Corrections -------------------------------------------------------

    fn correct_group(
        &self,
        i: usize,
        call: &CallNode<'pr>,
        args: &[Node<'pr>],
        with_symbol: bool,
        par: &Parent<'pr>,
    ) -> Result<Corrector, ()> {
        let mut c = Corrector::new(self.raw.len());
        let defs = self.corresponding_defs(args, with_symbol, par);
        if defs.is_empty() {
            return Ok(c);
        }
        let (nb, ne) = super::util::send_range(call);
        let name = String::from_utf8_lossy(call.name().as_slice()).into_owned();
        let bound = if par.index == usize::MAX {
            Bound::None
        } else {
            self.child_bound(par, par.index)
        };
        let lead = self.leading(bound, nb);
        // Comments after the last argument, within the send or on its last
        // line, stay with the send.
        let last_arg_line = args.last().map(|a| self.line(loc(a).1));
        let last_line = self.line(ne);
        let trailing: Vec<Cmt> = self
            .comments
            .iter()
            .filter(|cm| cm.begin >= nb)
            .filter(|cm| last_arg_line.is_none_or(|l| cm.line > l))
            .filter(|cm| cm.end <= ne || cm.line == last_line)
            .copied()
            .collect();
        let mut parts: Vec<String> = lead
            .iter()
            .chain(trailing.iter())
            .map(|cm| self.text(cm.begin, cm.end))
            .collect();
        for ((b, e), _) in &defs {
            parts.push(self.text(*b, *e));
        }
        let source = parts.join("\n");
        let arg_less = if matches!(par.link, Link::Root) {
            None
        } else {
            par.children.iter().find_map(|ch| {
                let s = ch.node().and_then(as_send)?;
                (s.name().as_slice() == call.name().as_slice() && parser_args(&s).is_empty())
                    .then_some(s)
            })
        };
        let ancestor = self.stack[..i].iter().rev().find_map(|n| {
            if let Some(c) = n.as_class_node() {
                Some(c.end_keyword_loc())
            } else if let Some(m) = n.as_module_node() {
                Some(m.end_keyword_loc())
            } else {
                n.as_singleton_class_node().map(|s| s.end_keyword_loc())
            }
        });
        if let Some(a) = arg_less {
            let (ab, ae) = super::util::send_range(&a);
            c.insert_after(ab, ae, format!("\n\n{source}"))
                .map_err(|_| ())?;
        } else if let Some(end_kw) = ancestor {
            let (eb, ee) = (end_kw.start() as usize, end_kw.end() as usize);
            let mut s = format!("{name}\n\n{source}\n");
            if !super::util::begins_its_line(self.src, eb) {
                s = format!("\n{s}");
            }
            c.insert_before(eb, ee, s).map_err(|_| ())?;
        } else {
            c.replace(nb, ne, format!("{name}\n\n{source}"))
                .map_err(|_| ())?;
            return Ok(c);
        }
        for &((b, e), k) in &defs {
            let lead = match k {
                Some(k) => self.leading(self.child_bound(par, k), b),
                None => self.leading(Bound::AfterOffset(nb), b),
            };
            let (rb, re) = self.removal(b, e, &lead);
            c.remove(rb, re).map_err(|_| ())?;
        }
        let (rb, re) = self.removal(nb, ne, &lead);
        c.remove(rb, re).map_err(|_| ())?;
        Ok(c)
    }

    fn correct_inline(&self, call: &CallNode<'pr>, par: &Parent<'pr>) -> Result<Corrector, ()> {
        let mut c = Corrector::new(self.raw.len());
        let (nb, ne) = super::util::send_range(call);
        if par.begin_type && par.index != usize::MAX {
            let k = par.index + 1;
            let next = par.children.get(k).and_then(|n| n.node());
            let end_pos = match next {
                None => ne,
                Some(n) => {
                    let (b, _) = loc(n);
                    if n.as_parentheses_node().is_some() {
                        b
                    } else {
                        let line = self.line(b);
                        self.leading(self.child_bound(par, k), b)
                            .iter()
                            .find(|cm| cm.line < line)
                            .map_or(b, |cm| cm.begin)
                    }
                }
            };
            c.remove(nb, end_pos.max(nb)).map_err(|_| ())?;
        } else {
            let bound = if par.index == usize::MAX {
                Bound::None
            } else {
                self.child_bound(par, par.index)
            };
            let lead = self.leading(bound, nb);
            let (rb, re) = self.removal(nb, ne, &lead);
            c.remove(rb, re).map_err(|_| ())?;
        }
        let name = String::from_utf8_lossy(call.name().as_slice()).into_owned();
        for k in grouped_defs(par) {
            let Some((b, e)) = par.children[k].range() else {
                continue;
            };
            c.insert_before(b, e, format!("{name} ")).map_err(|_| ())?;
        }
        Ok(c)
    }
}

/// The bound for `children[k]`: after the last line of the preceding child
/// in source order, else `first`.
fn bound_among(children: &[PN<'_>], k: usize, first: Bound, idx: &LineIndex) -> Bound {
    let Some((start, _)) = children.get(k).and_then(|c| c.range()) else {
        return first;
    };
    let prev = children
        .iter()
        .filter_map(|c| c.range())
        .filter(|r| r.0 < start)
        .max_by_key(|r| r.0);
    match prev {
        Some((_, e)) => Bound::AfterLine(idx.line_of(e)),
        None => first,
    }
}

/// `begin ... end` without `rescue`/`else`/`ensure`: a `kwbegin` whose
/// children are the statements.
fn plain_kwbegin(b: &ruby_prism::BeginNode<'_>) -> bool {
    b.begin_keyword_loc().is_some()
        && b.rescue_clause().is_none()
        && b.else_clause().is_none()
        && b.ensure_clause().is_none()
}

/// Parser's `(if cond if_true if_false)` children.
fn if_children<'pr>(n: &Node<'pr>) -> Vec<PN<'pr>> {
    if let Some(f) = n.as_if_node() {
        let els = match f.subsequent() {
            None => PN::Nil,
            Some(s) => match s.as_else_node() {
                Some(e) => stmts_pn(e.statements()),
                None => PN::N(s),
            },
        };
        return vec![PN::N(f.predicate()), stmts_pn(f.statements()), els];
    }
    if let Some(u) = n.as_unless_node() {
        let els = u
            .else_clause()
            .map_or(PN::Nil, |e| stmts_pn(e.statements()));
        return vec![PN::N(u.predicate()), els, stmts_pn(u.statements())];
    }
    vec![]
}

/// The range of the Parser `send` (or `super`/`zsuper`) a literal block
/// belongs to.
fn send_part_range(call: &Node<'_>) -> (usize, usize) {
    if let Some(c) = call.as_call_node() {
        return super::util::send_range(&c);
    }
    if let Some(s) = call.as_super_node() {
        let start = s.keyword_loc().start() as usize;
        let mut end = s.keyword_loc().end() as usize;
        if let Some(a) = s.arguments() {
            end = end.max(a.location().end() as usize);
        }
        if let Some(r) = s.rparen_loc() {
            end = end.max(r.end() as usize);
        }
        return (start, end);
    }
    let (b, _) = loc(call);
    (b, b + 5)
}

/// `access_modifier_with_symbol?` on the arguments.
fn with_symbol(args: &[Node<'_>]) -> bool {
    if args.is_empty() {
        return false;
    }
    if args.iter().all(|a| a.as_symbol_node().is_some()) {
        return true;
    }
    if args.len() != 1 {
        return false;
    }
    let Some(splat) = args[0].as_splat_node() else {
        return false;
    };
    let Some(e) = splat.expression() else {
        return false;
    };
    if let Some(arr) = e.as_array_node() {
        return arr.opening_loc().is_some_and(|o| {
            let s = o.as_slice();
            s.starts_with(b"%i") || s.starts_with(b"%I")
        });
    }
    super::util::is_const(&e) || as_send(&e).is_some()
}

/// `select_grouped_def_nodes`.
fn grouped_defs(par: &Parent<'_>) -> Vec<usize> {
    if par.index == usize::MAX {
        return vec![];
    }
    let mut out = vec![];
    for (k, sib) in par.children.iter().enumerate().skip(par.index + 1) {
        let PN::N(n) = sib else {
            continue;
        };
        if let Some(s) = as_send(n)
            && s.receiver().is_none()
            && MODIFIERS.contains(&s.name().as_slice())
            && parser_args(&s).is_empty()
        {
            break;
        }
        if is_def(n) {
            out.push(k);
        }
    }
    out
}

/// The Parser body of an endless `def`.
fn endless_body<'pr>(d: &ruby_prism::DefNode<'pr>) -> Option<Node<'pr>> {
    let b = d.body()?;
    if let Some(s) = b.as_statements_node() {
        let body: Vec<Node<'pr>> = s.body().iter().collect();
        if body.len() == 1 {
            return body.into_iter().next();
        }
        return None;
    }
    Some(b)
}

/// Finds a `do ... end` block that is not a `->` lambda.
struct DoBlockFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for DoBlockFinder {
    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        if node.opening_loc().as_slice() == b"do" {
            self.found = true;
        }
        ruby_prism::visit_block_node(self, node);
    }
}

/// `command_body?`.
fn command_body(body: &Node<'_>) -> bool {
    if let Some(r) = body.as_rescue_modifier_node() {
        return command_body(&r.expression());
    }
    if let Some(c) = as_send(body)
        && c.name().as_slice() == b"!"
        && c.message_loc().is_some_and(|m| m.as_slice() == b"not")
        && !c.closing_loc().is_some_and(|l| l.as_slice() == b")")
    {
        return true;
    }
    command_call(body)
}

/// `EndlessMethodBodyHelp#command_call?`.
fn command_call(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        let args = parser_args(&c);
        return !args.is_empty()
            && !c.closing_loc().is_some_and(|l| l.as_slice() == b")")
            && !super::util::operator_method(c.name().as_slice())
            && !c.is_attribute_write();
    }
    if let Some(r) = node.as_return_node() {
        return r.arguments().is_some();
    }
    if let Some(s) = node.as_super_node() {
        let has_args = s.arguments().is_some()
            || s.block()
                .is_some_and(|b| b.as_block_argument_node().is_some());
        return has_args && s.rparen_loc().is_none();
    }
    if let Some(y) = node.as_yield_node() {
        return y.arguments().is_some() && y.rparen_loc().is_none();
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn style_access_modifier_declarations_symbols() {
        let src = b"private :a, :b\nprivate *%i[a]\nprivate *names\nprivate *FOO\n";
        let parse = ruby_prism::parse(src);
        let stmts = parse.node().as_program_node().unwrap().statements();
        let res: Vec<bool> = stmts
            .body()
            .iter()
            .map(|n| with_symbol(&parser_args(&n.as_call_node().unwrap())))
            .collect();
        assert_eq!(res, [true, true, true, true]);
    }

    #[test]
    fn style_access_modifier_declarations_command_body() {
        for (src, want) in [
            (&b"def foo = bar baz rescue nil"[..], true),
            (b"def foo = not bar", true),
            (b"def foo = bar(baz)", false),
            (b"def foo = a + b", false),
            (b"def foo = super baz", true),
            (b"def foo = yield(baz)", false),
        ] {
            let parse = ruby_prism::parse(src);
            let stmts = parse.node().as_program_node().unwrap().statements();
            let d = stmts.body().iter().next().unwrap();
            let body = endless_body(&d.as_def_node().unwrap()).unwrap();
            assert_eq!(
                command_body(&body),
                want,
                "{}",
                String::from_utf8_lossy(src)
            );
        }
    }
}
