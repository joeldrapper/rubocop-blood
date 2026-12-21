//! `Style/Documentation`, on a Parser-shaped view of Prism's AST.
//!
//! Upstream (rubocop 1.92.3) decides almost everything through
//! `processed_source.ast_with_comments`, Parser's `Comment::Associator`
//! (`associate_by_identity`): which comments precede a class, which comment
//! sits on its name (`#:nodoc:`), and, for `#:nodoc: all`, which comment sits
//! on the first child of every ancestor. The associator walks the whole
//! Parser AST, and a comment goes to whichever node consumes it first, so the
//! answer for one node depends on every node before it. This file therefore
//! rebuilds the Parser tree from Prism ([`Tree`]: node types where they
//! matter, expression ranges, and children with `nil` and non-node children
//! kept in place) and runs the associator on it literally. The same tree
//! answers the cop's own Parser questions: `node.body`, `begin_type?`,
//! `children.first` up the parent chain, `include_statement_only?` (which
//! recurses through every child and fails on any `nil` or symbol), and the
//! `outer_module` search.
//!
//! The Parser shapes that differ from Prism and matter here:
//!
//! * A body of two or more statements is a `begin` (the associator never
//!   gives a `begin` leading comments); one statement is the node itself;
//!   parentheses and `#{}` are `begin` too. `begin ... end` is `kwbegin`.
//! * `rescue`/`ensure` clauses wrap the body in `rescue`/`ensure` nodes that
//!   start at the body (so they, not a class at the top of the body, take the
//!   comments before it), with the builder's `eh_keyword_map` ranges.
//! * A call with a literal block is `(block (send ...) (args) body)`; the
//!   `send` ends before `do`/`{` and decorating comments after `do` go to it.
//!   `->` is `(send nil :lambda)` (the Parser gem's builder).
//! * `elsif` ranges stop before `end`; `when` ranges at the body; heredoc
//!   strings span only their opener but the associator always enters them.
//! * Multi-line strings (and heredocs of two or more lines) are `dstr`, an
//!   empty heredoc is a childless `dstr`, and an empty regexp is
//!   `(regexp (regopt))`: these decide `include_statement_only?` and the
//!   `{sym str}` argument of `private_constant`.
//!
//! Upstream quirks kept: `"\s+all\s*$"` is interpolated from a double-quoted
//! string, so `#:nodoc: all` needs spaces (not tabs); `nodoc_comment?` stops
//! at the first ancestor whose first child is `nil`; `outer_module` searches
//! the whole class, superclass and body included; the identifier joins with
//! `::` and replaces only the first `::::`; `__ENCODING__` is
//! `Encoding::UTF_8` (`emit_encoding` is off); an identifier whose namespace
//! is not a constant, `cbase`, `self`, a call or a variable makes upstream
//! raise (`NoMethodError`, `namespace` on that node's `RuboCop::AST` class),
//! so the class gets no offense and we report the same cop error at it.
//!
//! Names, source slices and comment text are decoded with the file's
//! encoding (`SourceFile::decode_bytes`), as Parser's UTF-8 buffer has them.
//!
//! `AllCops: UseProjectIndex` sends the cop to the bridge (see
//! `docs/project-index.md`); without an index upstream is file-local, which
//! is what runs here.

use super::nodes::{Kind, NodeIndex};
use crate::config::value::Value;
use crate::config::{Config as RcConfig, CopConfig};
use crate::offense::{Offense, Severity};
use regex::bytes::Regex;
use ruby_prism::{Node, Visit};
use std::sync::LazyLock;

pub const COP_NAME: &str = "Style/Documentation";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Documentation),
    notes: "Parser comment association rebuilt on Prism. Verified 0 diffs: spec corpus, 5 repos src + default; AllowedConstants (plain and non-ASCII names; namespaced names, which never match the short name upstream either), Style/CommentAnnotation Keywords (custom, empty, non-ASCII), AllCops Preview (--preview and Preview: true disable it, an explicit Enabled: true keeps it), default/replaced/merged/empty Exclude and spec/test Include, at TargetRubyVersion 2.7 (Parser) and 3.4 (Prism); edge cases (:nodoc: and :nodoc: all, annotations, magic and directive comments, namespaces, include-only, constants-only, private_constant, Struct.new/Class.new, class << self, heredocs, CRLF, ISO-8859-1 names and comments). UseProjectIndex goes to the bridge; names it cannot qualify (`class (A)::B`) give upstream's cop error",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct Documentation;

/// The configuration the cop reads.
#[derive(Debug, Clone, Default)]
pub struct Settings {
    /// `AllowedConstants`, as names.
    pub allowed_constants: Vec<String>,
    /// `Style/CommentAnnotation` `Keywords`.
    pub keywords: Vec<String>,
    /// The `parser_whitequark` engine (the Parser gem) parses the file.
    pub whitequark: bool,
}

impl super::NativeCop for Documentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &RcConfig,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // With the project index, upstream also consults other definition
        // sites (`documented_elsewhere?`): leave that to the bridge.
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        // `cop_config.fetch('AllowedConstants', []).map(&:intern)`.
        let allowed_constants = match cop_config.get("AllowedConstants") {
            None => vec![],
            Some(Value::Array(items)) => items
                .iter()
                .map(|v| match v {
                    Value::Str(s) | Value::Sym(s) => Ok(s.clone()),
                    _ => Err(format!("AllowedConstants item {}", v.inspect())),
                })
                .collect::<Result<_, _>>()?,
            Some(v) => return Err(format!("AllowedConstants {}", v.inspect())),
        };
        // `config.for_cop('Style/CommentAnnotation')['Keywords']`, given to
        // `Regexp.union` after `sort_by`.
        let keywords = match config
            .for_cop("Style/CommentAnnotation")
            .and_then(|c| c.get("Keywords"))
        {
            Some(Value::Array(items)) => items
                .iter()
                .map(|v| match v {
                    Value::Str(s) => Ok(s.clone()),
                    _ => Err(format!("Keywords item {}", v.inspect())),
                })
                .collect::<Result<_, _>>()?,
            v => return Err(format!("Style/CommentAnnotation Keywords {v:?}")),
        };
        Ok(Box::new(Configured::new(Settings {
            allowed_constants,
            keywords,
            whitequark: config.parser_engine() == "parser_whitequark",
        })))
    }
}

/// The cop for one configuration.
pub struct Configured {
    settings: Settings,
    /// `AnnotationComment#regex` (`None`: no keywords, never matches).
    annotation: Option<onig::Regex>,
}

impl Configured {
    pub fn new(settings: Settings) -> Configured {
        let annotation = annotation_regex(&settings.keywords);
        Configured {
            settings,
            annotation,
        }
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments = crate::directives::comments(file.parse);
        let lines = file.source.line_index();
        // Names and source text as Parser's buffer has them: in UTF-8.
        let decode = |b: &[u8]| file.source.decode_bytes(b).into_owned();
        let (offenses, raised) = check_indexed(
            &file.source.raw,
            file.nodes(),
            &file.parse.node(),
            &comments,
            lines,
            self,
            &decode,
        );
        for r in raised {
            let (line, column) = lines.line_col(r.at);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: format!(
                    "undefined method `namespace' for an instance of RuboCop::AST::{}",
                    r.class
                ),
            });
        }
        offenses
    }
}

// ---------------------------------------------------------------------------
// Regexps.

/// Ruby's ASCII `\s`.
const WS: &str = r"[ \t\n\x0B\x0C\r]";

/// `AnnotationComment#regex`:
/// `/^(# ?)(\b#{Regexp.union(keywords sorted by -length)}\b)(\s*:)?(\s+)?(\S+)?/i`,
/// compiled with Ruby's semantics (Unicode `\b`, ASCII `\s`).
fn annotation_regex(keywords: &[String]) -> Option<onig::Regex> {
    if keywords.is_empty() {
        return None; // `Regexp.union([])` is `/(?!)/`
    }
    let mut sorted: Vec<&String> = keywords.iter().collect();
    sorted.sort_by_key(|k| std::cmp::Reverse(k.chars().count()));
    let alts = sorted
        .iter()
        .map(|k| ruby_escape(k))
        .collect::<Vec<_>>()
        .join("|");
    let pat = format!(r"^(# ?)(\b(?:{alts})\b)(\s*:)?(\s+)?(\S+)?");
    crate::config::regex::compile(&pat, 1).ok()
}

/// `Regexp.escape`, as far as the compiled pattern is concerned.
fn ruby_escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0C' => out.push_str("\\f"),
            '\x0B' => out.push_str("\\v"),
            c if c.is_ascii() && !c.is_ascii_alphanumeric() && c != '_' => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out
}

fn ascii_re(pat: &str) -> Regex {
    Regex::new(&format!("(?-u){pat}")).expect("static regex")
}

/// `interpreter_directive_comment?`.
static INTERPRETER_RE: LazyLock<Regex> =
    LazyLock::new(|| ascii_re(&format!(r"(?m)^#{WS}*(frozen_string_literal|encoding):")));
/// `Util#comment_line?`.
static COMMENT_LINE_RE: LazyLock<Regex> = LazyLock::new(|| ascii_re(&format!(r"(?m)^{WS}*#")));
/// `nodoc?` (`"\s+all\s*$"` is a double-quoted string: `\s` is a space).
static NODOC_RE: LazyLock<Regex> = LazyLock::new(|| ascii_re(&format!(r"(?m)^#{WS}*:nodoc:")));
static NODOC_ALL_RE: LazyLock<Regex> =
    LazyLock::new(|| ascii_re(&format!(r"(?m)^#{WS}*:nodoc: +all *$")));
/// `Comment::Associator::MAGIC_COMMENT_RE`
/// (`/^#\s*(-\*-|)\s*(frozen_string_literal|warn_indent|warn_past_scope):.*\1$/`).
static MAGIC_RE: LazyLock<Regex> = LazyLock::new(|| {
    let names = "(?:frozen_string_literal|warn_indent|warn_past_scope)";
    ascii_re(&format!(
        r"(?m)^#{WS}*(?:-\*-{WS}*{names}:.*-\*-|{WS}*{names}:.*)$"
    ))
});
/// `Parser::Source::Buffer::ENCODING_RE` (every alternative needs one
/// name character).
static ENCODING_RE: LazyLock<Regex> = LazyLock::new(|| {
    ascii_re(&format!(
        r"[ \t\n\x0B\x0C\r#](?:en)?coding{WS}*[:=]{WS}*[A-Za-z0-9_-]"
    ))
});

// ---------------------------------------------------------------------------
// The Parser-shaped tree.

/// The Parser node types the cop and the associator tell apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum K {
    /// `begin` (statements, parentheses, `#{}`): no leading comments.
    Begin,
    Class,
    Module,
    Const,
    Casgn,
    Send,
    Csend,
    Sym,
    Str,
    Dstr,
    Other,
}

/// One of a Parser node's children.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Slot {
    Nil,
    /// A symbol, string or number.
    Atom,
    N(usize),
}

struct PNode<'pr> {
    kind: K,
    /// `loc.expression` (byte offsets).
    start: usize,
    end: usize,
    /// Whether it has a `loc.expression` (`(args)` without pipes has none).
    expr: bool,
    /// `loc` is a `Map::Heredoc`.
    heredoc: bool,
    slots: Vec<Slot>,
    parent: Option<usize>,
    /// A class or module's identifier.
    ident: Option<Node<'pr>>,
    /// A send's method name.
    name: &'pr [u8],
}

struct Tree<'pr> {
    nodes: Vec<PNode<'pr>>,
    root: Option<usize>,
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

struct Builder<'pr> {
    nodes: Vec<PNode<'pr>>,
    /// The Parser gem's lexer: a name starting with a non-ASCII letter is
    /// not a constant.
    whitequark: bool,
    /// Children collected by the generic walker (see the `Visit` impl).
    pending: Vec<Slot>,
}

impl<'pr> Builder<'pr> {
    fn build(root: &Node<'pr>, whitequark: bool) -> Tree<'pr> {
        let mut b = Builder {
            nodes: Vec::new(),
            whitequark,
            pending: Vec::new(),
        };
        let root = match b.conv(root) {
            Slot::N(i) => Some(i),
            _ => None,
        };
        let mut nodes = b.nodes;
        for i in 0..nodes.len() {
            for k in 0..nodes[i].slots.len() {
                if let Slot::N(c) = nodes[i].slots[k] {
                    nodes[c].parent = Some(i);
                }
            }
        }
        Tree { nodes, root }
    }

    fn not_const(&self, name: &[u8]) -> bool {
        self.whitequark && name.first().is_some_and(|&b| b >= 0x80)
    }

    fn add(&mut self, kind: K, start: usize, end: usize, slots: Vec<Slot>) -> usize {
        self.nodes.push(PNode {
            kind,
            start,
            end,
            expr: true,
            heredoc: false,
            slots,
            parent: None,
            ident: None,
            name: b"",
        });
        self.nodes.len() - 1
    }

    fn push(&mut self, kind: K, (start, end): (usize, usize), slots: Vec<Slot>) -> Slot {
        Slot::N(self.add(kind, start, end, slots))
    }

    fn slot_end(&self, s: Slot) -> Option<usize> {
        match s {
            Slot::N(i) => Some(self.nodes[i].end),
            _ => None,
        }
    }

    fn slot_start(&self, s: Slot) -> Option<usize> {
        match s {
            Slot::N(i) => Some(self.nodes[i].start),
            _ => None,
        }
    }

    fn opt(&mut self, n: Option<Node<'pr>>) -> Slot {
        n.map_or(Slot::Nil, |n| self.conv(&n))
    }

    /// A compound statement: nothing, the one statement, or a `begin`.
    fn compound(&mut self, stmts: Option<ruby_prism::StatementsNode<'pr>>) -> Slot {
        let Some(stmts) = stmts else {
            return Slot::Nil;
        };
        let body = stmts.body();
        match body.iter().count() {
            0 => Slot::Nil,
            1 => self.conv(&body.iter().next().unwrap()),
            _ => {
                let slots = body.iter().map(|n| self.conv(&n)).collect();
                self.push(K::Begin, range(&stmts.location()), slots)
            }
        }
    }

    /// A class, module, def or block body (statements or an implicit
    /// `begin` with `rescue`/`ensure`).
    fn body(&mut self, body: Option<Node<'pr>>) -> Slot {
        match body {
            None => Slot::Nil,
            Some(b) => match b.as_statements_node() {
                Some(s) => self.compound(Some(s)),
                None => self.conv(&b),
            },
        }
    }

    fn args(&mut self, args: Option<ruby_prism::ArgumentsNode<'pr>>, slots: &mut Vec<Slot>) {
        if let Some(a) = args {
            for x in a.arguments().iter() {
                let s = self.conv(&x);
                slots.push(s);
            }
        }
    }

    /// Any node through the walker: a leading atom, then its children.
    fn generic(&mut self, node: &Node<'pr>) -> Slot {
        let saved = std::mem::take(&mut self.pending);
        self.walk(node);
        let kids = std::mem::replace(&mut self.pending, saved);
        let mut slots = vec![Slot::Atom];
        slots.extend(kids);
        self.push(K::Other, range(&node.location()), slots)
    }

    /// A node of children only.
    fn kids(&mut self, node: &Node<'pr>) -> Slot {
        let saved = std::mem::take(&mut self.pending);
        self.walk(node);
        let kids = std::mem::replace(&mut self.pending, saved);
        self.push(K::Other, range(&node.location()), kids)
    }

    fn leaf(&mut self, node: &Node<'pr>, slots: Vec<Slot>) -> Slot {
        self.push(K::Other, range(&node.location()), slots)
    }

    /// `(cbase)` or the scope of a constant path.
    fn scope(&mut self, path: &ruby_prism::ConstantPathNode<'pr>) -> Slot {
        match path.parent() {
            Some(p) => self.conv(&p),
            None => self.push(K::Other, range(&path.delimiter_loc()), vec![]),
        }
    }

    fn block_params(&mut self, params: Option<Node<'pr>>, at: usize) -> Slot {
        match params {
            None => {
                let i = self.add(K::Other, at, at, vec![]);
                self.nodes[i].expr = false;
                Slot::N(i)
            }
            Some(p) if p.as_numbered_parameters_node().is_some() => Slot::Atom,
            Some(p) if p.as_it_parameters_node().is_some() => Slot::Atom,
            Some(p) => match p.as_block_parameters_node() {
                Some(bp) if bp.parameters().is_none() && bp.locals().iter().next().is_none() => {
                    self.leaf(&p, vec![])
                }
                _ => self.generic(&p),
            },
        }
    }

    /// `(block call args body)` over the Prism node spanning all of it.
    fn block(
        &mut self,
        call: Slot,
        block: &ruby_prism::BlockNode<'pr>,
        whole: (usize, usize),
    ) -> Slot {
        let params = self.block_params(block.parameters(), block.location().start() as usize);
        let body = self.body(block.body());
        self.push(K::Other, whole, vec![call, params, body])
    }

    /// Parser's `str`/`dstr` for a Prism `StringNode`.
    fn string(&mut self, n: &ruby_prism::StringNode<'pr>) -> Slot {
        let kind = string_kind(n);
        match n.opening_loc() {
            Some(open) if open.as_slice().starts_with(b"<<") => {
                // An empty heredoc is a childless `dstr`.
                let slots = if n.content_loc().as_slice().contains(&b'\n') {
                    vec![Slot::Atom]
                } else {
                    vec![]
                };
                let i = self.add(kind, open.start() as usize, open.end() as usize, slots);
                self.nodes[i].heredoc = true;
                Slot::N(i)
            }
            _ => self.push(kind, range(&n.location()), vec![Slot::Atom]),
        }
    }

    /// A heredoc-aware range for `dstr`/`xstr` nodes with an opening.
    fn heredoc_node(
        &mut self,
        open: Option<ruby_prism::Location<'pr>>,
        node: &Node<'pr>,
        kind: K,
        slots: Vec<Slot>,
    ) -> Slot {
        match open {
            Some(o) if o.as_slice().starts_with(b"<<") => {
                let i = self.add(kind, o.start() as usize, o.end() as usize, slots);
                self.nodes[i].heredoc = true;
                Slot::N(i)
            }
            _ => self.push(kind, range(&node.location()), slots),
        }
    }

    fn parts(&mut self, parts: ruby_prism::NodeList<'pr>) -> Vec<Slot> {
        parts.iter().map(|p| self.conv(&p)).collect()
    }

    /// `(regopt ...)` after a regexp's closing delimiter.
    fn regopt(&mut self, closing: &ruby_prism::Location<'pr>) -> Slot {
        let (s, e) = range(closing);
        let start = (s + 1).min(e);
        let slots = if e > start { vec![Slot::Atom] } else { vec![] };
        self.push(K::Other, (start, e), slots)
    }

    /// The `rescue`/`ensure` structure of a `BeginNode`.
    fn exception_handling(&mut self, n: &ruby_prism::BeginNode<'pr>) -> Slot {
        let mut current = self.compound(n.statements());
        if let Some(rescue) = n.rescue_clause() {
            let mut bodies = vec![];
            let mut r = Some(rescue);
            while let Some(clause) = r {
                bodies.push(self.resbody(&clause));
                r = clause.subsequent();
            }
            let else_clause = n.else_clause();
            let else_slot = match &else_clause {
                Some(e) => self.compound(e.statements()),
                None => Slot::Nil,
            };
            let start = self
                .slot_start(current)
                .or_else(|| self.slot_start(bodies[0]))
                .unwrap_or_default();
            let end = match &else_clause {
                Some(e) => self
                    .slot_end(else_slot)
                    .unwrap_or(e.else_keyword_loc().end() as usize),
                None => self.slot_end(*bodies.last().unwrap()).unwrap_or_default(),
            };
            let mut slots = vec![current];
            slots.extend(bodies);
            slots.push(else_slot);
            current = self.push(K::Other, (start, end), slots);
        }
        if let Some(ensure) = n.ensure_clause() {
            let body = self.compound(ensure.statements());
            let kw = range(&ensure.ensure_keyword_loc());
            let start = self.slot_start(current).unwrap_or(kw.0);
            let end = self.slot_end(body).unwrap_or(kw.1);
            current = self.push(K::Other, (start, end), vec![current, body]);
        }
        current
    }

    /// `(resbody exceptions var body)` with `rescue_body_map`'s range.
    fn resbody(&mut self, r: &ruby_prism::RescueNode<'pr>) -> Slot {
        let excs: Vec<Node<'pr>> = r.exceptions().iter().collect();
        let exc = if excs.is_empty() {
            Slot::Nil
        } else {
            let slots: Vec<Slot> = excs.iter().map(|e| self.conv(e)).collect();
            let s = excs[0].location().start() as usize;
            let e = excs.last().unwrap().location().end() as usize;
            self.push(K::Other, (s, e), slots)
        };
        let var = self.opt(r.reference());
        let body = self.compound(r.statements());
        let kw = range(&r.keyword_loc());
        let end = self
            .slot_end(body)
            .or_else(|| r.then_keyword_loc().map(|t| t.end() as usize))
            .or_else(|| self.slot_end(var))
            .or_else(|| self.slot_end(exc))
            .unwrap_or(kw.1);
        self.push(K::Other, (kw.0, end), vec![exc, var, body])
    }

    /// An `if`/`elsif` (elsif ranges follow `condition_map` without `end`).
    fn if_node(&mut self, n: &ruby_prism::IfNode<'pr>) -> Slot {
        let cond = self.conv(&n.predicate());
        let then = self.compound(n.statements());
        let mut else_kw_end = None;
        let els = match n.subsequent() {
            None => Slot::Nil,
            Some(s) => match s.as_else_node() {
                Some(e) => {
                    else_kw_end = Some(e.else_keyword_loc().end() as usize);
                    self.compound(e.statements())
                }
                None => {
                    let s2 = self.conv(&s);
                    else_kw_end = self.slot_end(s2);
                    s2
                }
            },
        };
        let mut r = range(&n.location());
        if let Some(kw) = n.if_keyword_loc()
            && kw.as_slice() == b"elsif"
        {
            r.1 = self
                .slot_end(els)
                .or(else_kw_end)
                .or_else(|| self.slot_end(then))
                .or_else(|| n.then_keyword_loc().map(|t| t.end() as usize))
                .or_else(|| self.slot_end(cond))
                .unwrap_or(r.1);
        }
        self.push(K::Other, r, vec![cond, then, els])
    }

    fn conv(&mut self, node: &Node<'pr>) -> Slot {
        let r = range(&node.location());
        match node {
            Node::ProgramNode { .. } => {
                let n = node.as_program_node().unwrap();
                self.compound(Some(n.statements()))
            }
            Node::StatementsNode { .. } => self.compound(node.as_statements_node()),
            Node::ElseNode { .. } => self.compound(node.as_else_node().unwrap().statements()),
            Node::EnsureNode { .. } => self.compound(node.as_ensure_node().unwrap().statements()),
            Node::ClassNode { .. } => {
                let n = node.as_class_node().unwrap();
                let id = self.conv(&n.constant_path());
                let sup = self.opt(n.superclass());
                let body = self.body(n.body());
                let i = self.add(K::Class, r.0, r.1, vec![id, sup, body]);
                self.nodes[i].ident = Some(n.constant_path());
                Slot::N(i)
            }
            Node::ModuleNode { .. } => {
                let n = node.as_module_node().unwrap();
                let id = self.conv(&n.constant_path());
                let body = self.body(n.body());
                let i = self.add(K::Module, r.0, r.1, vec![id, body]);
                self.nodes[i].ident = Some(n.constant_path());
                Slot::N(i)
            }
            Node::SingletonClassNode { .. } => {
                let n = node.as_singleton_class_node().unwrap();
                let e = self.conv(&n.expression());
                let body = self.body(n.body());
                self.push(K::Other, r, vec![e, body])
            }
            // Under the Parser gem a non-ASCII name is a method call or a
            // local variable: `(send nil :Ü)`, `(send X :Ü)`, `(lvasgn :Ü v)`,
            // `(send X :Ü= v)`.
            Node::ConstantReadNode { .. } => {
                let n = node.as_constant_read_node().unwrap();
                if self.not_const(n.name().as_slice()) {
                    let i = self.add(K::Send, r.0, r.1, vec![Slot::Nil, Slot::Atom]);
                    self.nodes[i].name = n.name().as_slice();
                    return Slot::N(i);
                }
                self.push(K::Const, r, vec![Slot::Nil, Slot::Atom])
            }
            Node::ConstantPathNode { .. } => {
                let n = node.as_constant_path_node().unwrap();
                let scope = self.scope(&n);
                if let Some(m) = n.name()
                    && self.not_const(m.as_slice())
                {
                    let i = self.add(K::Send, r.0, r.1, vec![scope, Slot::Atom]);
                    self.nodes[i].name = m.as_slice();
                    return Slot::N(i);
                }
                self.push(K::Const, r, vec![scope, Slot::Atom])
            }
            Node::ConstantWriteNode { .. } => {
                let n = node.as_constant_write_node().unwrap();
                let v = self.conv(&n.value());
                if self.not_const(n.name().as_slice()) {
                    return self.push(K::Other, r, vec![Slot::Atom, v]);
                }
                self.push(K::Casgn, r, vec![Slot::Nil, Slot::Atom, v])
            }
            Node::ConstantPathWriteNode { .. } => {
                let n = node.as_constant_path_write_node().unwrap();
                let scope = self.scope(&n.target());
                let v = self.conv(&n.value());
                if n.target()
                    .name()
                    .is_some_and(|m| self.not_const(m.as_slice()))
                {
                    return self.push(K::Send, r, vec![scope, Slot::Atom, v]);
                }
                self.push(K::Casgn, r, vec![scope, Slot::Atom, v])
            }
            Node::ConstantTargetNode { .. } => {
                let n = node.as_constant_target_node().unwrap();
                if self.not_const(n.name().as_slice()) {
                    return self.push(K::Other, r, vec![Slot::Atom]);
                }
                self.push(K::Casgn, r, vec![Slot::Nil, Slot::Atom])
            }
            Node::ConstantPathTargetNode { .. } => {
                let n = node.as_constant_path_target_node().unwrap();
                let scope = match n.parent() {
                    Some(p) => self.conv(&p),
                    None => self.push(K::Other, range(&n.delimiter_loc()), vec![]),
                };
                let kind = if n.name().is_some_and(|m| self.not_const(m.as_slice())) {
                    K::Send
                } else {
                    K::Casgn
                };
                self.push(kind, r, vec![scope, Slot::Atom])
            }
            Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. } => {
                let (name, value, op) = if let Some(n) = node.as_constant_or_write_node() {
                    (n.name_loc(), n.value(), false)
                } else if let Some(n) = node.as_constant_and_write_node() {
                    (n.name_loc(), n.value(), false)
                } else {
                    let n = node.as_constant_operator_write_node().unwrap();
                    (n.name_loc(), n.value(), true)
                };
                let lhs = self.push(K::Casgn, range(&name), vec![Slot::Nil, Slot::Atom]);
                let v = self.conv(&value);
                let slots = if op {
                    vec![lhs, Slot::Atom, v]
                } else {
                    vec![lhs, v]
                };
                self.push(K::Other, r, slots)
            }
            Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. } => {
                let (target, value, op) = if let Some(n) = node.as_constant_path_or_write_node() {
                    (n.target(), n.value(), false)
                } else if let Some(n) = node.as_constant_path_and_write_node() {
                    (n.target(), n.value(), false)
                } else {
                    let n = node.as_constant_path_operator_write_node().unwrap();
                    (n.target(), n.value(), true)
                };
                let scope = self.scope(&target);
                let lhs = self.push(K::Casgn, range(&target.location()), vec![scope, Slot::Atom]);
                let v = self.conv(&value);
                let slots = if op {
                    vec![lhs, Slot::Atom, v]
                } else {
                    vec![lhs, v]
                };
                self.push(K::Other, r, slots)
            }
            Node::SourceEncodingNode { .. } => {
                // `(const (const nil :Encoding) :UTF_8)`, the inner one
                // without a location.
                let inner = self.add(K::Const, r.0, r.1, vec![Slot::Nil, Slot::Atom]);
                self.nodes[inner].expr = false;
                self.push(K::Const, r, vec![Slot::N(inner), Slot::Atom])
            }
            Node::CallNode { .. } => {
                let c = node.as_call_node().unwrap();
                let recv = self.opt(c.receiver());
                let mut slots = vec![recv, Slot::Atom];
                self.args(c.arguments(), &mut slots);
                let mut literal = None;
                if let Some(b) = c.block() {
                    match b.as_block_node() {
                        Some(bn) => literal = Some(bn),
                        None => {
                            let s = self.conv(&b);
                            slots.push(s);
                        }
                    }
                }
                let kind = if c.is_safe_navigation() {
                    K::Csend
                } else {
                    K::Send
                };
                let send = self.add(kind, 0, 0, slots);
                let (ss, se) = super::util::send_range(&c);
                self.nodes[send].start = ss;
                self.nodes[send].end = se;
                self.nodes[send].name = c.name().as_slice();
                match literal {
                    None => Slot::N(send),
                    Some(bn) => self.block(Slot::N(send), &bn, r),
                }
            }
            Node::BlockArgumentNode { .. } => {
                let n = node.as_block_argument_node().unwrap();
                let e = self.opt(n.expression());
                self.push(K::Other, r, vec![e])
            }
            Node::LambdaNode { .. } => {
                let n = node.as_lambda_node().unwrap();
                let lambda = self.push(
                    K::Send,
                    range(&n.operator_loc()),
                    vec![Slot::Nil, Slot::Atom],
                );
                let params = self.block_params(n.parameters(), n.operator_loc().end() as usize);
                let body = self.body(n.body());
                self.push(K::Other, r, vec![lambda, params, body])
            }
            Node::SuperNode { .. } => {
                let n = node.as_super_node().unwrap();
                let mut slots = vec![];
                self.args(n.arguments(), &mut slots);
                let mut literal = None;
                if let Some(b) = n.block() {
                    match b.as_block_node() {
                        Some(bn) => literal = Some(bn),
                        None => {
                            let s = self.conv(&b);
                            slots.push(s);
                        }
                    }
                }
                let kw = range(&n.keyword_loc());
                let end = n
                    .rparen_loc()
                    .map(|p| p.end() as usize)
                    .or_else(|| slots.last().and_then(|&s| self.slot_end(s)))
                    .unwrap_or(kw.1);
                let sup = self.push(K::Other, (kw.0, end), slots);
                match literal {
                    None => sup,
                    Some(bn) => self.block(sup, &bn, r),
                }
            }
            Node::ForwardingSuperNode { .. } => {
                let n = node.as_forwarding_super_node().unwrap();
                let zsuper = self.push(K::Other, range(&n.keyword_loc()), vec![]);
                match n.block() {
                    None => zsuper,
                    Some(bn) => self.block(zsuper, &bn, r),
                }
            }
            Node::YieldNode { .. } => {
                let n = node.as_yield_node().unwrap();
                let mut slots = vec![];
                self.args(n.arguments(), &mut slots);
                self.push(K::Other, r, slots)
            }
            Node::ReturnNode { .. } => {
                let n = node.as_return_node().unwrap();
                let mut slots = vec![];
                self.args(n.arguments(), &mut slots);
                self.push(K::Other, r, slots)
            }
            Node::BreakNode { .. } => {
                let n = node.as_break_node().unwrap();
                let mut slots = vec![];
                self.args(n.arguments(), &mut slots);
                self.push(K::Other, r, slots)
            }
            Node::NextNode { .. } => {
                let n = node.as_next_node().unwrap();
                let mut slots = vec![];
                self.args(n.arguments(), &mut slots);
                self.push(K::Other, r, slots)
            }
            Node::ParenthesesNode { .. } => {
                let n = node.as_parentheses_node().unwrap();
                let slots = match n.body() {
                    None => vec![],
                    Some(b) => match b.as_statements_node() {
                        Some(s) => s.body().iter().map(|x| self.conv(&x)).collect(),
                        None => vec![self.conv(&b)],
                    },
                };
                self.push(K::Begin, r, slots)
            }
            Node::EmbeddedStatementsNode { .. } => {
                let n = node.as_embedded_statements_node().unwrap();
                let slots = match n.statements() {
                    None => vec![],
                    Some(s) => s.body().iter().map(|x| self.conv(&x)).collect(),
                };
                self.push(K::Begin, r, slots)
            }
            Node::BeginNode { .. } => {
                let n = node.as_begin_node().unwrap();
                let handled = n.rescue_clause().is_some() || n.ensure_clause().is_some();
                if n.begin_keyword_loc().is_none() {
                    return self.exception_handling(&n);
                }
                let slots = if handled {
                    vec![self.exception_handling(&n)]
                } else {
                    match n.statements() {
                        None => vec![],
                        Some(s) => s.body().iter().map(|x| self.conv(&x)).collect(),
                    }
                };
                self.push(K::Other, r, slots)
            }
            Node::RescueModifierNode { .. } => {
                let n = node.as_rescue_modifier_node().unwrap();
                let e = self.conv(&n.expression());
                let re = self.conv(&n.rescue_expression());
                let kw = n.keyword_loc().start() as usize;
                let end = self.slot_end(re).unwrap_or(r.1);
                let resbody = self.push(K::Other, (kw, end), vec![Slot::Nil, Slot::Nil, re]);
                self.push(K::Other, r, vec![e, resbody, Slot::Nil])
            }
            Node::IfNode { .. } => self.if_node(&node.as_if_node().unwrap()),
            Node::UnlessNode { .. } => {
                let n = node.as_unless_node().unwrap();
                let cond = self.conv(&n.predicate());
                let els = match n.else_clause() {
                    Some(e) => self.compound(e.statements()),
                    None => Slot::Nil,
                };
                let then = self.compound(n.statements());
                self.push(K::Other, r, vec![cond, els, then])
            }
            Node::WhileNode { .. } => {
                let n = node.as_while_node().unwrap();
                let cond = self.conv(&n.predicate());
                let body = self.compound(n.statements());
                self.push(K::Other, r, vec![cond, body])
            }
            Node::UntilNode { .. } => {
                let n = node.as_until_node().unwrap();
                let cond = self.conv(&n.predicate());
                let body = self.compound(n.statements());
                self.push(K::Other, r, vec![cond, body])
            }
            Node::CaseNode { .. } => {
                let n = node.as_case_node().unwrap();
                let mut slots = vec![self.opt(n.predicate())];
                for w in n.conditions().iter() {
                    let s = self.conv(&w);
                    slots.push(s);
                }
                let els = match n.else_clause() {
                    Some(e) => self.compound(e.statements()),
                    None => Slot::Nil,
                };
                slots.push(els);
                self.push(K::Other, r, slots)
            }
            Node::WhenNode { .. } => {
                let n = node.as_when_node().unwrap();
                let mut slots: Vec<Slot> = n.conditions().iter().map(|c| self.conv(&c)).collect();
                let body = self.compound(n.statements());
                let kw = n.when_keyword_loc().start() as usize;
                let end = self
                    .slot_end(body)
                    .or_else(|| slots.last().and_then(|&s| self.slot_end(s)))
                    .unwrap_or(r.1);
                slots.push(body);
                self.push(K::Other, (kw, end), slots)
            }
            Node::CaseMatchNode { .. } => {
                let n = node.as_case_match_node().unwrap();
                let mut slots = vec![self.opt(n.predicate())];
                for w in n.conditions().iter() {
                    let s = self.conv(&w);
                    slots.push(s);
                }
                let els = match n.else_clause() {
                    Some(e) => self.compound(e.statements()),
                    None => Slot::Nil,
                };
                slots.push(els);
                self.push(K::Other, r, slots)
            }
            Node::AndNode { .. } | Node::OrNode { .. } => self.kids(node),
            Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::KeywordHashNode { .. }
            | Node::AssocNode { .. }
            | Node::DefinedNode { .. }
            | Node::PostExecutionNode { .. }
            | Node::PreExecutionNode { .. }
            | Node::ForNode { .. } => self.kids(node),
            Node::AssocSplatNode { .. } => {
                let n = node.as_assoc_splat_node().unwrap();
                let v = n.value().map(|v| self.conv(&v));
                self.leaf(node, v.into_iter().collect())
            }
            Node::SplatNode { .. } => {
                let n = node.as_splat_node().unwrap();
                let v = n.expression().map(|v| self.conv(&v));
                self.leaf(node, v.into_iter().collect())
            }
            Node::RangeNode { .. } => {
                let n = node.as_range_node().unwrap();
                let l = self.opt(n.left());
                let rt = self.opt(n.right());
                self.leaf(node, vec![l, rt])
            }
            Node::FlipFlopNode { .. } => {
                let n = node.as_flip_flop_node().unwrap();
                let l = self.opt(n.left());
                let rt = self.opt(n.right());
                self.leaf(node, vec![l, rt])
            }
            Node::ImplicitNode { .. } => self.conv(&node.as_implicit_node().unwrap().value()),
            Node::StringNode { .. } => self.string(&node.as_string_node().unwrap()),
            Node::SourceFileNode { .. } => self.push(K::Str, r, vec![Slot::Atom]),
            Node::InterpolatedStringNode { .. } => {
                let n = node.as_interpolated_string_node().unwrap();
                let slots = self.parts(n.parts());
                self.heredoc_node(n.opening_loc(), node, K::Dstr, slots)
            }
            Node::XStringNode { .. } => {
                let n = node.as_x_string_node().unwrap();
                let slots = if n.content_loc().as_slice().is_empty() {
                    vec![]
                } else {
                    let c = self.push(K::Str, range(&n.content_loc()), vec![Slot::Atom]);
                    vec![c]
                };
                self.heredoc_node(Some(n.opening_loc()), node, K::Other, slots)
            }
            Node::InterpolatedXStringNode { .. } => {
                let n = node.as_interpolated_x_string_node().unwrap();
                let slots = self.parts(n.parts());
                self.heredoc_node(Some(n.opening_loc()), node, K::Other, slots)
            }
            Node::SymbolNode { .. } => {
                let multiline = node.location().as_slice().contains(&b'\n');
                let kind = if multiline { K::Other } else { K::Sym };
                self.push(kind, r, vec![Slot::Atom])
            }
            Node::InterpolatedSymbolNode { .. } => {
                let n = node.as_interpolated_symbol_node().unwrap();
                let slots = self.parts(n.parts());
                self.push(K::Other, r, slots)
            }
            Node::RegularExpressionNode { .. } => {
                let n = node.as_regular_expression_node().unwrap();
                self.regexp(r, &n.content_loc(), &n.closing_loc())
            }
            Node::MatchLastLineNode { .. } => {
                let n = node.as_match_last_line_node().unwrap();
                let re = self.regexp(r, &n.content_loc(), &n.closing_loc());
                self.push(K::Other, r, vec![re])
            }
            Node::InterpolatedRegularExpressionNode { .. } => {
                let n = node.as_interpolated_regular_expression_node().unwrap();
                let mut slots = self.parts(n.parts());
                slots.push(self.regopt(&n.closing_loc()));
                self.push(K::Other, r, slots)
            }
            Node::InterpolatedMatchLastLineNode { .. } => {
                let n = node.as_interpolated_match_last_line_node().unwrap();
                let mut slots = self.parts(n.parts());
                slots.push(self.regopt(&n.closing_loc()));
                let re = self.push(K::Other, r, slots);
                self.push(K::Other, r, vec![re])
            }
            Node::DefNode { .. } => {
                let n = node.as_def_node().unwrap();
                let mut slots = vec![];
                if let Some(recv) = n.receiver() {
                    let s = self.conv(&recv);
                    slots.push(s);
                }
                slots.push(Slot::Atom);
                let params = match (n.parameters(), n.lparen_loc(), n.rparen_loc()) {
                    (p, Some(l), Some(rp)) => {
                        let kids = match p {
                            Some(p) => match self.generic(&p.as_node()) {
                                Slot::N(i) => std::mem::take(&mut self.nodes[i].slots),
                                _ => vec![],
                            },
                            None => vec![],
                        };
                        self.push(K::Other, (l.start() as usize, rp.end() as usize), kids)
                    }
                    (Some(p), _, _) => self.generic(&p.as_node()),
                    (None, _, _) => {
                        let i = self.add(K::Other, r.0, r.0, vec![]);
                        self.nodes[i].expr = false;
                        Slot::N(i)
                    }
                };
                slots.push(params);
                let body = self.body(n.body());
                slots.push(body);
                self.push(K::Other, r, slots)
            }
            Node::NilNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::SelfNode { .. }
            | Node::RedoNode { .. }
            | Node::RetryNode { .. }
            | Node::ForwardingArgumentsNode { .. } => self.leaf(node, vec![]),
            _ => self.generic(node),
        }
    }

    fn regexp(
        &mut self,
        r: (usize, usize),
        content: &ruby_prism::Location<'pr>,
        closing: &ruby_prism::Location<'pr>,
    ) -> Slot {
        let mut slots = vec![];
        if !content.as_slice().is_empty() {
            let s = self.push(K::Str, range(content), vec![Slot::Atom]);
            slots.push(s);
        }
        slots.push(self.regopt(closing));
        self.push(K::Other, r, slots)
    }

    /// Runs the default walker of `node`'s type, collecting its children in
    /// `pending` (through the `Visit` impl below).
    fn walk(&mut self, node: &Node<'pr>) {
        use ruby_prism::*;
        match node {
            Node::AliasGlobalVariableNode { .. } => visit_alias_global_variable_node(
                self,
                &node.as_alias_global_variable_node().unwrap(),
            ),
            Node::AliasMethodNode { .. } => {
                visit_alias_method_node(self, &node.as_alias_method_node().unwrap())
            }
            Node::AlternationPatternNode { .. } => {
                visit_alternation_pattern_node(self, &node.as_alternation_pattern_node().unwrap())
            }
            Node::AndNode { .. } => visit_and_node(self, &node.as_and_node().unwrap()),
            Node::ArgumentsNode { .. } => {
                visit_arguments_node(self, &node.as_arguments_node().unwrap())
            }
            Node::ArrayNode { .. } => visit_array_node(self, &node.as_array_node().unwrap()),
            Node::ArrayPatternNode { .. } => {
                visit_array_pattern_node(self, &node.as_array_pattern_node().unwrap())
            }
            Node::AssocNode { .. } => visit_assoc_node(self, &node.as_assoc_node().unwrap()),
            Node::AssocSplatNode { .. } => {
                visit_assoc_splat_node(self, &node.as_assoc_splat_node().unwrap())
            }
            Node::BeginNode { .. } => visit_begin_node(self, &node.as_begin_node().unwrap()),
            Node::BlockArgumentNode { .. } => {
                visit_block_argument_node(self, &node.as_block_argument_node().unwrap())
            }
            Node::BlockNode { .. } => visit_block_node(self, &node.as_block_node().unwrap()),
            Node::BlockParametersNode { .. } => {
                visit_block_parameters_node(self, &node.as_block_parameters_node().unwrap())
            }
            Node::BreakNode { .. } => visit_break_node(self, &node.as_break_node().unwrap()),
            Node::CallAndWriteNode { .. } => {
                visit_call_and_write_node(self, &node.as_call_and_write_node().unwrap())
            }
            Node::CallNode { .. } => visit_call_node(self, &node.as_call_node().unwrap()),
            Node::CallOperatorWriteNode { .. } => {
                visit_call_operator_write_node(self, &node.as_call_operator_write_node().unwrap())
            }
            Node::CallOrWriteNode { .. } => {
                visit_call_or_write_node(self, &node.as_call_or_write_node().unwrap())
            }
            Node::CallTargetNode { .. } => {
                visit_call_target_node(self, &node.as_call_target_node().unwrap())
            }
            Node::CapturePatternNode { .. } => {
                visit_capture_pattern_node(self, &node.as_capture_pattern_node().unwrap())
            }
            Node::CaseMatchNode { .. } => {
                visit_case_match_node(self, &node.as_case_match_node().unwrap())
            }
            Node::CaseNode { .. } => visit_case_node(self, &node.as_case_node().unwrap()),
            Node::ClassNode { .. } => visit_class_node(self, &node.as_class_node().unwrap()),
            Node::ClassVariableAndWriteNode { .. } => visit_class_variable_and_write_node(
                self,
                &node.as_class_variable_and_write_node().unwrap(),
            ),
            Node::ClassVariableOperatorWriteNode { .. } => {
                visit_class_variable_operator_write_node(
                    self,
                    &node.as_class_variable_operator_write_node().unwrap(),
                )
            }
            Node::ClassVariableOrWriteNode { .. } => visit_class_variable_or_write_node(
                self,
                &node.as_class_variable_or_write_node().unwrap(),
            ),
            Node::ClassVariableWriteNode { .. } => {
                visit_class_variable_write_node(self, &node.as_class_variable_write_node().unwrap())
            }
            Node::ConstantAndWriteNode { .. } => {
                visit_constant_and_write_node(self, &node.as_constant_and_write_node().unwrap())
            }
            Node::ConstantOperatorWriteNode { .. } => visit_constant_operator_write_node(
                self,
                &node.as_constant_operator_write_node().unwrap(),
            ),
            Node::ConstantOrWriteNode { .. } => {
                visit_constant_or_write_node(self, &node.as_constant_or_write_node().unwrap())
            }
            Node::ConstantPathAndWriteNode { .. } => visit_constant_path_and_write_node(
                self,
                &node.as_constant_path_and_write_node().unwrap(),
            ),
            Node::ConstantPathNode { .. } => {
                visit_constant_path_node(self, &node.as_constant_path_node().unwrap())
            }
            Node::ConstantPathOperatorWriteNode { .. } => visit_constant_path_operator_write_node(
                self,
                &node.as_constant_path_operator_write_node().unwrap(),
            ),
            Node::ConstantPathOrWriteNode { .. } => visit_constant_path_or_write_node(
                self,
                &node.as_constant_path_or_write_node().unwrap(),
            ),
            Node::ConstantPathTargetNode { .. } => {
                visit_constant_path_target_node(self, &node.as_constant_path_target_node().unwrap())
            }
            Node::ConstantPathWriteNode { .. } => {
                visit_constant_path_write_node(self, &node.as_constant_path_write_node().unwrap())
            }
            Node::ConstantWriteNode { .. } => {
                visit_constant_write_node(self, &node.as_constant_write_node().unwrap())
            }
            Node::DefNode { .. } => visit_def_node(self, &node.as_def_node().unwrap()),
            Node::DefinedNode { .. } => visit_defined_node(self, &node.as_defined_node().unwrap()),
            Node::ElseNode { .. } => visit_else_node(self, &node.as_else_node().unwrap()),
            Node::EmbeddedStatementsNode { .. } => {
                visit_embedded_statements_node(self, &node.as_embedded_statements_node().unwrap())
            }
            Node::EmbeddedVariableNode { .. } => {
                visit_embedded_variable_node(self, &node.as_embedded_variable_node().unwrap())
            }
            Node::EnsureNode { .. } => visit_ensure_node(self, &node.as_ensure_node().unwrap()),
            Node::ErrorRecoveryNode { .. } => {
                visit_error_recovery_node(self, &node.as_error_recovery_node().unwrap())
            }
            Node::FindPatternNode { .. } => {
                visit_find_pattern_node(self, &node.as_find_pattern_node().unwrap())
            }
            Node::FlipFlopNode { .. } => {
                visit_flip_flop_node(self, &node.as_flip_flop_node().unwrap())
            }
            Node::ForNode { .. } => visit_for_node(self, &node.as_for_node().unwrap()),
            Node::ForwardingSuperNode { .. } => {
                visit_forwarding_super_node(self, &node.as_forwarding_super_node().unwrap())
            }
            Node::GlobalVariableAndWriteNode { .. } => visit_global_variable_and_write_node(
                self,
                &node.as_global_variable_and_write_node().unwrap(),
            ),
            Node::GlobalVariableOperatorWriteNode { .. } => {
                visit_global_variable_operator_write_node(
                    self,
                    &node.as_global_variable_operator_write_node().unwrap(),
                )
            }
            Node::GlobalVariableOrWriteNode { .. } => visit_global_variable_or_write_node(
                self,
                &node.as_global_variable_or_write_node().unwrap(),
            ),
            Node::GlobalVariableWriteNode { .. } => visit_global_variable_write_node(
                self,
                &node.as_global_variable_write_node().unwrap(),
            ),
            Node::HashNode { .. } => visit_hash_node(self, &node.as_hash_node().unwrap()),
            Node::HashPatternNode { .. } => {
                visit_hash_pattern_node(self, &node.as_hash_pattern_node().unwrap())
            }
            Node::IfNode { .. } => visit_if_node(self, &node.as_if_node().unwrap()),
            Node::ImaginaryNode { .. } => {
                visit_imaginary_node(self, &node.as_imaginary_node().unwrap())
            }
            Node::ImplicitNode { .. } => {
                visit_implicit_node(self, &node.as_implicit_node().unwrap())
            }
            Node::InNode { .. } => visit_in_node(self, &node.as_in_node().unwrap()),
            Node::IndexAndWriteNode { .. } => {
                visit_index_and_write_node(self, &node.as_index_and_write_node().unwrap())
            }
            Node::IndexOperatorWriteNode { .. } => {
                visit_index_operator_write_node(self, &node.as_index_operator_write_node().unwrap())
            }
            Node::IndexOrWriteNode { .. } => {
                visit_index_or_write_node(self, &node.as_index_or_write_node().unwrap())
            }
            Node::IndexTargetNode { .. } => {
                visit_index_target_node(self, &node.as_index_target_node().unwrap())
            }
            Node::InstanceVariableAndWriteNode { .. } => visit_instance_variable_and_write_node(
                self,
                &node.as_instance_variable_and_write_node().unwrap(),
            ),
            Node::InstanceVariableOperatorWriteNode { .. } => {
                visit_instance_variable_operator_write_node(
                    self,
                    &node.as_instance_variable_operator_write_node().unwrap(),
                )
            }
            Node::InstanceVariableOrWriteNode { .. } => visit_instance_variable_or_write_node(
                self,
                &node.as_instance_variable_or_write_node().unwrap(),
            ),
            Node::InstanceVariableWriteNode { .. } => visit_instance_variable_write_node(
                self,
                &node.as_instance_variable_write_node().unwrap(),
            ),
            Node::InterpolatedMatchLastLineNode { .. } => visit_interpolated_match_last_line_node(
                self,
                &node.as_interpolated_match_last_line_node().unwrap(),
            ),
            Node::InterpolatedRegularExpressionNode { .. } => {
                visit_interpolated_regular_expression_node(
                    self,
                    &node.as_interpolated_regular_expression_node().unwrap(),
                )
            }
            Node::InterpolatedStringNode { .. } => {
                visit_interpolated_string_node(self, &node.as_interpolated_string_node().unwrap())
            }
            Node::InterpolatedSymbolNode { .. } => {
                visit_interpolated_symbol_node(self, &node.as_interpolated_symbol_node().unwrap())
            }
            Node::InterpolatedXStringNode { .. } => visit_interpolated_x_string_node(
                self,
                &node.as_interpolated_x_string_node().unwrap(),
            ),
            Node::KeywordHashNode { .. } => {
                visit_keyword_hash_node(self, &node.as_keyword_hash_node().unwrap())
            }
            Node::LambdaNode { .. } => visit_lambda_node(self, &node.as_lambda_node().unwrap()),
            Node::LocalVariableAndWriteNode { .. } => visit_local_variable_and_write_node(
                self,
                &node.as_local_variable_and_write_node().unwrap(),
            ),
            Node::LocalVariableOperatorWriteNode { .. } => {
                visit_local_variable_operator_write_node(
                    self,
                    &node.as_local_variable_operator_write_node().unwrap(),
                )
            }
            Node::LocalVariableOrWriteNode { .. } => visit_local_variable_or_write_node(
                self,
                &node.as_local_variable_or_write_node().unwrap(),
            ),
            Node::LocalVariableWriteNode { .. } => {
                visit_local_variable_write_node(self, &node.as_local_variable_write_node().unwrap())
            }
            Node::MatchPredicateNode { .. } => {
                visit_match_predicate_node(self, &node.as_match_predicate_node().unwrap())
            }
            Node::MatchRequiredNode { .. } => {
                visit_match_required_node(self, &node.as_match_required_node().unwrap())
            }
            Node::MatchWriteNode { .. } => {
                visit_match_write_node(self, &node.as_match_write_node().unwrap())
            }
            Node::ModuleNode { .. } => visit_module_node(self, &node.as_module_node().unwrap()),
            Node::MultiTargetNode { .. } => {
                visit_multi_target_node(self, &node.as_multi_target_node().unwrap())
            }
            Node::MultiWriteNode { .. } => {
                visit_multi_write_node(self, &node.as_multi_write_node().unwrap())
            }
            Node::NextNode { .. } => visit_next_node(self, &node.as_next_node().unwrap()),
            Node::OptionalKeywordParameterNode { .. } => visit_optional_keyword_parameter_node(
                self,
                &node.as_optional_keyword_parameter_node().unwrap(),
            ),
            Node::OptionalParameterNode { .. } => {
                visit_optional_parameter_node(self, &node.as_optional_parameter_node().unwrap())
            }
            Node::OrNode { .. } => visit_or_node(self, &node.as_or_node().unwrap()),
            Node::ParametersNode { .. } => {
                visit_parameters_node(self, &node.as_parameters_node().unwrap())
            }
            Node::ParenthesesNode { .. } => {
                visit_parentheses_node(self, &node.as_parentheses_node().unwrap())
            }
            Node::PinnedExpressionNode { .. } => {
                visit_pinned_expression_node(self, &node.as_pinned_expression_node().unwrap())
            }
            Node::PinnedVariableNode { .. } => {
                visit_pinned_variable_node(self, &node.as_pinned_variable_node().unwrap())
            }
            Node::PostExecutionNode { .. } => {
                visit_post_execution_node(self, &node.as_post_execution_node().unwrap())
            }
            Node::PreExecutionNode { .. } => {
                visit_pre_execution_node(self, &node.as_pre_execution_node().unwrap())
            }
            Node::ProgramNode { .. } => visit_program_node(self, &node.as_program_node().unwrap()),
            Node::RangeNode { .. } => visit_range_node(self, &node.as_range_node().unwrap()),
            Node::RescueModifierNode { .. } => {
                visit_rescue_modifier_node(self, &node.as_rescue_modifier_node().unwrap())
            }
            Node::RescueNode { .. } => visit_rescue_node(self, &node.as_rescue_node().unwrap()),
            Node::ReturnNode { .. } => visit_return_node(self, &node.as_return_node().unwrap()),
            Node::ShareableConstantNode { .. } => {
                visit_shareable_constant_node(self, &node.as_shareable_constant_node().unwrap())
            }
            Node::SingletonClassNode { .. } => {
                visit_singleton_class_node(self, &node.as_singleton_class_node().unwrap())
            }
            Node::SplatNode { .. } => visit_splat_node(self, &node.as_splat_node().unwrap()),
            Node::StatementsNode { .. } => {
                visit_statements_node(self, &node.as_statements_node().unwrap())
            }
            Node::SuperNode { .. } => visit_super_node(self, &node.as_super_node().unwrap()),
            Node::UndefNode { .. } => visit_undef_node(self, &node.as_undef_node().unwrap()),
            Node::UnlessNode { .. } => visit_unless_node(self, &node.as_unless_node().unwrap()),
            Node::UntilNode { .. } => visit_until_node(self, &node.as_until_node().unwrap()),
            Node::WhenNode { .. } => visit_when_node(self, &node.as_when_node().unwrap()),
            Node::WhileNode { .. } => visit_while_node(self, &node.as_while_node().unwrap()),
            Node::YieldNode { .. } => visit_yield_node(self, &node.as_yield_node().unwrap()),
            _ => {}
        }
    }
}

/// Children reached by a walker are converted, not descended into.
impl<'pr> Visit<'pr> for Builder<'pr> {
    fn visit(&mut self, node: &Node<'pr>) {
        let s = self.conv(node);
        self.pending.push(s);
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let s = self.conv(&node.as_node());
        self.pending.push(s);
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        for a in node.arguments().iter() {
            let s = self.conv(&a);
            self.pending.push(s);
        }
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        self.visit(&node.as_node());
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        self.visit(&node.as_node());
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let s = self.resbody(node);
        self.pending.push(s);
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        let s = self.generic(&node.as_node());
        self.pending.push(s);
    }

    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        self.visit(&node.as_node());
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        self.visit(&node.as_node());
    }

    fn visit_constant_path_node(&mut self, node: &ruby_prism::ConstantPathNode<'pr>) {
        self.visit(&node.as_node());
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        self.visit(&node.as_node());
    }

    fn visit_parameters_node(&mut self, node: &ruby_prism::ParametersNode<'pr>) {
        self.visit(&node.as_node());
    }

    fn visit_splat_node(&mut self, node: &ruby_prism::SplatNode<'pr>) {
        self.visit(&node.as_node());
    }
}

// ---------------------------------------------------------------------------
// `Parser::Source::Comment::Associator#associate_by_identity`.

struct CommentInfo<'s> {
    end: usize,
    /// 0-based line of its start (`loc.line`).
    line: usize,
    text: &'s [u8],
}

struct Associator<'t, 'pr, 's> {
    tree: &'t Tree<'pr>,
    comments: &'t [CommentInfo<'s>],
    lines: &'t crate::source::LineIndex,
    cur: usize,
    /// Comments (indices) associated with each node.
    map: Vec<Vec<usize>>,
}

impl Associator<'_, '_, '_> {
    fn current(&self) -> Option<&CommentInfo<'_>> {
        self.comments.get(self.cur)
    }

    fn last_line(&self, n: usize) -> usize {
        self.lines.line_of(self.tree.nodes[n].end)
    }

    fn take(&mut self, n: usize) {
        self.map[n].push(self.cur);
        self.cur += 1;
    }

    fn visit(&mut self, n: usize) {
        let node = &self.tree.nodes[n];
        if node.kind != K::Begin {
            while self.current().is_some_and(|c| c.end <= node.start) {
                self.take(n);
            }
        }
        let Some(c) = self.current() else {
            return;
        };
        if c.line <= self.last_line(n) || node.heredoc {
            let mut kids: Vec<usize> = node
                .slots
                .iter()
                .filter_map(|s| match *s {
                    Slot::N(i) if self.tree.nodes[i].expr => Some(i),
                    _ => None,
                })
                .collect();
            kids.sort_by_key(|&i| self.tree.nodes[i].start);
            for k in kids {
                self.visit(k);
            }
            let end = self.tree.nodes[n].end;
            while self.current().is_some_and(|c| c.end <= end) {
                self.take(n);
            }
            let last = self.last_line(n);
            while self.current().is_some_and(|c| c.line == last) {
                self.take(n);
            }
        }
    }
}

fn associate(
    tree: &Tree<'_>,
    comments: &[CommentInfo<'_>],
    lines: &crate::source::LineIndex,
) -> Vec<Vec<usize>> {
    let mut a = Associator {
        tree,
        comments,
        lines,
        cur: 0,
        map: vec![vec![]; tree.nodes.len()],
    };
    // `advance_through_directives`.
    if a.current().is_some_and(|c| c.text.starts_with(b"#!")) {
        a.cur += 1;
    }
    if a.current().is_some_and(|c| MAGIC_RE.is_match(c.text)) {
        a.cur += 1;
    }
    if a.current().is_some_and(|c| ENCODING_RE.is_match(c.text)) {
        a.cur += 1;
    }
    if let Some(root) = tree.root {
        a.visit(root);
    }
    a.map
}

// ---------------------------------------------------------------------------
// The cop.

struct Ctx<'a, 'pr, 's> {
    src: &'s [u8],
    tree: &'a Tree<'pr>,
    comments: &'a [CommentInfo<'s>],
    assoc: &'a [Vec<usize>],
    lines: &'a crate::source::LineIndex,
    cop: &'a Configured,
    /// Source bytes as UTF-8 (`SourceFile::decode_bytes`).
    decode: &'a Decode<'a>,
}

/// Re-encodes bytes of the file's source encoding to UTF-8.
pub type Decode<'a> = dyn Fn(&[u8]) -> String + Sync + 'a;

/// How deep the file's Prism tree nests, counted as ruby-prism's `Visit`
/// counts `visit_branch_node_enter` calls: leaves and the nodes a parent
/// visits through a typed field (`StatementsNode`, `ArgumentsNode`, ...)
/// add no level. Below [`DEEP`] it may return any bound not above it.
fn visit_depth(nodes: &NodeIndex<'_>) -> usize {
    // Every node counted: a bound that settles almost every file.
    let mut depth = vec![0u32; nodes.len()];
    let mut max = 0;
    for id in 1..nodes.len() as u32 {
        let p = nodes.parent(id).unwrap_or(0);
        let d = depth[p as usize] + 1;
        depth[id as usize] = d;
        max = max.max(d);
    }
    if max as usize + 1 <= DEEP {
        return max as usize + 1;
    }
    let mut max = 0;
    for (id, _) in nodes.iter() {
        let up = nodes.parent(id).map_or(0, |p| depth[p as usize]);
        let d = up + u32::from(!is_leaf(nodes.kind(id)) && nodes.entered(id));
        depth[id as usize] = d;
        max = max.max(d);
    }
    max as usize
}

/// The node kinds ruby-prism's `Visit::visit` enters with
/// `visit_leaf_node_enter`.
fn is_leaf(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::BackReferenceReadNode
            | Kind::BlockLocalVariableNode
            | Kind::BlockParameterNode
            | Kind::ClassVariableReadNode
            | Kind::ClassVariableTargetNode
            | Kind::ConstantReadNode
            | Kind::ConstantTargetNode
            | Kind::FalseNode
            | Kind::FloatNode
            | Kind::ForwardingArgumentsNode
            | Kind::ForwardingParameterNode
            | Kind::GlobalVariableReadNode
            | Kind::GlobalVariableTargetNode
            | Kind::ImplicitRestNode
            | Kind::InstanceVariableReadNode
            | Kind::InstanceVariableTargetNode
            | Kind::IntegerNode
            | Kind::ItLocalVariableReadNode
            | Kind::ItParametersNode
            | Kind::KeywordRestParameterNode
            | Kind::LocalVariableReadNode
            | Kind::LocalVariableTargetNode
            | Kind::MatchLastLineNode
            | Kind::NilNode
            | Kind::NoBlockParameterNode
            | Kind::NoKeywordsParameterNode
            | Kind::NumberedParametersNode
            | Kind::NumberedReferenceReadNode
            | Kind::RationalNode
            | Kind::RedoNode
            | Kind::RegularExpressionNode
            | Kind::RequiredKeywordParameterNode
            | Kind::RequiredParameterNode
            | Kind::RestParameterNode
            | Kind::RetryNode
            | Kind::SelfNode
            | Kind::SourceEncodingNode
            | Kind::SourceFileNode
            | Kind::SourceLineNode
            | Kind::StringNode
            | Kind::SymbolNode
            | Kind::TrueNode
            | Kind::XStringNode
    )
}

/// Prism nesting beyond which the tree is built on a thread of its own:
/// building it recurses more deeply than Prism's visitor, and upstream
/// itself handles a couple of thousand levels.
const DEEP: usize = 1000;
const DEEP_STACK: usize = 512 << 20;

/// Where upstream's `on_class`/`on_module` raises: the class or module's
/// start and the `RuboCop::AST` class whose `namespace` is undefined.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Raised {
    pub at: usize,
    pub class: &'static str,
}

/// Runs the cop over one parsed file: its offenses and the nodes it raises
/// at.
#[cfg(test)]
pub fn check(
    src: &[u8],
    root: &Node<'_>,
    comments: &[crate::directives::Comment],
    lines: &crate::source::LineIndex,
    cop: &Configured,
    decode: &Decode<'_>,
) -> (Vec<Offense>, Vec<Raised>) {
    check_indexed(
        src,
        &NodeIndex::build(root),
        root,
        comments,
        lines,
        cop,
        decode,
    )
}

/// [`check`] with the file's node index.
fn check_indexed(
    src: &[u8],
    nodes: &NodeIndex<'_>,
    root: &Node<'_>,
    comments: &[crate::directives::Comment],
    lines: &crate::source::LineIndex,
    cop: &Configured,
    decode: &Decode<'_>,
) -> (Vec<Offense>, Vec<Raised>) {
    if nodes.ids_of(Kind::ClassNode).is_empty() && nodes.ids_of(Kind::ModuleNode).is_empty() {
        return (vec![], vec![]);
    }
    if visit_depth(nodes) > DEEP {
        // Prism's nodes cannot cross threads: parse the bytes again there.
        let deep = std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(DEEP_STACK)
                .spawn_scoped(s, || {
                    let parse = ruby_prism::parse(src);
                    run(src, &parse.node(), comments, lines, cop, decode)
                })
                .ok()
                .map(|h| h.join())
        });
        match deep {
            Some(Ok(offenses)) => return offenses,
            Some(Err(panic)) => std::panic::resume_unwind(panic),
            None => {}
        }
    }
    run(src, root, comments, lines, cop, decode)
}

fn run(
    src: &[u8],
    root: &Node<'_>,
    comments: &[crate::directives::Comment],
    lines: &crate::source::LineIndex,
    cop: &Configured,
    decode: &Decode<'_>,
) -> (Vec<Offense>, Vec<Raised>) {
    let tree = Builder::build(root, cop.settings.whitequark);
    // `Comment#text` comes from Parser's buffer: transcoded to UTF-8, so a
    // non-ASCII annotation keyword matches in a non-UTF-8 file.
    let texts: Vec<std::borrow::Cow<'_, [u8]>> = comments
        .iter()
        .map(|c| {
            let raw = c.text(src);
            if raw.is_ascii() {
                return std::borrow::Cow::Borrowed(raw);
            }
            let text = decode(raw);
            if text.as_bytes() == raw {
                std::borrow::Cow::Borrowed(raw)
            } else {
                std::borrow::Cow::Owned(text.into_bytes())
            }
        })
        .collect();
    let infos: Vec<CommentInfo<'_>> = comments
        .iter()
        .zip(&texts)
        .map(|(c, text)| CommentInfo {
            end: c.end,
            line: lines.line_of(c.begin),
            text,
        })
        .collect();
    let assoc = associate(&tree, &infos, lines);
    let ctx = Ctx {
        src,
        tree: &tree,
        comments: &infos,
        assoc: &assoc,
        lines,
        cop,
        decode,
    };
    let mut out = vec![];
    let mut raised = vec![];
    for (i, n) in tree.nodes.iter().enumerate() {
        let body = match n.kind {
            // `on_class`: `return unless node.body`.
            K::Class => match n.slots[2] {
                Slot::Nil => continue,
                b => b,
            },
            K::Module => n.slots[1],
            _ => continue,
        };
        match ctx.check(i, body) {
            Ok(Some(o)) => out.push(o),
            Ok(None) => {}
            Err(class) => raised.push((i, Raised { at: n.start, class })),
        }
    }
    // The commissioner calls `on_class`/`on_module` walking the tree in
    // pre-order; errors are reported in that order.
    if raised.len() > 1 {
        let rank = preorder_ranks(&tree);
        raised.sort_by_key(|(i, _)| rank[*i]);
    }
    (out, raised.into_iter().map(|(_, r)| r).collect())
}

/// Each node's position in a pre-order walk of the tree from its root.
fn preorder_ranks(tree: &Tree<'_>) -> Vec<usize> {
    let mut rank = vec![usize::MAX; tree.nodes.len()];
    let mut stack: Vec<usize> = tree.root.into_iter().collect();
    let mut next = 0;
    while let Some(i) = stack.pop() {
        rank[i] = next;
        next += 1;
        for s in tree.nodes[i].slots.iter().rev() {
            if let Slot::N(c) = *s {
                stack.push(c);
            }
        }
    }
    rank
}

impl Ctx<'_, '_, '_> {
    fn node(&self, i: usize) -> &PNode<'_> {
        &self.tree.nodes[i]
    }

    fn line(&self, i: usize) -> usize {
        self.lines.line_of(self.node(i).start)
    }

    /// `check`: the offense, if any, or `Err` with the class of the node
    /// whose `namespace` raises.
    fn check(&self, n: usize, body: Slot) -> Result<Option<Offense>, &'static str> {
        match self.check_unless_raised(n, body) {
            Ok(o) => Ok(o),
            Err(Some(class)) => Err(class),
            Err(None) => Ok(None),
        }
    }

    fn check_unless_raised(&self, n: usize, body: Slot) -> Unqualified<Option<Offense>> {
        if self.namespace(body)
            || self.documentation_comment(n)
            || self.constant_allowed(n)
            || self.nodoc_self_or_outer_module(n)
            || self.include_statement_only(body)
        {
            return Ok(None);
        }
        let node = self.node(n);
        let Some(ident) = node.ident.as_ref() else {
            return Ok(None);
        };
        let identifier = self.identifier(n)?;
        let kind = if node.kind == K::Class {
            "class"
        } else {
            "module"
        };
        let message = format!("Missing top-level documentation comment for `{kind} {identifier}`.");
        Ok(Some(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            node.start,
            ident.location().end() as usize,
            None,
        )))
    }

    // `namespace?`
    fn namespace(&self, body: Slot) -> bool {
        let Slot::N(b) = body else {
            return false;
        };
        let node = self.node(b);
        if node.kind == K::Begin {
            node.slots.iter().all(|s| match *s {
                Slot::N(c) => self.constant_definition(c) || self.constant_visibility(c),
                _ => false,
            })
        } else {
            self.constant_definition(b)
        }
    }

    fn constant_definition(&self, i: usize) -> bool {
        matches!(self.node(i).kind, K::Class | K::Module | K::Casgn)
    }

    /// `(send nil? {:public_constant :private_constant} ({sym str} _))`
    fn constant_visibility(&self, i: usize) -> bool {
        let n = self.node(i);
        n.kind == K::Send
            && n.slots.len() == 3
            && n.slots[0] == Slot::Nil
            && matches!(n.name, b"public_constant" | b"private_constant")
            && matches!(n.slots[2], Slot::N(a) if matches!(self.node(a).kind, K::Sym | K::Str))
    }

    /// `(send nil? {:include :extend :prepend} const)`
    fn include_statement(&self, i: usize) -> bool {
        let n = self.node(i);
        n.kind == K::Send
            && n.slots.len() == 3
            && n.slots[0] == Slot::Nil
            && matches!(n.name, b"include" | b"extend" | b"prepend")
            && matches!(n.slots[2], Slot::N(a) if self.node(a).kind == K::Const)
    }

    // `include_statement_only?`: every child, recursively, is a node.
    fn include_statement_only(&self, s: Slot) -> bool {
        let Slot::N(i) = s else {
            return false;
        };
        self.include_statement(i)
            || self
                .node(i)
                .slots
                .iter()
                .all(|&c| self.include_statement_only(c))
    }

    // `DocumentationComment#documentation_comment?`
    fn documentation_comment(&self, n: usize) -> bool {
        let line = self.line(n);
        let preceding: Vec<&CommentInfo<'_>> = self.assoc[n]
            .iter()
            .map(|&c| &self.comments[c])
            .filter(|c| c.line < line)
            .collect();
        let Some(last) = preceding.last() else {
            return false;
        };
        if line - last.line != 1 || !COMMENT_LINE_RE.is_match(last.text) {
            return false;
        }
        preceding.iter().any(|c| {
            !self.annotation(c.text)
                && !INTERPRETER_RE.is_match(c.text)
                && !crate::directives::DirectiveComment::new(None, c.text.to_vec(), c.line as i64)
                    .is_directive()
        })
    }

    // `AnnotationComment#annotation?`
    fn annotation(&self, text: &[u8]) -> bool {
        let Some(re) = &self.cop.annotation else {
            return false;
        };
        let text = String::from_utf8_lossy(text);
        let Some(caps) = re.captures(&text) else {
            return false;
        };
        let keyword = caps.at(2).unwrap_or_default().as_bytes();
        let colon = caps.at(3).is_some();
        let space = caps.at(4).is_some();
        let note = caps.at(5).is_some();
        if !(colon || space) {
            return false;
        }
        let kw = String::from_utf8_lossy(keyword);
        let just_keyword_of_sentence = kw == capitalize(&kw) && !colon && space && note;
        !just_keyword_of_sentence
    }

    // `constant_allowed?`
    fn constant_allowed(&self, n: usize) -> bool {
        let Some(ident) = &self.node(n).ident else {
            return false;
        };
        let short = if let Some(c) = ident.as_constant_read_node() {
            c.name().as_slice().to_vec()
        } else if let Some(p) = ident.as_constant_path_node() {
            match p.name() {
                Some(name) => name.as_slice().to_vec(),
                None => return false,
            }
        } else {
            return false;
        };
        self.cop
            .settings
            .allowed_constants
            .iter()
            .any(|a| *a == (self.decode)(&short))
    }

    // `nodoc_self_or_outer_module?`
    fn nodoc_self_or_outer_module(&self, n: usize) -> bool {
        if self.nodoc_comment(Some(n), false) {
            return true;
        }
        let compact = self
            .node(n)
            .ident
            .as_ref()
            .is_some_and(|id| id.location().as_slice().windows(2).any(|w| w == b"::"));
        compact && self.nodoc_comment(self.outer_module(n), false)
    }

    /// `def_node_search :outer_module, '(const (const nil? _) _)'`: the
    /// first match in pre-order (`each_node`, Parser children order).
    fn outer_module(&self, i: usize) -> Option<usize> {
        let node = self.node(i);
        if node.kind == K::Const
            && let Slot::N(inner) = node.slots[0]
            && self.node(inner).kind == K::Const
            && self.node(inner).slots[0] == Slot::Nil
        {
            return Some(i);
        }
        node.slots.iter().find_map(|s| match *s {
            Slot::N(c) => self.outer_module(c),
            _ => None,
        })
    }

    // `nodoc_comment?`
    fn nodoc_comment(&self, mut node: Option<usize>, mut require_all: bool) -> bool {
        while let Some(n) = node {
            let nodoc = match self.node(n).slots.first() {
                None | Some(Slot::Nil) => return false,
                Some(Slot::Atom) => None,
                Some(Slot::N(f)) => self.assoc[*f].first().map(|&c| &self.comments[c]),
            };
            if let Some(c) = nodoc
                && c.line == self.line(n)
            {
                let re = if require_all {
                    &*NODOC_ALL_RE
                } else {
                    &*NODOC_RE
                };
                if re.is_match(c.text) {
                    return true;
                }
            }
            node = self.node(n).parent;
            require_all = true;
        }
        false
    }

    /// `identifier`: the class/module names from the outermost, or `None`
    /// where upstream raises (a namespace it cannot qualify).
    fn identifier(&self, n: usize) -> Unqualified<String> {
        let mut chain = vec![n];
        let mut p = self.node(n).parent;
        while let Some(a) = p {
            if matches!(self.node(a).kind, K::Class | K::Module) {
                chain.push(a);
            }
            p = self.node(a).parent;
        }
        let mut parts = vec![];
        for &c in chain.iter().rev() {
            parts.extend(self.qualify_const(self.node(c).ident.as_ref().ok_or(None)?)?);
        }
        Ok(parts.join("::").replacen("::::", "::", 1))
    }

    /// `qualify_const`.
    fn qualify_const(&self, node: &Node<'_>) -> Unqualified<Vec<String>> {
        let name = |id: &[u8]| (self.decode)(id);
        if let Some(c) = node.as_constant_read_node() {
            return Ok(vec![name(c.name().as_slice())]);
        }
        // `(const (const nil :Encoding) :UTF_8)`, whatever the encoding.
        if node.as_source_encoding_node().is_some() {
            return Ok(vec!["Encoding".into(), "UTF_8".into()]);
        }
        let p = node.as_constant_path_node().ok_or(None)?;
        let mut parts = match p.parent() {
            None => vec!["::".to_string()],
            Some(scope) => {
                // A constant to Prism may be a call to the Parser gem.
                let lexer_const =
                    match (scope.as_constant_read_node(), scope.as_constant_path_node()) {
                        (Some(c), _) => Some(c.name().as_slice().first().copied()),
                        (_, Some(p)) => Some(p.name().and_then(|m| m.as_slice().first().copied())),
                        _ => None,
                    };
                let call = |first: Option<u8>| {
                    self.cop.settings.whitequark && first.is_some_and(|b| b >= 0x80)
                };
                if lexer_const.is_some_and(|f| !call(f))
                    || scope.as_source_encoding_node().is_some()
                {
                    self.qualify_const(&scope)?
                } else if lexer_const.is_some() || qualifies_by_source(&scope) {
                    let (s, e) = range(&scope.location());
                    vec![(self.decode)(&self.src[s..e])]
                } else {
                    return Err(Some(ast_class(&scope)));
                }
            }
        };
        parts.push(name(p.name().ok_or(None)?.as_slice()));
        Ok(parts)
    }
}

/// A result `qualify_const` may not reach: `Err(Some(class))` where upstream
/// raises on a node of that `RuboCop::AST` class, `Err(None)` for a shape a
/// valid parse does not produce (no offense).
type Unqualified<T> = Result<T, Option<&'static str>>;

/// Parser's `str` or `dstr` for a Prism `StringNode`: a heredoc of two or
/// more lines (or none) and a multi-line literal with an opening are `dstr`.
fn string_kind(n: &ruby_prism::StringNode<'_>) -> K {
    let content = n.content_loc().as_slice();
    match n.opening_loc() {
        Some(open) if open.as_slice().starts_with(b"<<") => {
            match content.iter().filter(|&&b| b == b'\n').count() {
                1 => K::Str,
                _ => K::Dstr,
            }
        }
        Some(open) if splits(open.as_slice(), content) => K::Dstr,
        _ => K::Str,
    }
}

/// Whether a quoted literal opened by `open` is split into parts at its
/// newlines (`str` to `dstr`, `sym` to `dsym`): any newline but an escaped
/// one in an interpolating literal.
fn splits(open: &[u8], content: &[u8]) -> bool {
    let interpolating = open == b"\""
        || open == b":\""
        || (open.starts_with(b"%") && !open.starts_with(b"%q") && !open.starts_with(b"%s"));
    content
        .iter()
        .enumerate()
        .any(|(i, &b)| b == b'\n' && !(interpolating && i > 0 && content[i - 1] == b'\\'))
}

/// The `RuboCop::AST` class (`Builder::NODE_MAP`) of the Parser node for a
/// namespace `qualify_const` cannot name, whose `namespace` raises.
fn ast_class(node: &Node<'_>) -> &'static str {
    match node {
        Node::IntegerNode { .. } | Node::SourceLineNode { .. } => "IntNode",
        Node::FloatNode { .. } => "FloatNode",
        Node::RationalNode { .. } => "RationalNode",
        Node::ImaginaryNode { .. } => "ComplexNode",
        Node::StringNode { .. } => match string_kind(&node.as_string_node().unwrap()) {
            K::Dstr => "DstrNode",
            _ => "StrNode",
        },
        Node::SourceFileNode { .. }
        | Node::XStringNode { .. }
        | Node::InterpolatedXStringNode { .. } => "StrNode",
        Node::InterpolatedStringNode { .. } => "DstrNode",
        Node::SymbolNode { .. } => {
            let sym = node.as_symbol_node().unwrap();
            match sym.opening_loc() {
                Some(o) if splits(o.as_slice(), sym.content_loc().as_slice()) => "Node",
                _ => "SymbolNode",
            }
        }
        Node::RegularExpressionNode { .. } | Node::InterpolatedRegularExpressionNode { .. } => {
            "RegexpNode"
        }
        Node::ArrayNode { .. } => "ArrayNode",
        Node::HashNode { .. } => "HashNode",
        // A call with a literal block, `->`: `block`/`numblock`/`itblock`.
        Node::CallNode { .. } | Node::LambdaNode { .. } => "BlockNode",
        Node::SuperNode { .. } => match node.as_super_node().unwrap().block() {
            Some(b) if b.as_block_node().is_some() => "BlockNode",
            _ => "SuperNode",
        },
        Node::ForwardingSuperNode { .. } => {
            match node.as_forwarding_super_node().unwrap().block() {
                Some(_) => "BlockNode",
                None => "SuperNode",
            }
        }
        Node::DefinedNode { .. } => "DefinedNode",
        Node::BeginNode { .. } => "KeywordBeginNode",
        Node::IfNode { .. } | Node::UnlessNode { .. } => "IfNode",
        Node::CaseNode { .. } => "CaseNode",
        Node::CaseMatchNode { .. } => "CaseMatchNode",
        Node::WhileNode { .. } => "WhileNode",
        Node::UntilNode { .. } => "UntilNode",
        Node::ForNode { .. } => "ForNode",
        Node::DefNode { .. } => "DefNode",
        Node::ClassNode { .. } => "ClassNode",
        Node::ModuleNode { .. } => "ModuleNode",
        Node::SingletonClassNode { .. } => "SelfClassNode",
        // `begin` (parentheses), `nil`, `true`, `false`, `dsym`, `nth_ref`,
        // `back_ref`, ...
        _ => "Node",
    }
}

/// `node.type?(:cbase, :self, :call) || node.variable?`.
fn qualifies_by_source(node: &Node<'_>) -> bool {
    match node {
        Node::SelfNode { .. }
        | Node::LocalVariableReadNode { .. }
        | Node::ItLocalVariableReadNode { .. }
        | Node::InstanceVariableReadNode { .. }
        | Node::ClassVariableReadNode { .. }
        | Node::GlobalVariableReadNode { .. } => true,
        Node::CallNode { .. } => node
            .as_call_node()
            .unwrap()
            .block()
            .is_none_or(|b| b.as_block_node().is_none()),
        _ => false,
    }
}

/// Ruby's `String#capitalize`.
fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        None => String::new(),
        Some(f) => f
            .to_uppercase()
            .chain(chars.flat_map(char::to_lowercase))
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offenses_with(src: &str, settings: Settings) -> Vec<(usize, usize, String)> {
        let src = src.as_bytes();
        let parse = ruby_prism::parse(src);
        let comments = crate::directives::comments(&parse);
        let lines = crate::source::LineIndex::new(src);
        let cop = Configured::new(settings);
        let decode = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        let mut v: Vec<_> = check(src, &parse.node(), &comments, &lines, &cop, &decode)
            .0
            .into_iter()
            .map(|o| (o.begin, o.end, o.message))
            .collect();
        v.sort();
        v
    }

    fn settings() -> Settings {
        Settings {
            allowed_constants: vec![],
            keywords: ["TODO", "FIXME", "OPTIMIZE", "HACK", "REVIEW", "NOTE"]
                .map(String::from)
                .to_vec(),
            whitequark: false,
        }
    }

    fn messages(src: &str) -> Vec<String> {
        offenses_with(src, settings())
            .into_iter()
            .map(|o| o.2)
            .collect()
    }

    #[test]
    fn reports_undocumented_class() {
        let v = offenses_with("class MyClass\n  def method\n  end\nend\n", settings());
        assert_eq!(
            v,
            [(
                0,
                13,
                "Missing top-level documentation comment for `class MyClass`.".to_string()
            )]
        );
    }

    #[test]
    fn documentation_and_annotations() {
        assert!(messages("# Does fooing.\nclass Foo\n  def x; end\nend\n").is_empty());
        assert_eq!(
            messages("# OPTIMIZE: faster.\nclass Foo\n  def x; end\nend\n").len(),
            1
        );
        assert_eq!(
            messages("# rubocop:disable Style/For\nclass Foo\n  def x; end\nend\n").len(),
            1
        );
        // Separated by a blank line.
        assert_eq!(
            messages("# Copyright\n\nclass Foo\n  def x; end\nend\n").len(),
            1
        );
        // A comment after `begin` is the class's (no node consumes it).
        assert!(messages("begin # doc\n  class Foo\n    def x; end\n  end\nend\n").is_empty());
        // A comment after `do` decorates the send.
        assert_eq!(
            messages("foo do # doc\n  class Foo\n    def x; end\n  end\nend\n").len(),
            1
        );
    }

    #[test]
    fn rescue_node_takes_the_comment() {
        let src = "begin\n  # doc\n  class Foo\n    def x; end\n  end\nrescue\nend\n";
        assert_eq!(messages(src).len(), 1);
    }

    #[test]
    fn namespaces_and_includes() {
        assert!(
            messages("module Foo\n  class A; end\n  B = 1\n  private_constant :B\nend\n")
                .is_empty()
        );
        assert!(messages("module Foo\n  include Bar\n  extend Baz\nend\n").is_empty());
        assert!(messages("class Foo\n  class << self\n    include Bar\n  end\nend\n").is_empty());
        assert_eq!(messages("module Foo\n  include Bar, Baz\nend\n").len(), 1);
        assert!(messages("class Foo\n  nil\nend\n").is_empty());
        assert!(messages("class Foo\n  //\nend\n").is_empty());
        assert_eq!(messages("class Test\n  if //\n  end\nend\n").len(), 1);
    }

    #[test]
    fn nodoc() {
        assert!(messages("class Test #:nodoc:\n  def x; end\nend\n").is_empty());
        assert!(messages("class A::B::Test #:nodoc:\n  def x; end\nend\n").is_empty());
        assert!(messages(
            "module A #:nodoc: all\n  module B\n    T = 1\n    class C < P\n      T = 1\n    end\n  end\nend\n"
        )
        .is_empty());
        // `\s` in a double-quoted string is a space: a tab does not count.
        assert_eq!(
            messages("module A #:nodoc:\tall\n  class C\n    def x; end\n  end\nend\n").len(),
            1
        );
    }

    #[test]
    fn identifiers() {
        assert_eq!(
            messages("module A\n  class ::B\n    def x; end\n  end\nend\n"),
            ["Missing top-level documentation comment for `class A::::B`."]
        );
        assert_eq!(
            messages("class obj&.m::C\n  def x; end\nend\n"),
            ["Missing top-level documentation comment for `class obj&.m::C`."]
        );
        assert_eq!(
            messages("class __ENCODING__::C\n  def x; end\nend\n"),
            ["Missing top-level documentation comment for `class Encoding::UTF_8::C`."]
        );
        // Upstream raises on a namespace it cannot qualify.
        assert!(messages("class (A)::B\n  def x; end\nend\n").is_empty());
    }

    /// The nodes upstream raises at, with the class `namespace` is called on.
    fn raised(src: &str) -> Vec<(usize, &'static str)> {
        let src = src.as_bytes();
        let parse = ruby_prism::parse(src);
        let comments = crate::directives::comments(&parse);
        let lines = crate::source::LineIndex::new(src);
        let cop = Configured::new(settings());
        let (_, raised) = check(src, &parse.node(), &comments, &lines, &cop, &|b| {
            String::from_utf8_lossy(b).into_owned()
        });
        raised.into_iter().map(|r| (r.at, r.class)).collect()
    }

    #[test]
    fn unqualifiable_namespaces_raise() {
        for (ns, class) in [
            ("(A)", "Node"),
            ("1", "IntNode"),
            ("__LINE__", "IntNode"),
            ("1i", "ComplexNode"),
            ("\"s\"", "StrNode"),
            ("\"a\" \"b\"", "DstrNode"),
            ("`x`", "StrNode"),
            (":\"s#{x}\"", "Node"),
            (":\"a\nb\"", "Node"),
            ("%s(a\nb)", "Node"),
            (":\"a\\\nb\"", "SymbolNode"),
            ("[1]", "ArrayNode"),
            ("nil", "Node"),
            ("foo {}", "BlockNode"),
            ("-> {}", "BlockNode"),
            ("super", "SuperNode"),
            ("begin; A; end", "KeywordBeginNode"),
            ("class << self; end", "SelfClassNode"),
        ] {
            let src = format!("class {ns}::C\n  def x; end\nend\n");
            assert_eq!(raised(&src), [(0, class)], "{src}");
            assert!(messages(&src).is_empty(), "{src}");
        }
        // The identifier includes every enclosing class's name.
        assert_eq!(
            raised("class (A)::B\n  module C\n    def x; end\n  end\nend\n"),
            [(15, "Node")]
        );
        // Pre-order: the class before the module in its name.
        assert_eq!(
            raised("class (module X; end)::C\n  def x; end\nend\n"),
            [(0, "Node"), (7, "Node")]
        );
        // Only a class the cop would report raises.
        assert!(raised("# Doc.\nclass (A)::B\n  def x; end\nend\n").is_empty());
        assert!(raised("class (A)::B\nend\n").is_empty());
        assert!(raised("class (A)::B\n  include C\nend\n").is_empty());
    }

    #[test]
    fn allowed_constants() {
        let mut s = settings();
        s.allowed_constants = vec!["ClassMethods".into()];
        let v = offenses_with(
            "module A\n  module ClassMethods\n    def x; end\n  end\nend\n",
            s,
        );
        assert!(v.is_empty());
    }

    /// Deep nesting runs on a thread with a large stack; the runner's
    /// threads have 2 MiB (where Prism's own parser stops at about 5000).
    #[test]
    fn deep_nesting() {
        for n in [500usize, 3000] {
            for kind in 0..3 {
                let src = match kind {
                    0 => format!("class Foo\n  {}{}\nend\n", "[".repeat(n), "]".repeat(n)),
                    1 => format!("class Foo\n  X = {}\nend\n", vec!["a"; n].join(" + ")),
                    _ => format!("class Foo\n  x{}\nend\n", ".a".repeat(n)),
                };
                let ok = std::thread::Builder::new()
                    .stack_size(2 << 20)
                    .spawn(move || {
                        let src = src.into_bytes();
                        let parse = ruby_prism::parse(&src);
                        let comments = crate::directives::comments(&parse);
                        let lines = crate::source::LineIndex::new(&src);
                        let cop = Configured::new(Settings::default());
                        check(&src, &parse.node(), &comments, &lines, &cop, &|b| {
                            String::from_utf8_lossy(b).into_owned()
                        })
                        .0
                        .len()
                    })
                    .unwrap()
                    .join()
                    .ok();
                assert_eq!(ok, Some(usize::from(kind == 2)), "depth {n} kind {kind}");
            }
        }
    }
}
