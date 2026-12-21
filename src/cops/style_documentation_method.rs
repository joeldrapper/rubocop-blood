//! `Style/DocumentationMethod`, on a Parser-shaped view of Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_def`/`on_defs`: a method other than
//! `initialize` and not in `AllowedMethods` is checked, or its parent when
//! that is `(send nil? {:module_function :ruby2_keywords} ...)`. The checked
//! node is reported unless it is non-public (`DefNode#non_public?`, i.e.
//! `VisibilityHelp`) without `RequireForNonPublicMethods`, or it has a
//! documentation comment (`DocumentationComment#documentation_comment?`).
//!
//! The documentation comment comes from `processed_source.ast_with_comments`
//! (Parser's `Comment::Associator#associate_by_identity`), which depends on
//! every node before the method, so this file rebuilds the Parser tree from
//! Prism and runs the associator literally. The tree, its builder and the
//! associator are those of `style_documentation.rs` (which keeps them
//! private), with `def`/`defs` nodes and `sym` values added. See that file
//! for the Parser shapes that differ from Prism.
//!
//! Upstream quirks kept: a comment above `private def foo` (or `memoize def
//! foo`, `x = def foo`, `def foo; end if c`) belongs to the outer node, so
//! the method has no documentation; `def self.foo` after a bare `private` is
//! non-public (`node_visibility_from_visibility_block` does not look at the
//! receiver), while `private :foo` after it only counts for `def foo`; a
//! `module_function`/`ruby2_keywords` send with several methods in it is
//! reported once.

use super::nodes::{Id, Kind, NodeIndex};
use crate::config::value::Value;
use crate::config::{Config as RcConfig, CopConfig};
use crate::offense::{Offense, Severity};
use regex::bytes::Regex;
use ruby_prism::{Node, Visit};
use std::sync::LazyLock;

pub const COP_NAME: &str = "Style/DocumentationMethod";
const MSG: &str = "Missing method documentation comment.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DocumentationMethod),
    notes: "Parser comment association rebuilt on Prism (as Style/Documentation). Verified 0 diffs: spec corpus (6 groups, 44 offenses; also -a/-A), difftest 5 repos src + default, the same with --only (130,321 offenses) and --only -a/-A; copdiff on the default repos for RequireForNonPublicMethods true/false, AllowedMethods, and AllowedMethods with RequireForNonPublicMethods, at detected Ruby, 3.4 and (default, AllowedMethods + non-public) 2.7; edge cases at TargetRubyVersion 2.7 (Parser) and 3.4 (Prism) under each option: def/defs, endless defs, private/protected/public sections, `private def`, `private :foo`, module_function and ruby2_keywords (inline and bare), private_class_method, class << self, `def obj.foo`, operator names, comments above vs after a blank line, annotation-only and directive-only comments, magic and encoding comments, :nodoc: (def, class, all), =begin/=end, initialize, defs in blocks/if/begin/rescue, __END__, CRLF, ISO-8859-1 (names in AllowedMethods), invalid UTF-8, encoding: binary, disable directives",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct DocumentationMethod;

/// The configuration the cop reads.
#[derive(Debug, Clone, Default)]
pub struct Settings {
    /// `AllowedMethods`, as names.
    pub allowed_methods: Vec<String>,
    /// `RequireForNonPublicMethods`.
    pub require_for_non_public: bool,
    /// `Style/CommentAnnotation` `Keywords`.
    pub keywords: Vec<String>,
    /// The `parser_whitequark` engine (the Parser gem) parses the file.
    pub whitequark: bool,
}

impl super::NativeCop for DocumentationMethod {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &RcConfig,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config.fetch('AllowedMethods', []).map(&:to_sym)`.
        let allowed_methods = match cop_config.get("AllowedMethods") {
            None => vec![],
            Some(Value::Array(items)) => items
                .iter()
                .map(|v| match v {
                    Value::Str(s) | Value::Sym(s) => Ok(s.clone()),
                    _ => Err(format!("AllowedMethods item {}", v.inspect())),
                })
                .collect::<Result<_, _>>()?,
            Some(v) => return Err(format!("AllowedMethods {}", v.inspect())),
        };
        // `cop_config['RequireForNonPublicMethods']`, used for its truthiness.
        let require_for_non_public = cop_config
            .get("RequireForNonPublicMethods")
            .is_some_and(Value::truthy);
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
            allowed_methods,
            require_for_non_public,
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
        check(
            &file.source.raw,
            &file.parse.node(),
            file.nodes(),
            &comments,
            lines,
            self,
            Some(file.source),
        )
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
    Def,
    Defs,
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
    /// A `sym`'s value.
    sym: Vec<u8>,
    /// The `sym`'s value is UTF-8 whatever the source encoding (`\u`).
    sym_utf8: bool,
    /// A send's or def's method name.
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
            sym: Vec::new(),
            sym_utf8: false,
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
                Slot::N(i)
            }
            Node::ModuleNode { .. } => {
                let n = node.as_module_node().unwrap();
                let id = self.conv(&n.constant_path());
                let body = self.body(n.body());
                let i = self.add(K::Module, r.0, r.1, vec![id, body]);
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
                // A quoted symbol split at a newline is a Parser `dsym`; an
                // escaped newline in `:"..."` does not split it.
                let sym = node.as_symbol_node().unwrap();
                let multiline = match sym.opening_loc() {
                    Some(open) => splits(open.as_slice(), sym.content_loc().as_slice()),
                    None => node.location().as_slice().contains(&b'\n'),
                };
                let kind = if multiline { K::Other } else { K::Sym };
                let i = self.add(kind, r.0, r.1, vec![Slot::Atom]);
                self.nodes[i].sym = sym.unescaped().to_vec();
                self.nodes[i].sym_utf8 = sym.is_forced_utf8_encoding();
                Slot::N(i)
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
                let kind = if n.receiver().is_some() {
                    K::Defs
                } else {
                    K::Def
                };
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
                let i = self.add(kind, r.0, r.1, slots);
                self.nodes[i].name = n.name().as_slice();
                Slot::N(i)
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

// ---------------------------------------------------------------------------
// The cop.

struct Ctx<'a, 'pr, 's> {
    tree: &'a Tree<'pr>,
    comments: &'a [CommentInfo<'s>],
    assoc: &'a [Vec<usize>],
    lines: &'a crate::source::LineIndex,
    cop: &'a Configured,
    /// The file, to read names as Parser's UTF-8 buffer holds them.
    source: Option<&'a crate::source::SourceFile>,
}

/// How deep the nodes ruby-prism's visitor enters (through `Visit::visit`,
/// not a typed field) nest. Leaf nodes count too, so this can exceed the
/// branch-node nesting by one; it only picks the stack the tree is built on.
fn max_depth(nodes: &NodeIndex<'_>) -> usize {
    let mut ends: Vec<Id> = Vec::with_capacity(64);
    let mut max = 0;
    for id in 0..nodes.len() as Id {
        while ends.last().is_some_and(|&e| e <= id) {
            ends.pop();
        }
        if nodes.entered(id) {
            ends.push(nodes.subtree(id).end);
            max = max.max(ends.len());
        }
    }
    max
}

/// Prism nesting beyond which the tree is built on a thread of its own:
/// building it recurses more deeply than Prism's visitor, and upstream
/// itself handles a couple of thousand levels.
const DEEP: usize = 1000;
const DEEP_STACK: usize = 512 << 20;

/// `VisibilityHelp::VISIBILITY_SCOPES`.
const VISIBILITY_SCOPES: [&[u8]; 3] = [b"private", b"protected", b"public"];

/// Runs the cop over one parsed file.
pub fn check(
    src: &[u8],
    root: &Node<'_>,
    nodes: &NodeIndex<'_>,
    comments: &[crate::directives::Comment],
    lines: &crate::source::LineIndex,
    cop: &Configured,
    source: Option<&crate::source::SourceFile>,
) -> Vec<Offense> {
    // Whether the file has a method definition at all.
    if nodes.ids_of(Kind::DefNode).is_empty() {
        return vec![];
    }
    if max_depth(nodes) > DEEP {
        // Prism's nodes cannot cross threads: parse the bytes again there.
        let deep = std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(DEEP_STACK)
                .spawn_scoped(s, || {
                    let parse = ruby_prism::parse(src);
                    run(src, &parse.node(), comments, lines, cop, source)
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
    run(src, root, comments, lines, cop, source)
}

fn run(
    src: &[u8],
    root: &Node<'_>,
    comments: &[crate::directives::Comment],
    lines: &crate::source::LineIndex,
    cop: &Configured,
    source: Option<&crate::source::SourceFile>,
) -> Vec<Offense> {
    let tree = Builder::build(root, cop.settings.whitequark);
    // `Comment#text` comes from Parser's buffer: transcoded to UTF-8, so a
    // non-ASCII annotation keyword matches in a non-UTF-8 file.
    let texts: Vec<std::borrow::Cow<'_, [u8]>> = comments
        .iter()
        .map(|c| {
            let raw = c.text(src);
            match source {
                Some(f) if !raw.is_ascii() => match f.decode_bytes(raw) {
                    std::borrow::Cow::Borrowed(_) => std::borrow::Cow::Borrowed(raw),
                    std::borrow::Cow::Owned(t) => std::borrow::Cow::Owned(t.into_bytes()),
                },
                _ => std::borrow::Cow::Borrowed(raw),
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
        tree: &tree,
        comments: &infos,
        assoc: &assoc,
        lines,
        cop,
        source,
    };
    let mut out: Vec<Offense> = vec![];
    let mut seen = std::collections::HashSet::new();
    for (i, n) in tree.nodes.iter().enumerate() {
        if !matches!(n.kind, K::Def | K::Defs) {
            continue;
        }
        if let Some(at) = ctx.on_def(i)
            && seen.insert((ctx.node(at).start, ctx.node(at).end))
        {
            let node = ctx.node(at);
            out.push(super::util::offense(
                COP_NAME,
                Severity::Convention,
                MSG.into(),
                node.start,
                node.end,
                None,
            ));
        }
    }
    out
}

impl Ctx<'_, '_, '_> {
    fn node(&self, i: usize) -> &PNode<'_> {
        &self.tree.nodes[i]
    }

    fn line(&self, i: usize) -> usize {
        self.lines.line_of(self.node(i).start)
    }

    /// `on_def`: the node to report, if any.
    fn on_def(&self, n: usize) -> Option<usize> {
        let name = self.node(n).name;
        // `AllowedMethods` holds UTF-8 strings; Parser's names come from its
        // buffer, transcoded from the source encoding.
        let decoded = match self.source {
            Some(src) => src.decode_bytes(name),
            None => String::from_utf8_lossy(name),
        };
        if name == b"initialize"
            || self
                .cop
                .settings
                .allowed_methods
                .iter()
                .any(|m| *m == decoded)
        {
            return None;
        }
        let parent = self.node(n).parent;
        let target = match parent {
            Some(p) if self.modifier_node(p) => p,
            _ => n,
        };
        // `check`.
        if self.non_public(target) && !self.cop.settings.require_for_non_public {
            return None;
        }
        if self.documentation_comment(target) {
            return None;
        }
        Some(target)
    }

    /// `(send nil? NAMES ...)`, with a method name among `names`.
    fn bare_send(&self, i: usize, names: &[&[u8]]) -> bool {
        let n = self.node(i);
        n.kind == K::Send && n.slots.first() == Some(&Slot::Nil) && names.contains(&n.name)
    }

    /// `modifier_node?`: `(send nil? {:module_function :ruby2_keywords} ...)`.
    fn modifier_node(&self, i: usize) -> bool {
        self.bare_send(i, &[b"module_function", b"ruby2_keywords"])
    }

    /// The node's only argument, when a send has exactly one.
    fn sole_arg(&self, i: usize) -> Option<usize> {
        match self.node(i).slots[..] {
            [_, _, Slot::N(a)] => Some(a),
            _ => None,
        }
    }

    // `DefNode#non_public?`
    fn non_public(&self, n: usize) -> bool {
        // `non_public_modifier?(node.parent)`:
        // `(send nil? {:private :protected :private_class_method} (any_def ...))`.
        let modifier = self.node(n).parent.is_some_and(|p| {
            self.bare_send(p, &[b"private", b"protected", b"private_class_method"])
                && self
                    .sole_arg(p)
                    .is_some_and(|a| matches!(self.node(a).kind, K::Def | K::Defs))
        });
        modifier || self.node_visibility(n) != b"public"
    }

    /// The node's parent's children, and its index among them.
    fn siblings(&self, n: usize) -> Option<(&[Slot], usize)> {
        let p = self.node(n).parent?;
        let slots = &self.node(p).slots[..];
        let at = slots.iter().position(|s| *s == Slot::N(n))?;
        Some((slots, at))
    }

    // `VisibilityHelp#node_visibility`
    fn node_visibility(&self, n: usize) -> &[u8] {
        self.visibility_inline(n)
            .or_else(|| self.visibility_from_block(n))
            .unwrap_or(b"public")
    }

    // `node_visibility_from_visibility_inline` (only for `def`).
    fn visibility_inline(&self, n: usize) -> Option<&[u8]> {
        if self.node(n).kind != K::Def {
            return None;
        }
        // `visibility_inline_on_def?(parent)`: `(send nil? VISIBILITY_SCOPES def)`.
        if let Some(p) = self.node(n).parent
            && self.bare_send(p, &VISIBILITY_SCOPES)
            && self
                .sole_arg(p)
                .is_some_and(|a| self.node(a).kind == K::Def)
        {
            return Some(self.node(p).name);
        }
        // `right_siblings.reverse.find` with
        // `(send nil? VISIBILITY_SCOPES <(sym %method_name) ...>)`.
        let (slots, at) = self.siblings(n)?;
        let name = self.node(n).name;
        slots[at + 1..].iter().rev().find_map(|s| match *s {
            Slot::N(i)
                if self.bare_send(i, &VISIBILITY_SCOPES)
                    && self.node(i).slots[2..].iter().any(|a| match *a {
                        Slot::N(a) => self.node(a).kind == K::Sym && self.same_name(a, name),
                        _ => false,
                    }) =>
            {
                Some(self.node(i).name)
            }
            _ => None,
        })
    }

    /// Whether the `sym` node `a` names the method `name`, both read as
    /// Parser's UTF-8 buffer gives them (a source-encoded def name, a sym
    /// that `\u` escapes made UTF-8).
    fn same_name(&self, a: usize, name: &[u8]) -> bool {
        let sym = &self.node(a).sym;
        if sym.is_ascii() && name.is_ascii() {
            return sym.as_slice() == name;
        }
        let Some(src) = self.source else {
            return sym.as_slice() == name;
        };
        let sym = if self.node(a).sym_utf8 {
            String::from_utf8_lossy(sym)
        } else {
            src.decode_bytes(sym)
        };
        sym == src.decode_bytes(name)
    }

    // `node_visibility_from_visibility_block`: the last bare
    // `(send nil? VISIBILITY_SCOPES)` before the node among its siblings.
    fn visibility_from_block(&self, n: usize) -> Option<&[u8]> {
        let (slots, at) = self.siblings(n)?;
        slots[..at].iter().rev().find_map(|s| match *s {
            Slot::N(i)
                if self.bare_send(i, &VISIBILITY_SCOPES) && self.node(i).slots.len() == 2 =>
            {
                Some(self.node(i).name)
            }
            _ => None,
        })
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
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offenses_with(src: &str, settings: Settings) -> Vec<(usize, usize)> {
        let src = src.as_bytes();
        let parse = ruby_prism::parse(src);
        let comments = crate::directives::comments(&parse);
        let lines = crate::source::LineIndex::new(src);
        let cop = Configured::new(settings);
        let mut v: Vec<(usize, usize)> = check(
            src,
            &parse.node(),
            &NodeIndex::build(&parse.node()),
            &comments,
            &lines,
            &cop,
            None,
        )
        .iter()
        .map(|o| (o.begin, o.end))
        .collect();
        v.sort();
        v
    }

    fn settings() -> Settings {
        Settings {
            keywords: ["TODO", "FIXME", "OPTIMIZE", "HACK", "REVIEW", "NOTE"]
                .iter()
                .map(|s| s.to_string())
                .collect(),
            ..Settings::default()
        }
    }

    fn count(src: &str) -> usize {
        offenses_with(src, settings()).len()
    }

    #[test]
    fn documented_and_undocumented() {
        assert_eq!(offenses_with("def foo\nend\n", settings()), vec![(0, 11)]);
        assert_eq!(count("# Doc\ndef foo\nend\n"), 0);
        assert_eq!(count("# Doc\n\ndef foo\nend\n"), 1);
        assert_eq!(count("# TODO: later\ndef foo\nend\n"), 1);
        assert_eq!(count("# rubocop:disable Foo/Bar\ndef foo\nend\n"), 1);
        assert_eq!(count("def initialize\nend\n"), 0);
        assert_eq!(count("# Doc\ndef self.foo\nend\n"), 0);
        assert_eq!(count("x = 1 # Doc\ndef foo\nend\n"), 1);
    }

    #[test]
    fn modifiers() {
        assert_eq!(count("# Doc\nmodule_function def foo\nend\n"), 0);
        assert_eq!(
            offenses_with("module_function def foo\nend\n", settings()),
            vec![(0, 27)]
        );
        assert_eq!(count("module_function(def a; end, def b; end)\n"), 1);
        // The comment belongs to the `private` send.
        assert_eq!(count("# Doc\nprivate def foo\nend\n"), 0);
        let s = Settings {
            require_for_non_public: true,
            ..settings()
        };
        assert_eq!(
            offenses_with("# Doc\nprivate def foo\nend\n", s.clone()).len(),
            1
        );
        assert_eq!(offenses_with("# Doc\nmemoize def foo\nend\n", s).len(), 1);
    }

    #[test]
    fn visibility() {
        let src = "class A\n  private\n  def foo; end\n  def self.bar; end\nend\n";
        assert_eq!(count(src), 0);
        assert_eq!(count("class A\n  def foo; end\n  private :foo\nend\n"), 0);
        assert_eq!(
            count("class A\n  def self.foo; end\n  private :foo\nend\n"),
            1
        );
        assert_eq!(
            count("class A\n  private\n  public\n  def foo; end\nend\n"),
            1
        );
        assert_eq!(count("class A\n  private def self.foo; end\nend\n"), 0);
        assert_eq!(count("class A\n  public def foo; end\nend\n"), 1);
        let s = Settings {
            allowed_methods: vec!["foo".into()],
            ..settings()
        };
        assert!(offenses_with("def foo; end\n", s).is_empty());
    }
}
