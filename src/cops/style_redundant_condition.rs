//! `Style/RedundantCondition`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_if`, on the Parser gem's
//! AST: every `if`, `unless`, ternary, `elsif` and modifier form. In Prism
//! these are `IfNode` (`if`, `elsif`, ternary, modifier `if`) and
//! `UnlessNode`. Pattern guards (`in x if y`) are modifier `IfNode`s in
//! Prism and `if_guard`s in Parser; modifiers never offend, so visiting them
//! changes nothing.
//!
//! The decision runs on the Parser AST upstream builds, lowered with
//! [`parser_eq`] (structural `==`, `check_condition` on the condition,
//! `unless` children swapped: `(if cond else_body unless_body)`). Upstream
//! mixes the raw children (`*node`) and `IfNode#if_branch`/`#else_branch`
//! (which swap them back for `unless`); both are reproduced:
//!
//! * `offense?`: the raw `else` child (children[2]) is not an `if` nor a
//!   `[]=` send; the condition is synonymous with the raw `if` child
//!   (children[1]): `==` to it, or `true` with a predicate condition (`if`
//!   and ternaries only), or the same variable assigned in both raw branches
//!   with the condition as the value, or the same one-argument method called
//!   in both branches with the condition as the argument; not an `elsif`;
//!   and the raw `else` child is a ternary's, absent, of a specialized
//!   rubocop-ast class (`NODE_MAP`), or single-line.
//! * an `if` is skipped when any `if` ancestor offends (on its own terms).
//! * the corrector block skips correcting when `contains_comments?` holds
//!   for any descendant (`CommentsHelp#find_end_line`, see
//!   [`Checker::has_comments`]), and raises `NoMethodError` (reproduced as a
//!   cop error, no offense) for `if true; true; else; x; end`
//!   (`condition.arguments` on a `true` node) and for an `unless` whose body
//!   is empty but whose `else` repeats the condition (`nil.parent`).

use super::mixins::allowed_methods::AllowedMethods;
use super::nodes::{Id, Kind};
use super::style_redundant_self_assignment::parser_eq::{self, PNode, Val};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node, Visit};

pub const COP_NAME: &str = "Style/RedundantCondition";
pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantCondition),
    status: super::Status::Verified,
    notes: "0 diffs: copdiff spec+default+src, difftest repos+specs, autocorrect -a/-A (repos, minicorpus); AllowedMethods default/[]/custom, IgnoredMethods/ExcludedMethods (string and regexp), symbol entries, SafeAutoCorrect/AutoCorrect false; edge files (CRLF, heredocs, multibyte, &., _1/it, ranges, rescue/not/and, binary ops, comments) at 2.7 whitequark, 3.4 whitequark and prism",
};

const MSG: &str = "Use double pipes `||` instead.";
const REDUNDANT_CONDITION: &str = "This condition is not needed.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantCondition;

impl super::NativeCop for RedundantCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allowed = AllowedMethods::from_config(cop_config)?;
        // `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            allowed,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            engine: parser_eq::Engine::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    allowed: AllowedMethods,
    safe: bool,
    engine: parser_eq::Engine,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let idx = file.source.line_index();
        let mut comment_lines: Vec<usize> = file
            .parse
            .comments()
            .map(|c| idx.line_of(c.location().start() as usize) + 1)
            .collect();
        comment_lines.sort_unstable();
        let mut v = Checker {
            cfg: self,
            file,
            idx,
            path: file.path.as_os_str().as_bytes(),
            comment_lines,
            stack: vec![],
            offending: 0,
            offenses: vec![],
        };
        let nodes = file.nodes();
        // Subtree ends of the `if`s around the one being checked that
        // passed `redundant_condition_offense?`.
        let mut open: Vec<Id> = vec![];
        for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]) {
            while open.last().is_some_and(|&end| end <= id) {
                open.pop();
            }
            v.offending = open.len();
            // The old walk's stack: the ancestors it entered through
            // `Visit::visit`, outermost first, then the node itself.
            v.stack.clear();
            v.stack.extend(
                nodes
                    .ancestors(id)
                    .filter(|&a| nodes.entered(a))
                    .map(|a| nodes.node(a)),
            );
            v.stack.reverse();
            let node = nodes.node(id);
            v.stack.push(node);
            if v.on_if(node) {
                open.push(nodes.subtree(id).end);
            }
        }
        let mut offenses = v.offenses;
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// `NODE_MAP` of rubocop-ast 1.53.0: the node types with a class of their
/// own (`instance_of?(AST::Node)` is false for these).
const SPECIALIZED: &[&str] = &[
    "and",
    "and_asgn",
    "alias",
    "arg",
    "blockarg",
    "forward_arg",
    "kwarg",
    "kwoptarg",
    "kwrestarg",
    "optarg",
    "restarg",
    "shadowarg",
    "args",
    "array",
    "lvasgn",
    "ivasgn",
    "cvasgn",
    "gvasgn",
    "block",
    "numblock",
    "itblock",
    "break",
    "case_match",
    "casgn",
    "case",
    "class",
    "complex",
    "const",
    "def",
    "defined?",
    "defs",
    "dstr",
    "ensure",
    "for",
    "forward_args",
    "forwarded_kwrestarg",
    "float",
    "hash",
    "if",
    "in_pattern",
    "int",
    "index",
    "indexasgn",
    "irange",
    "erange",
    "kwargs",
    "kwbegin",
    "kwsplat",
    "lambda",
    "masgn",
    "mlhs",
    "module",
    "next",
    "op_asgn",
    "or_asgn",
    "or",
    "pair",
    "procarg0",
    "rational",
    "regexp",
    "rescue",
    "resbody",
    "return",
    "csend",
    "send",
    "str",
    "xstr",
    "sclass",
    "super",
    "zsuper",
    "sym",
    "until",
    "until_post",
    "lvar",
    "ivar",
    "cvar",
    "gvar",
    "when",
    "while",
    "while_post",
    "yield",
];

/// `ARGUMENT_WITH_OPERATOR_TYPES`.
const ARGUMENT_WITH_OPERATOR_TYPES: &[&str] = &[
    "splat",
    "block_pass",
    "forwarded_restarg",
    "forwarded_kwrestarg",
    "forwarded_args",
];

/// `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// `Node::COMPARISON_OPERATORS`.
const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

fn pnode(v: &Val) -> Option<&PNode> {
    match v {
        Val::Node(p) => Some(p),
        _ => None,
    }
}

fn is_ty(v: &Val, tys: &[&str]) -> bool {
    v.ty().is_some_and(|t| tys.contains(&t))
}

fn sym(v: Option<&Val>) -> Option<&[u8]> {
    match v {
        Some(Val::Sym(s)) => Some(s),
        _ => None,
    }
}

/// The method name of a `send`/`csend`.
fn method_name(v: &Val) -> Option<&[u8]> {
    if !is_ty(v, &["send", "csend"]) {
        return None;
    }
    sym(pnode(v)?.children.get(1))
}

/// The Parser arguments of a `send`/`csend`.
fn send_args(v: &Val) -> &[Val] {
    match pnode(v) {
        Some(p) if p.children.len() > 2 => &p.children[2..],
        _ => &[],
    }
}

/// `asgn_type?`.
fn asgn_type(v: &Val) -> bool {
    is_ty(v, &["lvasgn", "ivasgn", "cvasgn", "gvasgn", "casgn"])
}

/// `AsgnNode#name` / `CasgnNode#name`.
fn asgn_name(v: &Val) -> Option<&Val> {
    let p = pnode(v)?;
    p.children.get(if p.ty == "casgn" { 1 } else { 0 })
}

/// `AsgnNode#expression` / `CasgnNode#expression`.
fn asgn_expr(v: &Val) -> Option<&Val> {
    let p = pnode(v)?;
    p.children.get(if p.ty == "casgn" { 2 } else { 1 })
}

/// `branches_have_assignment?` on the raw branches.
fn branches_have_assignment(v1: &Val, v2: &Val) -> bool {
    if matches!(v1, Val::Nil) || matches!(v2, Val::Nil) {
        return false;
    }
    asgn_type(v1) && asgn_type(v2) && asgn_name(v1).is_some() && asgn_name(v1) == asgn_name(v2)
}

/// `argument_with_operator?`.
fn argument_with_operator(arg: &Val) -> bool {
    if is_ty(arg, ARGUMENT_WITH_OPERATOR_TYPES) {
        return true;
    }
    if !is_ty(arg, &["hash"]) {
        return false;
    }
    match pnode(arg).and_then(|p| p.children.first()) {
        Some(first) => is_ty(first, &["kwsplat", "forwarded_kwrestarg"]),
        None => false,
    }
}

/// `single_argument_method?`.
fn single_argument_method(v: &Val) -> bool {
    if !is_ty(v, &["send"]) || method_name(v) == Some(b"[]") || send_args(v).len() != 1 {
        return false;
    }
    !argument_with_operator(&send_args(v)[0])
}

/// `branches_have_method?` (symmetric in the branches).
fn branches_have_method(v1: &Val, v2: &Val) -> bool {
    if matches!(v1, Val::Nil) || matches!(v2, Val::Nil) {
        return false;
    }
    single_argument_method(v1)
        && single_argument_method(v2)
        && method_name(v1) == method_name(v2)
        && pnode(v1).map(|p| &p.children[0]) == pnode(v2).map(|p| &p.children[0])
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kw {
    Ternary,
    If,
    Elsif,
    Unless,
}

/// A Parser `if` node, with its raw children as Prism nodes.
struct Cond<'pr> {
    node: Node<'pr>,
    kw: Kw,
    modifier: bool,
    pred: Node<'pr>,
    /// Raw children[1] and children[2]: a single statement, or the
    /// `StatementsNode` for a `begin` of several.
    c1: Option<Node<'pr>>,
    c2: Option<Node<'pr>>,
    /// `loc.else` (not for ternaries).
    else_kw: Option<usize>,
    /// The ternary's `?` and `:`.
    question: Option<Location<'pr>>,
    colon: Option<Location<'pr>>,
    /// `loc.end`.
    end_kw: Option<usize>,
}

/// The Parser body of a statement list.
fn body<'pr>(s: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let s = s?;
    let b = s.body();
    match b.len() {
        0 => None,
        1 => b.iter().next(),
        _ => Some(s.as_node()),
    }
}

fn is_if_like(n: &Node<'_>) -> bool {
    n.as_if_node().is_some() || n.as_unless_node().is_some()
}

impl<'pr> Cond<'pr> {
    fn of(node: &Node<'pr>) -> Option<Cond<'pr>> {
        if let Some(i) = node.as_if_node() {
            let kw = match i.if_keyword_loc() {
                None => Kw::Ternary,
                Some(l) if l.as_slice() == b"elsif" => Kw::Elsif,
                Some(_) => Kw::If,
            };
            let (c2, else_kw, colon) = match i.subsequent() {
                Some(s) => {
                    if let Some(e) = s.as_else_node() {
                        let l = e.else_keyword_loc();
                        let start = l.start() as usize;
                        if kw == Kw::Ternary {
                            (body(e.statements()), None, Some(l))
                        } else {
                            (body(e.statements()), Some(start), None)
                        }
                    } else {
                        let start = s.as_if_node().and_then(|e| e.if_keyword_loc());
                        (Some(s), start.map(|l| l.start() as usize), None)
                    }
                }
                None => (None, None, None),
            };
            return Some(Cond {
                node: i.as_node(),
                kw,
                modifier: kw == Kw::If && i.end_keyword_loc().is_none(),
                pred: i.predicate(),
                c1: body(i.statements()),
                c2,
                else_kw,
                question: if kw == Kw::Ternary {
                    i.then_keyword_loc()
                } else {
                    None
                },
                colon,
                end_kw: i.end_keyword_loc().map(|l| l.start() as usize),
            });
        }
        let u = node.as_unless_node()?;
        let e = u.else_clause();
        Some(Cond {
            node: u.as_node(),
            kw: Kw::Unless,
            modifier: u.end_keyword_loc().is_none(),
            pred: u.predicate(),
            c1: e.as_ref().and_then(|e| body(e.statements())),
            c2: body(u.statements()),
            else_kw: e.map(|e| e.else_keyword_loc().start() as usize),
            question: None,
            colon: None,
            end_kw: u.end_keyword_loc().map(|l| l.start() as usize),
        })
    }

    fn ternary(&self) -> bool {
        self.kw == Kw::Ternary
    }
}

/// The lowered raw children of an offending node.
struct Vals {
    cond: Val,
    v1: Val,
    v2: Val,
}

struct Checker<'a, 'f, 'pr> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    idx: &'a crate::source::LineIndex,
    path: &'a [u8],
    /// 1-based lines of the comments, sorted.
    comment_lines: Vec<usize>,
    /// The Prism ancestors of the node being visited, itself included
    /// (typed-field nodes such as `ArgumentsNode` left out).
    stack: Vec<&'a Node<'pr>>,
    /// How many `if` ancestors pass `redundant_condition_offense?`.
    offending: usize,
    offenses: Vec<Offense>,
}

enum Fix {
    /// No correction (comments).
    None,
    Corrector(Corrector),
    /// The corrector block raised.
    Error(&'static str),
}

impl<'pr> Checker<'_, '_, 'pr> {
    fn src(&self, begin: usize, end: usize) -> Vec<u8> {
        let mut out = vec![];
        self.file.source.buffer_bytes(begin, end, &mut out);
        out
    }

    fn node_src(&self, n: &Node<'_>) -> Vec<u8> {
        let l = n.location();
        self.src(l.start() as usize, l.end() as usize)
    }

    /// 1-based line of a byte offset.
    fn line(&self, byte: usize) -> usize {
        self.idx.line_of(byte) + 1
    }

    fn comment_in(&self, first: usize, end: usize) -> bool {
        if first >= end {
            return false;
        }
        let i = self.comment_lines.partition_point(|&l| l < first);
        self.comment_lines.get(i).is_some_and(|&l| l < end)
    }

    /// `parser_eq::Options` for nodes inside the innermost method.
    fn options(&self) -> parser_eq::Options<'_> {
        let mut forwarding = 0;
        for n in self.stack.iter().rev() {
            if let Some(d) = n.as_def_node() {
                forwarding = parser_eq::def_forwarding(d.parameters());
                break;
            }
            if n.as_class_node().is_some()
                || n.as_module_node().is_some()
                || n.as_singleton_class_node().is_some()
            {
                break;
            }
        }
        parser_eq::Options {
            source: &self.file.source.raw,
            path: self.path,
            engine: self.cfg.engine,
            forwarding,
        }
    }

    /// `redundant_condition_offense?`, with the lowered children when it
    /// holds.
    fn offense(&self, c: &Cond<'pr>) -> Option<Vals> {
        if c.modifier || c.kw == Kw::Elsif {
            return None;
        }
        // `use_if_branch?` (also covers `elsif_conditional?`).
        if c.c2.as_ref().is_some_and(is_if_like) {
            return None;
        }
        let Val::Node(mut p) = parser_eq::lower(&self.options(), &c.node) else {
            return None;
        };
        if p.ty != "if" || p.children.len() != 3 {
            return None;
        }
        let v2 = p.children.pop().unwrap_or(Val::Nil);
        let v1 = p.children.pop().unwrap_or(Val::Nil);
        let cond = p.children.pop().unwrap_or(Val::Nil);
        // `use_hash_key_assignment?`
        if is_ty(&v2, &["send"]) && method_name(&v2) == Some(b"[]=") {
            return None;
        }
        let vals = Vals { cond, v1, v2 };
        if !self.synonymous(c, &vals) {
            return None;
        }
        let else_ok = c.ternary()
            || match &c.c2 {
                None => true,
                Some(n) => {
                    is_ty(&vals.v2, SPECIALIZED) || {
                        let l = n.location();
                        self.idx.line_of(l.start() as usize) == self.idx.line_of(l.end() as usize)
                    }
                }
            };
        else_ok.then_some(vals)
    }

    /// `synonymous_condition_and_branch?`.
    fn synonymous(&self, c: &Cond<'pr>, v: &Vals) -> bool {
        if v.cond == v.v1 {
            return true;
        }
        if self.if_branch_is_true_type_and_else_is_not(c, v) {
            return true;
        }
        if branches_have_assignment(&v.v1, &v.v2) && asgn_expr(&v.v1) == Some(&v.cond) {
            return true;
        }
        branches_have_method(&v.v1, &v.v2)
            && send_args(&v.v1).first() == Some(&v.cond)
            && method_name(&v.v1) != Some(b"[]")
    }

    /// `if_branch_is_true_type_and_else_is_not?` (`if` and ternaries, whose
    /// branches are the raw ones).
    fn if_branch_is_true_type_and_else_is_not(&self, c: &Cond<'pr>, v: &Vals) -> bool {
        if !matches!(c.kw, Kw::Ternary | Kw::If) {
            return false;
        }
        let Some(name) = method_name(&v.cond) else {
            return false;
        };
        if !name.ends_with(b"?")
            || self
                .cfg
                .allowed
                .allowed_method(&String::from_utf8_lossy(name))
        {
            return false;
        }
        is_ty(&v.v1, &["true"]) && !matches!(v.v2, Val::Nil) && !is_ty(&v.v2, &["true"])
    }

    fn on_if(&mut self, node: &Node<'pr>) -> bool {
        let Some(c) = Cond::of(node) else {
            return false;
        };
        let Some(vals) = self.offense(&c) else {
            return false;
        };
        if self.offending > 0 {
            return true;
        }
        // `redundant_condition?`: no (semantic) else branch.
        let semantic_else = if c.kw == Kw::Unless { &c.c1 } else { &c.c2 };
        let message = if semantic_else.is_none() {
            REDUNDANT_CONDITION
        } else {
            MSG
        };
        let bhm = branches_have_method(&vals.v1, &vals.v2);
        let nl = c.node.location();
        let (begin, end) = match (&c.question, &c.colon) {
            (Some(q), Some(col)) if !bhm => (q.start() as usize, col.end() as usize),
            _ => (nl.start() as usize, nl.end() as usize),
        };
        let fix = if self.file.enabled_lines(COP_NAME, begin, end) {
            self.autocorrect(&c, &vals, bhm, begin, end)
        } else {
            Fix::None
        };
        let corrector = match fix {
            Fix::Error(message) => {
                let (line, column) = self.idx.line_col(nl.start() as usize);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "NoMethodError".into(),
                    message: message.into(),
                });
                return true;
            }
            Fix::None => None,
            Fix::Corrector(c) => Some(c),
        };
        let edits = corrector.as_ref().map(|c| {
            c.as_replacements()
                .into_iter()
                .map(|(begin, end, replacement)| Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                })
                .collect()
        });
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: corrector.is_some(),
            edits: edits.unwrap_or_default(),
            corrector,
            ..Default::default()
        });
        true
    }

    /// The corrector block.
    fn autocorrect(&self, c: &Cond<'pr>, v: &Vals, bhm: bool, begin: usize, end: usize) -> Fix {
        if self.has_comments(c) {
            return Fix::None;
        }
        let mut corrector = Corrector::new(self.file.source.raw.len());
        let nl = c.node.location();
        let (ns, ne) = (nl.start() as usize, nl.end() as usize);
        if c.ternary() && !bhm {
            // `correct_ternary`
            let _ = corrector.replace(begin, end, b"||".to_vec());
            if is_ty(&v.v2, &["irange", "erange"])
                && let Some(e) = &c.c2
            {
                let l = e.location();
                let _ = corrector.wrap(
                    l.start() as usize,
                    l.end() as usize,
                    b"(".to_vec(),
                    b")".to_vec(),
                );
            }
        } else if c.kw != Kw::Unless && c.c2.is_none() {
            let text = c.c1.as_ref().map(|n| self.node_src(n)).unwrap_or_default();
            let _ = corrector.replace(ns, ne, text);
        } else {
            match self.make_ternary_form(c, v, bhm) {
                Ok(text) => {
                    let _ = corrector.replace(ns, ne, text);
                }
                Err(e) => return Fix::Error(e),
            }
        }
        Fix::Corrector(corrector)
    }

    /// `node.each_descendant.any? { |d| contains_comments?(d) }`.
    ///
    /// Each descendant covers the lines from its first up to (excluding)
    /// `find_end_line`: a non-modifier `if` by the `if` rules, a block up
    /// to its `end`, anything else up to its right sibling's line (when
    /// that is a node), else up to its parent's `loc.end` line or, when the
    /// parent has none, its parent's first line. A descendant whose range
    /// reaches its own last line hides nothing its descendants could add,
    /// so the walk only descends where that range stops short (a ternary's
    /// last child, a child followed by a symbol, ...).
    fn has_comments(&self, c: &Cond<'pr>) -> bool {
        let kids = parser_children(&c.node);
        let fallback = match c.end_kw {
            Some(e) if !c.ternary() => self.line(e),
            _ => self.line(c.node.location().start() as usize),
        };
        self.covered(&kids, fallback, false)
    }

    /// Whether a comment lies in the range of one of `kids` (a Parser
    /// node's children, `None` for a non-node or rangeless child) or of
    /// their descendants. `fallback` is the parent's `loc.end` line, or its
    /// first line; `paren` whether that `loc.end` is a `)`.
    fn covered(&self, kids: &[Option<Node<'pr>>], fallback: usize, paren: bool) -> bool {
        for (i, kid) in kids.iter().enumerate() {
            let Some(d) = kid else {
                continue;
            };
            let l = d.location();
            let first = self.line(l.start() as usize);
            let last = self.line(l.end() as usize);
            if is_block(d) {
                if self.comment_in(first, last) {
                    return true;
                }
                continue;
            }
            let if_end = self.if_end_line(d, paren.then_some(fallback));
            let end = match (if_end, kids.get(i + 1)) {
                (Some(e), _) => e,
                (None, Some(Some(sib))) => self.line(sib.location().start() as usize),
                _ => fallback,
            };
            if self.comment_in(first, end) {
                return true;
            }
            if end < last || if_end.is_some() {
                let (end_line, is_paren) = match self.end_loc(d) {
                    Some((e, p)) => (e, p),
                    None => (first, false),
                };
                if self.covered(&parser_children(d), end_line, is_paren) {
                    return true;
                }
            }
        }
        false
    }

    /// `loc.end` of a Parser node (line, and whether it is `)`), as far as
    /// the walk needs it.
    fn end_loc(&self, n: &Node<'pr>) -> Option<(usize, bool)> {
        let l = |loc: Option<Location<'_>>| {
            loc.map(|loc| (self.line(loc.start() as usize), loc.as_slice() == b")"))
        };
        let closing = |open: Option<Location<'_>>, close: Option<Location<'_>>| {
            if open.is_some_and(|o| o.as_slice().starts_with(b"<<")) {
                None
            } else {
                l(close)
            }
        };
        match n {
            Node::CallNode { .. } => {
                let c = n.as_call_node()?;
                l(c.closing_loc().filter(|c| c.as_slice() == b")"))
            }
            Node::ArrayNode { .. } => l(n.as_array_node()?.closing_loc()),
            Node::HashNode { .. } => l(Some(n.as_hash_node()?.closing_loc())),
            Node::ParenthesesNode { .. } => l(Some(n.as_parentheses_node()?.closing_loc())),
            Node::EmbeddedStatementsNode { .. } => {
                l(Some(n.as_embedded_statements_node()?.closing_loc()))
            }
            Node::StringNode { .. } => {
                let s = n.as_string_node()?;
                closing(s.opening_loc(), s.closing_loc())
            }
            Node::InterpolatedStringNode { .. } => {
                let s = n.as_interpolated_string_node()?;
                closing(s.opening_loc(), s.closing_loc())
            }
            Node::XStringNode { .. } => {
                let s = n.as_x_string_node()?;
                closing(Some(s.opening_loc()), Some(s.closing_loc()))
            }
            Node::InterpolatedXStringNode { .. } => {
                let s = n.as_interpolated_x_string_node()?;
                closing(Some(s.opening_loc()), Some(s.closing_loc()))
            }
            Node::SymbolNode { .. } => l(n.as_symbol_node()?.closing_loc()),
            Node::InterpolatedSymbolNode { .. } => {
                l(n.as_interpolated_symbol_node()?.closing_loc())
            }
            Node::RegularExpressionNode { .. } => {
                l(Some(n.as_regular_expression_node()?.closing_loc()))
            }
            Node::InterpolatedRegularExpressionNode { .. } => l(Some(
                n.as_interpolated_regular_expression_node()?.closing_loc(),
            )),
            Node::IfNode { .. } => l(n.as_if_node()?.end_keyword_loc()),
            Node::UnlessNode { .. } => l(n.as_unless_node()?.end_keyword_loc()),
            Node::WhileNode { .. } => l(n.as_while_node()?.end_keyword_loc()),
            Node::UntilNode { .. } => l(n.as_until_node()?.end_keyword_loc()),
            Node::CaseNode { .. } => l(Some(n.as_case_node()?.end_keyword_loc())),
            Node::CaseMatchNode { .. } => l(Some(n.as_case_match_node()?.end_keyword_loc())),
            Node::BeginNode { .. } => l(n.as_begin_node()?.end_keyword_loc()),
            Node::DefNode { .. } => l(n.as_def_node()?.end_keyword_loc()),
            Node::ClassNode { .. } => l(Some(n.as_class_node()?.end_keyword_loc())),
            Node::ModuleNode { .. } => l(Some(n.as_module_node()?.end_keyword_loc())),
            Node::SingletonClassNode { .. } => {
                l(Some(n.as_singleton_class_node()?.end_keyword_loc()))
            }
            Node::ForNode { .. } => l(Some(n.as_for_node()?.end_keyword_loc())),
            Node::SuperNode { .. } => l(n.as_super_node()?.rparen_loc()),
            Node::YieldNode { .. } => l(n.as_yield_node()?.rparen_loc()),
            Node::DefinedNode { .. } => l(n.as_defined_node()?.rparen_loc()),
            _ => None,
        }
    }

    /// `find_end_line` for a non-modifier `if` (`None` for anything else).
    /// `paren_parent` is the parent's `)` line, when it ends with one.
    fn if_end_line(&self, n: &Node<'pr>, paren_parent: Option<usize>) -> Option<usize> {
        let c = Cond::of(n)?;
        if c.modifier {
            return None;
        }
        if let Some(e) = c.else_kw {
            return Some(self.line(e));
        }
        if c.ternary() {
            let e = c.c2.as_ref()?;
            return Some(self.line(e.location().start() as usize));
        }
        // An `elsif` without `else` (the chain's `end` line) only occurs
        // in a chain already walked through its head.
        if c.kw == Kw::If
            && let Some(p) = paren_parent
        {
            return Some(p);
        }
        Some(self.line(n.location().end() as usize))
    }

    /// `make_ternary_form`; `Err` with the `NoMethodError` message upstream
    /// raises.
    fn make_ternary_form(
        &self,
        c: &Cond<'pr>,
        v: &Vals,
        bhm: bool,
    ) -> Result<Vec<u8>, &'static str> {
        let if_call = c.c1.as_ref().and_then(|n| n.as_call_node());
        let binary_operator = bhm && if_call.as_ref().is_some_and(binary_operator);
        let mut out = self.if_source(c, v, bhm, binary_operator)?;
        out.extend_from_slice(b" || ");
        out.extend(self.else_source(c, v, bhm, binary_operator)?);
        if bhm && if_call.as_ref().is_some_and(parenthesized) {
            out.push(b')');
        }
        if self.parent_is_send() {
            out.insert(0, b'(');
            out.push(b')');
        }
        Ok(out)
    }

    /// `if_source`.
    fn if_source(
        &self,
        c: &Cond<'pr>,
        v: &Vals,
        bhm: bool,
        binop: bool,
    ) -> Result<Vec<u8>, &'static str> {
        let Some(n) = &c.c1 else {
            return Err("undefined method `source' for nil");
        };
        let call = n.as_call_node();
        if bhm && call.as_ref().is_some_and(parenthesized) {
            let mut s = self.node_src(n);
            if s.last() == Some(&b')') {
                s.pop();
            }
            return Ok(s);
        }
        if binop && let Some(call) = &call {
            let mut s = call
                .receiver()
                .map(|r| self.node_src(&r))
                .unwrap_or_default();
            s.push(b' ');
            s.extend_from_slice(call.name().as_slice());
            s.extend_from_slice(b" (");
            if let Some(a) = parser_args(call).first() {
                s.extend(self.node_src(a));
            }
            return Ok(s);
        }
        if is_ty(&v.v1, &["true"]) {
            let Some(cond) = c
                .pred
                .as_call_node()
                .filter(|_| method_name(&v.cond).is_some())
            else {
                return Err("undefined method `arguments' for an instance of RuboCop::AST::Node");
            };
            let args = parser_args(&cond);
            if args.is_empty() || parenthesized(&cond) {
                return Ok(self.node_src(&c.pred));
            }
            // `wrap_arguments_with_parens`
            let cl = cond.location();
            let sel_end = cond.message_loc().map_or(cl.start(), |m| m.end()) as usize;
            let mut s = self.src(cl.start() as usize, sel_end);
            s.push(b'(');
            s.extend(self.src(args[0].location().start() as usize, cl.end() as usize));
            s.push(b')');
            return Ok(s);
        }
        Ok(self.node_src(n))
    }

    /// `else_source`.
    fn else_source(
        &self,
        c: &Cond<'pr>,
        v: &Vals,
        bhm: bool,
        binop: bool,
    ) -> Result<Vec<u8>, &'static str> {
        let Some(n) = &c.c2 else {
            return Err("undefined method `parent' for nil");
        };
        if binop {
            let mut s = n
                .as_call_node()
                .and_then(|call| parser_args(&call).first().map(|a| self.node_src(a)))
                .unwrap_or_default();
            s.push(b')');
            return Ok(s);
        }
        if bhm {
            // `else_source_if_has_method`
            let call = n.as_call_node();
            let arg = call
                .as_ref()
                .and_then(|call| parser_args(call).into_iter().next());
            let varg = send_args(&v.v2).first();
            return Ok(match (arg, varg) {
                (Some(a), Some(va)) => self.wrapped_source(&a, va),
                _ => vec![],
            });
        }
        if require_parentheses(n, &v.v2) {
            return Ok(paren(self.node_src(n)));
        }
        if let Some(call) = n.as_call_node()
            && without_argument_parentheses_method(&call, &v.v2)
        {
            let mut s = call.name().as_slice().to_vec();
            s.push(b'(');
            for (i, a) in parser_args(&call).iter().enumerate() {
                if i > 0 {
                    s.extend_from_slice(b", ");
                }
                s.extend(self.node_src(a));
            }
            s.push(b')');
            return Ok(s);
        }
        if branches_have_assignment(&v.v1, &v.v2) {
            // `else_source_if_has_assignment`
            if let (Some(e), Some(ve)) = (write_value(n), asgn_expr(&v.v2)) {
                return Ok(self.wrapped_source(&e, ve));
            }
        }
        Ok(self.node_src(n))
    }

    /// The source of an argument or assigned value, in parentheses or
    /// braces where `||` would bind wrongly.
    fn wrapped_source(&self, n: &Node<'pr>, v: &Val) -> Vec<u8> {
        if require_parentheses(n, v) {
            paren(self.node_src(n))
        } else if is_ty(v, &["hash"]) && n.as_hash_node().is_none() {
            let mut s = b"{ ".to_vec();
            s.extend(self.node_src(n));
            s.extend_from_slice(b" }");
            s
        } else {
            self.node_src(n)
        }
    }

    /// `node.parent&.send_type?` for the node being visited.
    fn parent_is_send(&self) -> bool {
        let n = self.stack.len();
        if n < 2 {
            return false;
        }
        let me = &self.stack[n - 1];
        let parent = &self.stack[n - 2];
        let send = |call: &CallNode<'_>, at: usize| {
            if call.is_safe_navigation() {
                return false;
            }
            // `/(?<a>.)/ =~ x` is a `match_with_lvasgn`.
            if at >= 1
                && let Some(m) = self.stack[at - 1].as_match_write_node()
            {
                return m.call().location().start() != call.location().start();
            }
            true
        };
        // Typed children (`ArgumentsNode`) are visited without entering
        // the stack, so the call is the parent of its arguments too.
        if let Some(call) = parent.as_call_node() {
            let start = me.location().start();
            let is_child = call
                .receiver()
                .is_some_and(|r| r.location().start() == start)
                || call
                    .arguments()
                    .is_some_and(|a| a.arguments().iter().any(|x| x.location().start() == start));
            return is_child && send(&call, n - 2);
        }
        // Parser keeps a `send` for the receiver and index arguments of
        // `a.b += 1`, `a[i] ||= 1`, `a.b, c = ...` and the like (Prism's
        // `Call*Write`, `Index*Write` and `*Target` nodes); the assigned
        // value is not a child of that `send`.
        let start = me.location().start();
        let is = |r: Option<Node<'_>>| r.is_some_and(|r| r.location().start() == start);
        let arg = |a: Option<ruby_prism::ArgumentsNode<'_>>| {
            a.is_some_and(|a| a.arguments().iter().any(|x| x.location().start() == start))
        };
        match parent {
            Node::CallOperatorWriteNode { .. } => {
                let w = parent.as_call_operator_write_node().unwrap();
                !w.is_safe_navigation() && is(w.receiver())
            }
            Node::CallOrWriteNode { .. } => {
                let w = parent.as_call_or_write_node().unwrap();
                !w.is_safe_navigation() && is(w.receiver())
            }
            Node::CallAndWriteNode { .. } => {
                let w = parent.as_call_and_write_node().unwrap();
                !w.is_safe_navigation() && is(w.receiver())
            }
            Node::CallTargetNode { .. } => {
                let w = parent.as_call_target_node().unwrap();
                !w.is_safe_navigation() && is(Some(w.receiver()))
            }
            Node::IndexOperatorWriteNode { .. } => {
                let w = parent.as_index_operator_write_node().unwrap();
                !w.is_safe_navigation() && (is(w.receiver()) || arg(w.arguments()))
            }
            Node::IndexOrWriteNode { .. } => {
                let w = parent.as_index_or_write_node().unwrap();
                !w.is_safe_navigation() && (is(w.receiver()) || arg(w.arguments()))
            }
            Node::IndexAndWriteNode { .. } => {
                let w = parent.as_index_and_write_node().unwrap();
                !w.is_safe_navigation() && (is(w.receiver()) || arg(w.arguments()))
            }
            Node::IndexTargetNode { .. } => {
                let w = parent.as_index_target_node().unwrap();
                !w.is_safe_navigation() && (is(Some(w.receiver())) || arg(w.arguments()))
            }
            _ => false,
        }
    }
}

/// A Parser block (`block`, `numblock`, `itblock`, a lambda's).
fn is_block(n: &Node<'_>) -> bool {
    match n {
        Node::CallNode { .. } => n
            .as_call_node()
            .is_some_and(|c| c.block().is_some_and(|b| b.as_block_node().is_some())),
        Node::SuperNode { .. } => n
            .as_super_node()
            .is_some_and(|c| c.block().is_some_and(|b| b.as_block_node().is_some())),
        Node::ForwardingSuperNode { .. } => n
            .as_forwarding_super_node()
            .is_some_and(|c| c.block().is_some()),
        Node::LambdaNode { .. } => true,
        _ => false,
    }
}

/// The Prism nodes entered directly below a node (typed children such as
/// `ArgumentsNode` or `StatementsNode` are flattened).
struct Kids<'pr> {
    depth: usize,
    out: Vec<Option<Node<'pr>>>,
}

impl<'pr> Visit<'pr> for Kids<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(Some(node));
        }
        self.depth += 1;
    }

    fn visit_branch_node_leave(&mut self) {
        self.depth -= 1;
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(Some(node));
        }
        self.depth += 1;
    }

    fn visit_leaf_node_leave(&mut self) {
        self.depth -= 1;
    }
}

fn list<'pr>(l: ruby_prism::NodeList<'pr>) -> Vec<Option<Node<'pr>>> {
    l.iter().map(Some).collect()
}

/// The children of the Parser node for `n` (`None` for a symbol, `nil` or
/// other non-node child), for the shapes whose sibling order matters to
/// `find_end_line`; others get Prism's children in source order.
fn parser_children<'pr>(n: &Node<'pr>) -> Vec<Option<Node<'pr>>> {
    match n {
        Node::IfNode { .. } | Node::UnlessNode { .. } => {
            if let Some(c) = Cond::of(n) {
                return vec![Some(c.pred), c.c1, c.c2];
            }
        }
        Node::StatementsNode { .. } => {
            if let Some(s) = n.as_statements_node() {
                return list(s.body());
            }
        }
        Node::ParenthesesNode { .. } => {
            if let Some(p) = n.as_parentheses_node() {
                return match p.body() {
                    Some(b) => match b.as_statements_node() {
                        Some(s) => list(s.body()),
                        None => vec![Some(b)],
                    },
                    None => vec![],
                };
            }
        }
        Node::CallNode { .. } => {
            if let Some(c) = n.as_call_node()
                && !is_block(n)
            {
                let mut v = vec![c.receiver(), None];
                v.extend(parser_args(&c).into_iter().map(Some));
                return v;
            }
        }
        Node::LocalVariableWriteNode { .. } => {
            if let Some(w) = n.as_local_variable_write_node() {
                return vec![None, Some(w.value())];
            }
        }
        Node::InstanceVariableWriteNode { .. } => {
            if let Some(w) = n.as_instance_variable_write_node() {
                return vec![None, Some(w.value())];
            }
        }
        Node::ClassVariableWriteNode { .. } => {
            if let Some(w) = n.as_class_variable_write_node() {
                return vec![None, Some(w.value())];
            }
        }
        Node::GlobalVariableWriteNode { .. } => {
            if let Some(w) = n.as_global_variable_write_node() {
                return vec![None, Some(w.value())];
            }
        }
        Node::ConstantWriteNode { .. } => {
            if let Some(w) = n.as_constant_write_node() {
                return vec![None, None, Some(w.value())];
            }
        }
        Node::ConstantPathWriteNode { .. } => {
            if let Some(w) = n.as_constant_path_write_node() {
                return vec![w.target().parent(), None, Some(w.value())];
            }
        }
        _ => {}
    }
    let mut k = Kids {
        depth: 0,
        out: vec![],
    };
    k.visit(n);
    k.out
}

fn paren(s: Vec<u8>) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len() + 2);
    out.push(b'(');
    out.extend(s);
    out.push(b')');
    out
}

/// A call's Parser arguments: its arguments, then a `&blk` block pass.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    super::util::parser_args(call.arguments(), call.block())
}

/// `parenthesized?` (`loc.end` is `)`).
fn parenthesized(call: &CallNode<'_>) -> bool {
    call.closing_loc().is_some_and(|l| l.as_slice() == b")")
}

/// `binary_operator?`: `binary_operation? && !dot?`.
fn binary_operator(call: &CallNode<'_>) -> bool {
    let Some(sel) = call.message_loc() else {
        return false;
    };
    OPERATOR_METHODS.contains(&call.name().as_slice())
        && call.location().start() != sel.start()
        && call
            .call_operator_loc()
            .is_none_or(|d| d.as_slice() != b".")
}

/// The value of a variable or constant write.
fn write_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(w) = n.as_local_variable_write_node() {
        return Some(w.value());
    }
    if let Some(w) = n.as_instance_variable_write_node() {
        return Some(w.value());
    }
    if let Some(w) = n.as_class_variable_write_node() {
        return Some(w.value());
    }
    if let Some(w) = n.as_global_variable_write_node() {
        return Some(w.value());
    }
    if let Some(w) = n.as_constant_write_node() {
        return Some(w.value());
    }
    n.as_constant_path_write_node().map(|w| w.value())
}

/// `require_parentheses?`.
fn require_parentheses(n: &Node<'_>, v: &Val) -> bool {
    // `basic_conditional? && modifier_form?`
    if is_ty(v, &["if"]) {
        if let Some(i) = n.as_if_node() {
            if i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
                && i.end_keyword_loc().is_none()
            {
                return true;
            }
        } else if let Some(u) = n.as_unless_node()
            && u.end_keyword_loc().is_none()
        {
            return true;
        }
    }
    if is_ty(v, &["while"])
        && n.as_while_node()
            .is_some_and(|w| w.end_keyword_loc().is_none())
    {
        return true;
    }
    if is_ty(v, &["until"])
        && n.as_until_node()
            .is_some_and(|w| w.end_keyword_loc().is_none())
    {
        return true;
    }
    if is_ty(v, &["irange", "erange", "rescue"]) {
        return true;
    }
    // `semantic_operator?`
    let op = n
        .as_and_node()
        .map(|a| a.operator_loc())
        .or_else(|| n.as_or_node().map(|o| o.operator_loc()));
    if is_ty(v, &["and", "or"]) && op.is_some_and(|o| matches!(o.as_slice(), b"and" | b"or")) {
        return true;
    }
    low_precedence_keyword(n, v)
}

/// `low_precedence_keyword?`: `not foo`, `return foo`, `yield foo`, ...
fn low_precedence_keyword(n: &Node<'_>, v: &Val) -> bool {
    if is_ty(v, &["send"]) {
        // `prefix_not?`
        return n.as_call_node().is_some_and(|c| {
            c.receiver().is_some()
                && c.name().as_slice() == b"!"
                && c.message_loc().is_some_and(|m| m.as_slice() == b"not")
        });
    }
    let Some(p) = pnode(v) else {
        return false;
    };
    match p.ty {
        // `WrappedArguments`; `loc.end` is always nil.
        "return" | "next" | "break" => match p.children.as_slice() {
            [] => false,
            [only] if is_ty(only, &["begin"]) => {
                pnode(only).is_some_and(|b| !b.children.is_empty())
            }
            _ => true,
        },
        "yield" => {
            !p.children.is_empty() && n.as_yield_node().is_some_and(|y| y.rparen_loc().is_none())
        }
        "super" => {
            !p.children.is_empty() && n.as_super_node().is_some_and(|s| s.rparen_loc().is_none())
        }
        _ => false,
    }
}

/// `without_argument_parentheses_method?`.
fn without_argument_parentheses_method(call: &CallNode<'_>, v: &Val) -> bool {
    let name = call.name().as_slice();
    is_ty(v, &["send"])
        && !send_args(v).is_empty()
        && !parenthesized(call)
        && !OPERATOR_METHODS.contains(&name)
        && !(name.ends_with(b"=") && !COMPARISON_OPERATORS.contains(&name))
}
