//! `Style/RedundantParentheses`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `begin` node with
//! parentheses, filters it through a long list of checks on the node, its
//! first child, its Parser parent and a few ancestors, and keeps the
//! candidates as pending offenses. At the end of the investigation each
//! candidate's exact correction (`ParenthesesCorrector`) is verified by
//! reparsing (`ReparsedEquivalence`, with this cop's
//! `normalize_reparsed_ast`): only corrections that leave the AST unchanged
//! become offenses.
//!
//! Parser shapes this relies on:
//!
//! * A parenthesized `begin` is a Prism `ParenthesesNode` (except a `def
//!   (expr).meth` receiver, which Parser keeps bare) or the parentheses of
//!   a `PinnedExpressionNode` (`^(expr)` is `(pin (begin expr))`). Its
//!   children are the parentheses' statements (a pattern's parentheses hold
//!   the pattern directly).
//! * The Parser parent is reconstructed from the Prism ancestors: a
//!   `StatementsNode` with one statement and `ArgumentsNode`/`ElseNode` are
//!   transparent, one with more is a `begin` (the parentheses' or
//!   interpolation's own, or `kwbegin`'s children); a call with a literal
//!   block is the `send` child of a `block`; `begin`/`rescue`/`ensure` bodies
//!   hang below synthetic `rescue`/`ensure` nodes; `a rescue b` is
//!   `(rescue a (resbody nil nil b) nil)`; `x.y += z` is an `op_asgn` around
//!   a bare `send`.
//! * `it` is an `lvar` from Ruby 3.4 under Prism and a `send` otherwise;
//!   `_1` is a `send` before Ruby 2.7.
//! * Under parser_whitequark a spaced sign folds into the numeric literal
//!   below any postfix calls (`- 1` is `(int -1)`, `- 1.abs` is `(send
//!   (int -1) :abs)`), where Prism has a `-@`/`+@` CallNode around the
//!   operand (`util::signed_numeric_operand`): `(- 1)` holds a literal and
//!   `(- 1.abs)` a method call, not a unary operation.
//!
//! The reparse is emulated with Prism: the corrected scope (the innermost
//! `def`/`class`/`module`/`sclass` containing the parentheses, else the
//! whole file) is parsed again with the target Ruby's syntax and compared,
//! as a tree of node kinds and their own source text (whitespace and
//! comments left out), with the original. Parentheses and statement lists
//! are normalized as `normalize_reparsed_ast` normalizes Parser's `begin`
//! (single statements collapse, nested sequences splice) and same-operator
//! `&&`/`||` chains are rotated to the left.

use super::style_method_call_without_args_parentheses::reparsed_equivalence::Parser;
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, Visit};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/RedundantParentheses";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantParentheses),
    notes: "Verified 2026-12-05: 0 diffs (offenses, -a, -A) on spec corpus, repos, spec suite, \
            Ruby 2.5/2.7/3.3/3.4 x whitequark/prism, Ternary/ParenthesesAroundCondition configs, \
            Latin-1/Shift_JIS/CRLF/binary (scope fragments forced to UTF-8); `children.one?` \
            counts non-nil children; reparse emulates whitequark's `- 1` fold; `(Proc.new)` \
            raises NoMethodError as upstream does",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantParentheses;

struct Configured {
    /// `ternary_parentheses_required?`.
    ternary_required: bool,
    /// `allow_in_multiline_conditions?`.
    multiline_ok: bool,
    ruby: f64,
    /// `it` is an `lvar` (Prism from Ruby 3.4); Parser keeps it a `send`.
    it_lvar: bool,
    parser: Parser,
    safe: bool,
}

impl super::NativeCop for RedundantParentheses {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let tern = config.for_cop_owned("Style/TernaryParentheses");
        // `config.fetch('Enabled')` raises without the key (left to upstream).
        let Some(enabled) = tern.get("Enabled") else {
            return Err("Style/TernaryParentheses has no Enabled".into());
        };
        let style = tern.get("EnforcedStyle").and_then(|v| v.as_str());
        let ternary_required = enabled.truthy()
            && matches!(
                style,
                Some("require_parentheses") | Some("require_parentheses_when_complex")
            );
        // `config.for_enabled_cop('Style/ParenthesesAroundCondition')`.
        let pac = config.for_cop_owned("Style/ParenthesesAroundCondition");
        let multiline_ok = pac.get("Enabled").is_some_and(|v| v.truthy())
            && pac
                .get("AllowInMultilineConditions")
                .is_some_and(|v| v.truthy());
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            ternary_required,
            multiline_ok,
            ruby: config.target_ruby_version(),
            it_lvar: config.target_ruby_version() >= 3.4
                && config.parser_engine() != "parser_whitequark",
            parser: Parser::for_config(config),
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `Buffer#source` (UTF-8, LF) and the raw offset of each of its bytes.
struct Buf {
    bytes: Vec<u8>,
    map: Option<Vec<u32>>,
}

impl Buf {
    fn new(source: &crate::source::SourceFile) -> Buf {
        match source.buffer_source() {
            Some((bytes, map)) => Buf {
                bytes,
                map: Some(map),
            },
            None => Buf {
                bytes: source.raw.clone(),
                map: None,
            },
        }
    }

    /// The buffer offset of a raw offset.
    fn pos(&self, raw: usize) -> usize {
        match &self.map {
            None => raw,
            Some(m) => m.partition_point(|&r| (r as usize) < raw),
        }
    }

    /// The raw offset of a buffer offset.
    fn raw(&self, pos: usize) -> usize {
        match &self.map {
            None => pos,
            Some(m) => m[pos.min(m.len() - 1)] as usize,
        }
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let buf = Buf::new(file.source);
        let mut finder = Finder {
            cfg: self,
            src: &file.source.raw,
            idx: file.source.line_index(),
            buf: &buf,
            stack: vec![],
            pending: vec![],
            keys: HashMap::new(),
            errors: vec![],
            hooks: vec![],
        };
        finder.visit(&file.parse.node());
        let idx = file.source.line_index();
        for begin in &finder.errors {
            let (line, column) = idx.line_col(*begin);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `braces?' for an instance of RuboCop::AST::SendNode"
                    .into(),
            });
        }
        let pending = finder.pending;
        if pending.is_empty() {
            return vec![];
        }
        let items: Vec<reparse::Item> = pending
            .iter()
            .enumerate()
            .map(|(i, p)| reparse::Item {
                id: i,
                fix: p.fix.clone(),
                scope: p.scope,
            })
            .collect();
        let verified = reparse::verified_by_reparse(file.source, &buf, self.parser, &items);
        let mut out = vec![];
        for id in verified {
            let p = &pending[id];
            let mut c = Corrector::new(file.source.raw.len());
            let ok = correct(&mut c, &p.fix, &buf.bytes, &|b| buf.raw(b)).is_ok();
            let mut o = Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: format!("Don't use parentheses around {}.", p.msg),
                begin: p.begin,
                end: p.end,
                correctable: true,
                ..Default::default()
            };
            if ok {
                o.edits = c
                    .as_replacements()
                    .into_iter()
                    .map(|(begin, end, replacement)| Edit {
                        begin,
                        end,
                        replacement,
                        replacement_json: None,
                    })
                    .collect();
                o.corrector = Some(c);
            }
            o.correction_safe = self.safe;
            out.push(o);
        }
        out
    }
}

// ---------------------------------------------------------------------------
// The correction (`ParenthesesCorrector.correct`), in buffer offsets.

/// What `ParenthesesCorrector.correct` reads of a `begin` node, as offsets
/// into [`Buf::bytes`].
#[derive(Clone, Debug)]
struct Fix {
    open: (usize, usize),
    close: (usize, usize),
    /// The end of the last child's source range.
    last_end: Option<usize>,
    /// The last child's range when it is a heredoc literal (`heredoc?`).
    last_heredoc: Option<(usize, usize)>,
    /// `heredoc_body_before_close_paren?`.
    heredoc_before_close: bool,
    /// `ternary_condition? && next_char_is_question_mark?`.
    question_adjacent: bool,
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// `RangeHelp#final_pos`.
fn final_pos(s: &[u8], pos: usize, left: bool, cont: bool, nl: bool, ws: bool) -> usize {
    let at = |p: usize| -> Option<u8> {
        if left {
            if p == 0 { None } else { s.get(p - 1).copied() }
        } else {
            s.get(p).copied()
        }
    };
    let step = |p: usize| if left { p - 1 } else { p + 1 };
    let mut p = pos;
    while let Some(b) = at(p)
        && (b == b' ' || b == b'\t')
    {
        p = step(p);
    }
    if cont {
        loop {
            let hit = if left {
                p >= 2 && &s[p - 2..p] == b"\\\n"
            } else {
                s.get(p..p + 2) == Some(b"\\\n")
            };
            if !hit {
                break;
            }
            p = if left { p - 2 } else { p + 2 };
        }
    }
    if nl {
        while at(p) == Some(b'\n') {
            p = step(p);
        }
    }
    if ws {
        while let Some(b) = at(p)
            && is_space(b)
        {
            p = step(p);
        }
    }
    p
}

fn line_start(s: &[u8], pos: usize) -> usize {
    s[..pos]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1)
}

fn line_end(s: &[u8], pos: usize) -> usize {
    s[pos..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(s.len(), |i| pos + i)
}

/// `text_after_close_paren`: the rest of the `)` line, `lstrip`ped.
fn text_after(s: &[u8], close_end: usize) -> &[u8] {
    let rest = &s[close_end..line_end(s, close_end)];
    let skip = rest
        .iter()
        .position(|&b| !(is_space(b) || b == 0))
        .unwrap_or(rest.len());
    &rest[skip..]
}

/// `ParenthesesCorrector.correct`, with `m` mapping buffer offsets to the
/// corrector's.
fn correct(
    c: &mut Corrector,
    f: &Fix,
    s: &[u8],
    m: &dyn Fn(usize) -> usize,
) -> Result<(), crate::corrector::CorrectorError> {
    let e = final_pos(s, f.open.1, false, false, true, true);
    c.remove(m(f.open.0), m(e))?;
    // remove_close_paren
    let after = text_after(s, f.close.1);
    if f.heredoc_before_close && (after.starts_with(b".") || after.starts_with(b"&.")) {
        let b = final_pos(s, f.close.0, true, false, true, false);
        c.replace(m(b), m(f.close.1), "\n")?;
    } else {
        let comment_above = match f.last_end {
            Some(le) if le < f.close.0 => {
                let between = &s[le..f.close.0];
                let hash = between.iter().position(|&b| b == b'#');
                hash.is_some_and(|h| between[h..].contains(&b'\n'))
                    && !after.is_empty()
                    && !after.starts_with(b"#")
            }
            _ => false,
        };
        let b = final_pos(s, f.close.0, true, false, !comment_above, false);
        c.remove(m(b), m(f.close.1))?;
    }
    // handle_orphaned_comma
    let ls = line_start(s, f.close.0);
    let line = &s[ls..line_end(s, ls)];
    if starts_with_paren_comma(line) {
        let b = final_pos(s, f.close.0, true, true, true, true);
        let mut e = f.close.1;
        if f.last_heredoc.is_some() {
            e += comma_match_size(line);
        }
        c.remove(m(b), m(e))?;
        if let Some((hb, he)) = f.last_heredoc {
            c.insert_after(m(hb), m(he), ",")?;
        }
    }
    if f.question_adjacent {
        c.insert_after(m(f.close.0), m(f.close.1), " ")?;
    }
    Ok(())
}

fn line_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | 0x0b | 0x0c | b'\r')
}

/// `line.start_with?(/\s*\)\s*,/)`.
fn starts_with_paren_comma(line: &[u8]) -> bool {
    let mut i = 0;
    while i < line.len() && line_space(line[i]) {
        i += 1;
    }
    if line.get(i) != Some(&b')') {
        return false;
    }
    i += 1;
    while i < line.len() && line_space(line[i]) {
        i += 1;
    }
    line.get(i) == Some(&b',')
}

/// The size of the first match of `/(?<=\))\s*,/` in `line`.
fn comma_match_size(line: &[u8]) -> usize {
    for i in 1..=line.len() {
        if line[i - 1] != b')' {
            continue;
        }
        let mut j = i;
        while j < line.len() && line_space(line[j]) {
            j += 1;
        }
        if line.get(j) == Some(&b',') {
            return j + 1 - i;
        }
    }
    0
}

// ---------------------------------------------------------------------------
// The Parser view of the ancestors

fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the
    // parse result's lifetime, and has no `Drop` impl; a bitwise copy is
    // just another handle to the same node.
    unsafe { std::ptr::read(n) }
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    range(a) == range(b) && std::mem::discriminant(a) == std::mem::discriminant(b)
}

/// Parser node types of the ancestors that the cop distinguishes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PK {
    /// A `begin`: parentheses or a statement sequence.
    Begin,
    /// The `begin` of an interpolation (`#{}`).
    Interp,
    KwBegin,
    Send,
    Csend,
    Super,
    Yield,
    Return,
    Break,
    Next,
    If,
    While,
    Until,
    WhilePost,
    UntilPost,
    Case,
    CaseMatch,
    When,
    And,
    Or,
    Def,
    Defs,
    Block,
    Asgn,
    Range,
    Resbody,
    Rescue,
    Ensure,
    Pin,
    MatchWithLvasgn,
    Dstr,
    Splat,
    Kwsplat,
    Array,
    Pair,
    Class,
    Module,
    For,
    Defined,
    Postexe,
    Other,
}

/// How to find a Parser node's parent.
#[derive(Clone, Copy, Debug)]
enum Up {
    /// The parent of the Parser node standing at `stack[i]`.
    Of(usize),
    /// The synthetic `rescue` of the `BeginNode` at `stack[i]`.
    Rescue(usize),
    Ensure(usize),
    KwBegin(usize),
    /// The `block` of the call at `stack[i]`.
    Block(usize),
    /// The assignment at `stack[i]` around its bare `send`.
    OpAsgn(usize),
    /// The `resbody` of the `RescueNode` at `stack[i]`.
    Resbody(usize),
    /// The `rescue` of the `RescueModifierNode` at `stack[i]`.
    RescueMod(usize),
    /// The `pin` of the `PinnedExpressionNode` at `stack[i]`.
    Pin(usize),
}

/// A Parser parent, as far as the cop asks about it.
struct PNode<'pr> {
    kind: PK,
    children: usize,
    up: Up,
    /// The stack index of the Prism node that is this `begin` (parentheses
    /// or a pin's).
    begin_at: Option<usize>,
    range: (usize, usize),
    recv: Option<Node<'pr>>,
    x_is_recv: bool,
    nargs: usize,
    first_arg_paren: bool,
    parenthesized: bool,
    operator: bool,
    cond: Option<Node<'pr>>,
    x_is_cond: bool,
    /// The `?` of a ternary.
    question: Option<usize>,
    semantic: bool,
    endless: bool,
    prefix_not: bool,
}

impl<'pr> PNode<'pr> {
    fn new(kind: PK, children: usize, up: Up) -> PNode<'pr> {
        PNode {
            kind,
            children,
            up,
            begin_at: None,
            range: (0, 0),
            recv: None,
            x_is_recv: false,
            nargs: 0,
            first_arg_paren: false,
            parenthesized: false,
            operator: false,
            cond: None,
            x_is_cond: false,
            question: None,
            semantic: false,
            endless: false,
            prefix_not: false,
        }
    }

    /// `Node#keyword?`.
    fn keyword(&self) -> bool {
        use PK::*;
        match self.kind {
            If | While | Until | Case | Def | Defs | Class | Module | Defined | KwBegin
            | Ensure | For | Next | Return | Break | Rescue | Super | Yield | When | Postexe => {
                true
            }
            And | Or => self.semantic,
            Send => self.prefix_not,
            _ => false,
        }
    }

    fn is_call(&self) -> bool {
        matches!(self.kind, PK::Send | PK::Csend)
    }

    fn ternary(&self) -> bool {
        self.kind == PK::If && self.question.is_some()
    }
}

fn call_args<'pr>(c: &ruby_prism::CallNode<'pr>) -> Vec<Node<'pr>> {
    super::util::parser_args(c.arguments(), c.block())
}

fn literal_block<'pr>(n: &Node<'pr>) -> Option<ruby_prism::BlockNode<'pr>> {
    if let Some(c) = n.as_call_node() {
        return c.block().and_then(|b| b.as_block_node());
    }
    if let Some(s) = n.as_super_node() {
        return s.block().and_then(|b| b.as_block_node());
    }
    if let Some(s) = n.as_forwarding_super_node() {
        return s.block();
    }
    None
}

fn is_paren(n: &Node<'_>) -> bool {
    n.as_parentheses_node().is_some()
}

fn loc_is(l: Option<ruby_prism::Location<'_>>, s: &[u8]) -> bool {
    l.is_some_and(|l| l.as_slice() == s)
}

// ---------------------------------------------------------------------------
// Finding the candidates

struct Pending {
    begin: usize,
    end: usize,
    msg: &'static str,
    fix: Fix,
    scope: Option<(usize, usize)>,
}

/// A Parser `begin` with parentheses.
struct BeginX<'pr> {
    idx: usize,
    start: usize,
    end: usize,
    open: (usize, usize),
    close: (usize, usize),
    children: Vec<Node<'pr>>,
    parent: Option<PNode<'pr>>,
}

struct Finder<'a, 'pr> {
    cfg: &'a Configured,
    src: &'a [u8],
    idx: &'a crate::source::LineIndex,
    buf: &'a Buf,
    /// The Prism ancestors of the node being visited, itself included.
    stack: Vec<Node<'pr>>,
    pending: Vec<Pending>,
    keys: HashMap<(usize, usize), usize>,
    /// Starts of the `begin` nodes whose `on_begin` raised.
    errors: Vec<usize>,
    /// Whether each open enter hook pushed onto `stack`.
    hooks: Vec<bool>,
}

const MSG_KEYWORD: &str = "a keyword";
const MSG_BLOCK_BODY: &str = "block body";

enum Lp {
    No,
    /// `lambda_or_proc? && (braces? || lambda_literal?)`.
    Yes(bool),
    /// `(Proc.new)`: `braces?` on a `send` raises.
    Raises,
}

impl<'a, 'pr> Finder<'a, 'pr> {
    // --- Parser parents -------------------------------------------------

    fn resolve(&self, up: Up) -> Option<PNode<'pr>> {
        match up {
            Up::Of(j) => self.parent_of(j),
            Up::Rescue(b) => {
                let bn = self.stack[b].as_begin_node()?;
                let mut n = 2;
                let mut r = bn.rescue_clause();
                while let Some(rc) = r {
                    n += 1;
                    r = rc.subsequent();
                }
                let up = if bn.ensure_clause().is_some() {
                    Up::Ensure(b)
                } else if bn.begin_keyword_loc().is_some() {
                    Up::KwBegin(b)
                } else {
                    Up::Of(b)
                };
                Some(PNode::new(PK::Rescue, n, up))
            }
            Up::Ensure(b) => {
                let bn = self.stack[b].as_begin_node()?;
                let up = if bn.begin_keyword_loc().is_some() {
                    Up::KwBegin(b)
                } else {
                    Up::Of(b)
                };
                let n = usize::from(bn.statements().is_some() || bn.rescue_clause().is_some())
                    + usize::from(bn.ensure_clause().is_some_and(|e| e.statements().is_some()));
                Some(PNode::new(PK::Ensure, n, up))
            }
            Up::KwBegin(b) => Some(PNode::new(PK::KwBegin, 1, Up::Of(b))),
            Up::Block(c) => Some(PNode::new(PK::Block, 3, Up::Of(c))),
            Up::OpAsgn(c) => Some(PNode::new(PK::Asgn, 3, Up::Of(c))),
            Up::Resbody(r) => {
                let mut b = r;
                while b > 0 && self.stack[b].as_rescue_node().is_some() {
                    b -= 1;
                }
                Some(PNode::new(PK::Resbody, 3, Up::Rescue(b)))
            }
            Up::RescueMod(m) => Some(PNode::new(PK::Rescue, 3, Up::Of(m))),
            Up::Pin(p) => Some(PNode::new(PK::Pin, 1, Up::Of(p))),
        }
    }

    /// The Parser parent of the Parser node standing where `stack[j]` is.
    fn parent_of(&self, j: usize) -> Option<PNode<'pr>> {
        if j == 0 {
            return None;
        }
        let child = &self.stack[j];
        let p = &self.stack[j - 1];
        let pi = j - 1;
        if p.as_program_node().is_some() {
            return None;
        }
        if let Some(s) = p.as_statements_node() {
            let n = s.body().len();
            if n < 2 {
                return self.parent_of(pi);
            }
            if pi >= 1 {
                let g = &self.stack[pi - 1];
                if g.as_parentheses_node().is_some() {
                    let mut pn = PNode::new(PK::Begin, n, Up::Of(pi - 1));
                    pn.begin_at = Some(pi - 1);
                    return Some(pn);
                }
                if g.as_embedded_statements_node().is_some() {
                    return Some(PNode::new(PK::Interp, n, Up::Of(pi - 1)));
                }
                if let Some(b) = g.as_begin_node()
                    && b.begin_keyword_loc().is_some()
                    && b.rescue_clause().is_none()
                    && b.ensure_clause().is_none()
                {
                    return Some(PNode::new(PK::KwBegin, n, Up::Of(pi - 1)));
                }
            }
            return Some(PNode::new(PK::Begin, n, Up::Of(pi)));
        }
        if let Some(par) = p.as_parentheses_node() {
            if pi >= 1
                && let Some(d) = self.stack[pi - 1].as_def_node()
                && d.receiver().is_some_and(|r| same(&r, p))
            {
                return self.parent_of(pi);
            }
            let n = match par.body() {
                None => 0,
                Some(b) => b.as_statements_node().map_or(1, |s| s.body().len()),
            };
            let mut pn = PNode::new(PK::Begin, n, Up::Of(pi));
            pn.begin_at = Some(pi);
            return Some(pn);
        }
        if let Some(e) = p.as_embedded_statements_node() {
            let n = e.statements().map_or(0, |s| s.body().len());
            return Some(PNode::new(PK::Interp, n, Up::Of(pi)));
        }
        if let Some(b) = p.as_begin_node() {
            if b.rescue_clause().is_some() {
                return self.resolve(Up::Rescue(pi));
            }
            if b.ensure_clause().is_some() {
                return self.resolve(Up::Ensure(pi));
            }
            if b.begin_keyword_loc().is_some() {
                return Some(PNode::new(PK::KwBegin, 1, Up::Of(pi)));
            }
            return self.parent_of(pi);
        }
        if p.as_else_node().is_some() {
            if pi == 0 {
                return None;
            }
            let o = &self.stack[pi - 1];
            if o.as_begin_node().is_some() {
                return self.resolve(Up::Rescue(pi - 1));
            }
            return self.node_parent(pi - 1, None);
        }
        if let Some(r) = p.as_rescue_node() {
            // The body and the `=> target` (`lvasgn`, `casgn`, `send :x=`,
            // ...) are children of the `resbody` itself, so parentheses in
            // the target (`rescue => (foo)::Err`) match `^^resbody`.
            if r.statements().is_some_and(|s| same(&s.as_node(), child))
                || r.reference().is_some_and(|x| same(&x, child))
            {
                return self.resolve(Up::Resbody(pi));
            }
            return Some(PNode::new(PK::Array, r.exceptions().len(), Up::Resbody(pi)));
        }
        if p.as_ensure_node().is_some() {
            return self.resolve(Up::Ensure(pi.saturating_sub(1)));
        }
        if p.as_arguments_node().is_some() {
            return self.parent_of(pi);
        }
        self.node_parent(pi, Some(child))
    }

    /// The Parser node for the Prism node at `stack[pi]`, as the parent of
    /// `child`.
    fn node_parent(&self, pi: usize, child: Option<&Node<'pr>>) -> Option<PNode<'pr>> {
        let p = &self.stack[pi];
        let is = |n: Option<Node<'pr>>| match (n, child) {
            (Some(n), Some(c)) => same(&n, c),
            _ => false,
        };
        let mut pn = PNode::new(PK::Other, 2, Up::Of(pi));
        pn.range = range(p);
        if let Some(c) = p.as_call_node() {
            if pi >= 1 && self.stack[pi - 1].as_match_write_node().is_some() {
                return Some(PNode::new(PK::MatchWithLvasgn, 2, Up::Of(pi - 1)));
            }
            let args = call_args(&c);
            pn.kind = if c.is_safe_navigation() {
                PK::Csend
            } else {
                PK::Send
            };
            pn.x_is_recv = is(c.receiver());
            pn.recv = c.receiver();
            pn.nargs = args.len();
            pn.children = 2 + args.len();
            pn.first_arg_paren = args.first().is_some_and(is_paren);
            pn.parenthesized = loc_is(c.closing_loc(), b")");
            pn.operator = super::util::operator_method(c.name().as_slice());
            pn.prefix_not = c.name().as_slice() == b"!" && loc_is(c.message_loc(), b"not");
            if c.block().is_some_and(|b| b.as_block_node().is_some()) {
                pn.up = Up::Block(pi);
            }
            return Some(pn);
        }
        if p.as_block_node().is_some() {
            return Some(PNode::new(PK::Block, 3, Up::Of(pi.saturating_sub(1))));
        }
        if p.as_lambda_node().is_some() {
            pn.kind = PK::Block;
            pn.children = 3;
            return Some(pn);
        }
        if let Some(s) = p.as_super_node() {
            let mut n = s.arguments().map_or(0, |a| a.arguments().len());
            let blk = s.block();
            if blk
                .as_ref()
                .is_some_and(|b| b.as_block_argument_node().is_some())
            {
                n += 1;
            }
            let first = s.arguments().and_then(|a| a.arguments().first());
            pn.kind = PK::Super;
            pn.nargs = n;
            pn.children = n;
            pn.first_arg_paren = match first {
                Some(f) => is_paren(&f),
                None => false,
            };
            pn.parenthesized = loc_is(s.rparen_loc(), b")");
            if blk.is_some_and(|b| b.as_block_node().is_some()) {
                pn.up = Up::Block(pi);
            }
            return Some(pn);
        }
        if let Some(y) = p.as_yield_node() {
            let args: Vec<Node<'pr>> = y
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            pn.kind = PK::Yield;
            pn.nargs = args.len();
            pn.children = args.len();
            pn.first_arg_paren = args.first().is_some_and(is_paren);
            pn.parenthesized = loc_is(y.rparen_loc(), b")");
            return Some(pn);
        }
        macro_rules! jump {
            ($as:ident, $kind:ident) => {
                if let Some(r) = p.$as() {
                    pn.kind = PK::$kind;
                    pn.children = r.arguments().map_or(0, |a| a.arguments().len());
                    return Some(pn);
                }
            };
        }
        jump!(as_return_node, Return);
        jump!(as_break_node, Break);
        jump!(as_next_node, Next);
        if p.as_defined_node().is_some() {
            pn.kind = PK::Defined;
            pn.children = 1;
            return Some(pn);
        }
        if let Some(a) = p.as_and_node() {
            pn.kind = PK::And;
            pn.semantic = a.operator_loc().as_slice() == b"and";
            return Some(pn);
        }
        if let Some(o) = p.as_or_node() {
            pn.kind = PK::Or;
            pn.semantic = o.operator_loc().as_slice() == b"or";
            return Some(pn);
        }
        if let Some(i) = p.as_if_node() {
            pn.kind = PK::If;
            // `children.one?` counts the non-nil children: an empty branch
            // is `nil`.
            pn.children =
                1 + usize::from(i.statements().is_some())
                    + usize::from(i.subsequent().is_some_and(|e| {
                        e.as_else_node().is_none_or(|e| e.statements().is_some())
                    }));
            pn.x_is_cond = is(Some(i.predicate()));
            pn.cond = Some(i.predicate());
            if i.if_keyword_loc().is_none()
                && let Some(q) = i.then_keyword_loc()
                && q.as_slice() == b"?"
            {
                pn.question = Some(q.start() as usize);
            }
            return Some(pn);
        }
        if let Some(u) = p.as_unless_node() {
            pn.kind = PK::If;
            pn.children = 1
                + usize::from(u.statements().is_some())
                + usize::from(u.else_clause().is_some_and(|e| e.statements().is_some()));
            pn.x_is_cond = is(Some(u.predicate()));
            pn.cond = Some(u.predicate());
            return Some(pn);
        }
        if let Some(w) = p.as_while_node() {
            pn.kind = if w.is_begin_modifier() {
                PK::WhilePost
            } else {
                PK::While
            };
            pn.children = 1 + usize::from(w.statements().is_some());
            pn.x_is_cond = is(Some(w.predicate()));
            pn.cond = Some(w.predicate());
            return Some(pn);
        }
        if let Some(w) = p.as_until_node() {
            pn.kind = if w.is_begin_modifier() {
                PK::UntilPost
            } else {
                PK::Until
            };
            pn.children = 1 + usize::from(w.statements().is_some());
            pn.x_is_cond = is(Some(w.predicate()));
            pn.cond = Some(w.predicate());
            return Some(pn);
        }
        if let Some(c) = p.as_case_node() {
            pn.kind = PK::Case;
            pn.children = 2 + c.conditions().len();
            pn.x_is_cond = is(c.predicate());
            pn.cond = c.predicate();
            return Some(pn);
        }
        if let Some(c) = p.as_case_match_node() {
            pn.kind = PK::CaseMatch;
            pn.children = 2 + c.conditions().len();
            pn.x_is_cond = is(c.predicate());
            pn.cond = c.predicate();
            return Some(pn);
        }
        if let Some(w) = p.as_when_node() {
            pn.kind = PK::When;
            pn.children = w.conditions().len() + usize::from(w.statements().is_some());
            return Some(pn);
        }
        if p.as_in_node().is_some() {
            pn.children = 3;
            return Some(pn);
        }
        if let Some(d) = p.as_def_node() {
            pn.kind = if d.receiver().is_some() {
                PK::Defs
            } else {
                PK::Def
            };
            pn.children = if d.receiver().is_some() { 4 } else { 3 };
            pn.endless = d.equal_loc().is_some();
            return Some(pn);
        }
        if let Some(a) = p.as_array_node() {
            pn.kind = PK::Array;
            pn.children = a.elements().len();
            return Some(pn);
        }
        if let Some(h) = p.as_hash_node() {
            pn.children = h.elements().len();
            return Some(pn);
        }
        if let Some(h) = p.as_keyword_hash_node() {
            pn.children = h.elements().len();
            return Some(pn);
        }
        if p.as_assoc_node().is_some() {
            pn.kind = PK::Pair;
            return Some(pn);
        }
        if p.as_assoc_splat_node().is_some() {
            pn.kind = PK::Kwsplat;
            pn.children = 1;
            return Some(pn);
        }
        if p.as_splat_node().is_some() {
            pn.kind = PK::Splat;
            pn.children = 1;
            return Some(pn);
        }
        if p.as_block_argument_node().is_some() {
            pn.children = 1;
            return Some(pn);
        }
        if p.as_range_node().is_some() {
            pn.kind = PK::Range;
            return Some(pn);
        }
        if let Some(m) = p.as_rescue_modifier_node() {
            if is(Some(m.expression())) {
                pn.kind = PK::Rescue;
                pn.children = 3;
                return Some(pn);
            }
            return Some(PNode::new(PK::Resbody, 3, Up::RescueMod(pi)));
        }
        if p.as_pinned_expression_node().is_some() {
            let mut b = PNode::new(PK::Begin, 1, Up::Pin(pi));
            b.begin_at = Some(pi);
            return Some(b);
        }
        if p.as_constant_path_node().is_some() {
            if pi >= 1 {
                let g = &self.stack[pi - 1];
                let target = g
                    .as_constant_path_write_node()
                    .map(|w| w.target())
                    .or_else(|| g.as_constant_path_operator_write_node().map(|w| w.target()))
                    .or_else(|| g.as_constant_path_or_write_node().map(|w| w.target()))
                    .or_else(|| g.as_constant_path_and_write_node().map(|w| w.target()));
                if target.is_some_and(|t| same(&t.as_node(), p)) {
                    let mut a = PNode::new(PK::Asgn, 3, Up::Of(pi - 1));
                    a.range = range(g);
                    return Some(a);
                }
            }
            return Some(pn);
        }
        // Writes to calls: the receiver (and index) belong to a bare send.
        macro_rules! call_write {
            ($($as:ident),*) => {$(
                if let Some(w) = p.$as() {
                    if is(Some(w.value())) {
                        pn.kind = PK::Asgn;
                        return Some(pn);
                    }
                    let mut s = PNode::new(PK::Send, 2, Up::OpAsgn(pi));
                    s.x_is_recv = is(w.receiver());
                    s.recv = w.receiver();
                    return Some(s);
                }
            )*};
        }
        call_write!(
            as_call_operator_write_node,
            as_call_or_write_node,
            as_call_and_write_node
        );
        macro_rules! index_write {
            ($($as:ident),*) => {$(
                if let Some(w) = p.$as() {
                    if is(Some(w.value())) {
                        pn.kind = PK::Asgn;
                        return Some(pn);
                    }
                    let args = super::util::parser_args(w.arguments(), w.block().map(|b| b.as_node()));
                    let mut s = PNode::new(PK::Send, 2 + args.len(), Up::OpAsgn(pi));
                    s.x_is_recv = is(w.receiver());
                    s.recv = w.receiver();
                    s.nargs = args.len();
                    s.first_arg_paren = args.first().is_some_and(is_paren);
                    s.operator = true;
                    return Some(s);
                }
            )*};
        }
        index_write!(
            as_index_operator_write_node,
            as_index_or_write_node,
            as_index_and_write_node
        );
        if let Some(t) = p.as_call_target_node() {
            pn.kind = PK::Send;
            pn.x_is_recv = is(Some(t.receiver()));
            pn.recv = Some(t.receiver());
            return Some(pn);
        }
        if let Some(t) = p.as_index_target_node() {
            let args = super::util::parser_args(t.arguments(), t.block().map(|b| b.as_node()));
            pn.kind = PK::Send;
            pn.x_is_recv = is(Some(t.receiver()));
            pn.recv = Some(t.receiver());
            pn.nargs = args.len();
            pn.children = 2 + args.len();
            pn.first_arg_paren = args.first().is_some_and(is_paren);
            pn.operator = true;
            return Some(pn);
        }
        if is_assignment(p) {
            pn.kind = PK::Asgn;
            pn.children = if p.as_constant_write_node().is_some()
                || p.as_constant_path_write_node().is_some()
                || p.as_local_variable_operator_write_node().is_some()
                || p.as_instance_variable_operator_write_node().is_some()
                || p.as_class_variable_operator_write_node().is_some()
                || p.as_global_variable_operator_write_node().is_some()
                || p.as_constant_operator_write_node().is_some()
                || p.as_constant_path_operator_write_node().is_some()
            {
                3
            } else {
                2
            };
            return Some(pn);
        }
        if p.as_class_node().is_some() {
            pn.kind = PK::Class;
            pn.children = 3;
            return Some(pn);
        }
        if p.as_module_node().is_some() {
            pn.kind = PK::Module;
            return Some(pn);
        }
        if let Some(c) = p.as_singleton_class_node() {
            pn.children = 1 + usize::from(c.body().is_some());
            return Some(pn);
        }
        if p.as_for_node().is_some() {
            pn.kind = PK::For;
            pn.children = 3;
            return Some(pn);
        }
        if p.as_post_execution_node().is_some() {
            pn.kind = PK::Postexe;
            pn.children = 1;
            return Some(pn);
        }
        if p.as_pre_execution_node().is_some() {
            pn.children = 1;
            return Some(pn);
        }
        if let Some(s) = p.as_interpolated_string_node() {
            pn.kind = PK::Dstr;
            pn.children = s.parts().len();
            return Some(pn);
        }
        if let Some(a) = p.as_array_pattern_node() {
            pn.children = a.requireds().len() + a.posts().len() + usize::from(a.rest().is_some());
            return Some(pn);
        }
        Some(pn)
    }

    // --- The begin node --------------------------------------------------

    fn begin_x(&self, i: usize) -> Option<BeginX<'pr>> {
        let n = &self.stack[i];
        if let Some(par) = n.as_parentheses_node() {
            if i >= 1
                && let Some(d) = self.stack[i - 1].as_def_node()
                && d.receiver().is_some_and(|r| same(&r, n))
            {
                return None;
            }
            let children = match par.body() {
                None => vec![],
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().collect(),
                    None => vec![b],
                },
            };
            let (o, c) = (par.opening_loc(), par.closing_loc());
            return Some(BeginX {
                idx: i,
                start: o.start() as usize,
                end: c.end() as usize,
                open: (o.start() as usize, o.end() as usize),
                close: (c.start() as usize, c.end() as usize),
                children,
                parent: self.parent_of(i),
            });
        }
        if let Some(pin) = n.as_pinned_expression_node() {
            let (o, c) = (pin.lparen_loc(), pin.rparen_loc());
            return Some(BeginX {
                idx: i,
                start: o.start() as usize,
                end: c.end() as usize,
                open: (o.start() as usize, o.end() as usize),
                close: (c.start() as usize, c.end() as usize),
                children: vec![pin.expression()],
                parent: Some(PNode::new(PK::Pin, 1, Up::Of(i))),
            });
        }
        None
    }

    fn grandparent(&self, x: &BeginX<'pr>) -> Option<PNode<'pr>> {
        x.parent.as_ref().and_then(|p| self.resolve(p.up))
    }

    fn pkind(&self, x: &BeginX<'pr>) -> Option<PK> {
        x.parent.as_ref().map(|p| p.kind)
    }

    /// `on_begin`.
    fn on_begin(&mut self, x: &BeginX<'pr>) {
        // parens_allowed?
        if x.children.is_empty() {
            return;
        }
        let pk = self.pkind(x);
        if pk == Some(PK::Resbody) || self.grandparent(x).is_some_and(|g| g.kind == PK::Resbody) {
            return;
        }
        if x.parent.as_ref().is_some_and(|p| p.is_call())
            && x.children[0].as_match_predicate_node().is_some()
        {
            return;
        }
        if pk == Some(PK::Pin) && x.children.len() == 1 && !self.is_variable(&x.children[0]) {
            return;
        }
        if let Some(p) = &x.parent {
            if p.keyword() && self.parens_required(x) {
                return;
            }
            if x.children.len() >= 2
                && !matches!(
                    p.kind,
                    PK::Begin | PK::Interp | PK::Def | PK::Defs | PK::Block
                )
            {
                return;
            }
            if p.ternary() && self.cfg.ternary_required {
                return;
            }
            if p.kind == PK::Range {
                return;
            }
        }
        if self.heredoc_before_close(x) {
            let after = text_after(&self.buf.bytes, self.buf.pos(x.close.1));
            if !after.is_empty()
                && !after.starts_with(b".")
                && !after.starts_with(b"&.")
                && !after.starts_with(b",")
            {
                return;
            }
        }
        // ignore_syntax?
        if let Some(p) = &x.parent {
            if matches!(p.kind, PK::WhilePost | PK::UntilPost | PK::MatchWithLvasgn) {
                return;
            }
            if matches!(p.kind, PK::Send | PK::Super | PK::Yield)
                && p.nargs == 1
                && !p.parenthesized
                && !p.operator
                && p.first_arg_paren
            {
                return;
            }
            if matches!(p.kind, PK::Return | PK::Next | PK::Break)
                && self.idx.line_of(p.range.0) != self.idx.line_of(p.range.1)
            {
                return;
            }
        }
        self.check(x);
    }

    /// `Parentheses#parens_required?`.
    fn parens_required(&self, x: &BeginX<'pr>) -> bool {
        let before = if x.start == 0 {
            self.src.last().copied()
        } else {
            Some(self.src[x.start - 1])
        };
        before.is_some_and(|b| b.is_ascii_lowercase())
            || self.src.get(x.end).is_some_and(|b| b.is_ascii_lowercase())
    }

    /// `heredoc_body_before_close_paren?`.
    fn heredoc_before_close(&self, x: &BeginX<'pr>) -> bool {
        let Some(last) = x.children.last() else {
            return false;
        };
        let mut f = HeredocFinder {
            close: x.close.0,
            found: false,
        };
        f.visit(last);
        f.found
    }

    fn check(&mut self, x: &BeginX<'pr>) {
        let node = &x.children[0];
        match self.find_offense_message(x, node) {
            Err(()) => self.errors.push(x.start),
            Ok(Some(msg)) => {
                if msg == MSG_BLOCK_BODY {
                    self.offense(x, msg);
                    return;
                }
                if node.as_range_node().is_some() && !self.argument_of_parenthesized_call(x, node) {
                    // `begin_node = begin_node.parent`
                    let at = x.parent.as_ref().and_then(|p| p.begin_at);
                    if let Some(at) = at
                        && let Some(px) = self.begin_x(at)
                    {
                        self.offense(&px, msg);
                    }
                    return;
                }
                self.offense(x, msg);
            }
            Ok(None) => {
                if self.call_node(node) {
                    self.check_send(x, node);
                }
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn find_offense_message(
        &self,
        x: &BeginX<'pr>,
        node: &Node<'pr>,
    ) -> Result<Option<&'static str>, ()> {
        if self.keyword_with_redundant_parentheses(node) {
            return Ok(Some(MSG_KEYWORD));
        }
        // parser_whitequark lexes `- 1` (a sign, whitespace, an unsigned
        // numeric literal) as one literal on every target version.
        let folded = self.cfg.parser.whitequark
            && node
                .as_call_node()
                .is_some_and(|c| super::util::signed_numeric(&c).is_some());
        if (is_literal(node) || folded) && self.disallowed_literal(x, node) {
            return Ok(Some("a literal"));
        }
        if self.is_variable(node) {
            return Ok(Some("a variable"));
        }
        if node.as_constant_read_node().is_some() || node.as_constant_path_node().is_some() {
            return Ok(Some("a constant"));
        }
        let pk = self.pkind(x);
        if pk == Some(PK::Block) || self.body_range(x, node) {
            return Ok(Some(MSG_BLOCK_BODY));
        }
        if is_assignment(node) && matches!(pk, None | Some(PK::Begin) | Some(PK::Interp)) {
            return Ok(Some("an assignment"));
        }
        match lambda_or_proc(node) {
            Lp::Raises => return Err(()),
            Lp::Yes(true) => return Ok(Some("an expression")),
            _ => {}
        }
        if self.disallowed_one_line_pattern_matching(x, node) {
            return Ok(Some("a one-line pattern matching"));
        }
        if matches!(pk, Some(PK::Begin) | Some(PK::Interp))
            && self.grandparent(x).is_some_and(|g| g.kind == PK::Dstr)
        {
            return Ok(Some("an interpolated expression"));
        }
        if self.argument_of_parenthesized_call(x, node) && !keyword_logical_operator(node) {
            return Ok(Some("a method argument"));
        }
        if self.oneline_rescue_parentheses_required(x, node) {
            return Ok(Some("a one-line rescue"));
        }
        if self.chained(x) {
            return Ok(None);
        }
        if let Some((and, semantic)) = logical(node) {
            if semantic && x.parent.is_some() {
                return Ok(None);
            }
            let l = node.location();
            if self.cfg.multiline_ok
                && self.idx.line_of(l.start() as usize) != self.idx.line_of(l.end() as usize)
            {
                return Ok(None);
            }
            if matches!(pk, Some(PK::Or | PK::Send | PK::Splat | PK::Kwsplat)) {
                return Ok(None);
            }
            if !and && pk == Some(PK::And) {
                return Ok(None);
            }
            if x.parent.as_ref().is_some_and(|p| p.ternary()) {
                return Ok(None);
            }
            return Ok(Some("a logical expression"));
        }
        if self.comparison_method(node) {
            if x.parent.is_none() {
                return Ok(Some("a comparison expression"));
            }
            return Ok(None);
        }
        Ok(None)
    }

    /// `keyword_with_redundant_parentheses?`.
    fn keyword_with_redundant_parentheses(&self, node: &Node<'pr>) -> bool {
        if (node.as_source_file_node().is_some()
            || node.as_source_line_node().is_some()
            || node.as_source_encoding_node().is_some())
            && matches!(
                node.location().as_slice(),
                b"__FILE__" | b"__LINE__" | b"__ENCODING__"
            )
        {
            return true;
        }
        // (count of Parser children, whether the only one is a begin and if
        // so whether it has parentheses, `parentheses?(node)`)
        let info: Option<(usize, Option<bool>, bool)> = (|| {
            let arg_info = |args: Vec<Node<'pr>>, parens: bool| {
                let first = if args.len() == 1 {
                    Some(&args[0]).filter(|a| is_paren(a)).map(|_| true)
                } else {
                    None
                };
                Some((args.len(), first, parens))
            };
            let list = |a: Option<ruby_prism::ArgumentsNode<'pr>>| -> Vec<Node<'pr>> {
                a.map(|a| a.arguments().iter().collect())
                    .unwrap_or_default()
            };
            if let Some(r) = node.as_return_node() {
                return arg_info(list(r.arguments()), false);
            }
            if let Some(r) = node.as_break_node() {
                return arg_info(list(r.arguments()), false);
            }
            if let Some(r) = node.as_next_node() {
                return arg_info(list(r.arguments()), false);
            }
            if let Some(y) = node.as_yield_node() {
                return arg_info(list(y.arguments()), loc_is(y.rparen_loc(), b")"));
            }
            if let Some(s) = node.as_super_node() {
                let blk = s.block();
                if blk.as_ref().is_some_and(|b| b.as_block_node().is_some()) {
                    return None;
                }
                let args = super::util::parser_args(s.arguments(), blk);
                return arg_info(args, loc_is(s.rparen_loc(), b")"));
            }
            if let Some(s) = node.as_forwarding_super_node() {
                if s.block().is_some() {
                    return None;
                }
                return Some((0, None, false));
            }
            if let Some(d) = node.as_defined_node() {
                return arg_info(vec![d.value()], loc_is(d.rparen_loc(), b")"));
            }
            if node.as_retry_node().is_some()
                || node.as_redo_node().is_some()
                || node.as_self_node().is_some()
            {
                return Some((0, None, false));
            }
            if let Some(b) = node.as_begin_node() {
                b.begin_keyword_loc()?;
                if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
                    return Some((1, None, false));
                }
                let stmts: Vec<Node<'pr>> = b
                    .statements()
                    .map(|s| s.body().iter().collect())
                    .unwrap_or_default();
                return arg_info(stmts, false);
            }
            if let Some(pe) = node.as_post_execution_node() {
                let n = pe.statements().map_or(0, |s| s.body().len());
                return Some(match n {
                    0 => (1, None, false),
                    1 => {
                        let s = pe.statements().unwrap().body().first().unwrap();
                        (1, is_paren(&s).then_some(true), false)
                    }
                    _ => (1, Some(false), false),
                });
            }
            if let Some(c) = node.as_call_node() {
                if c.name().as_slice() == b"!"
                    && loc_is(c.message_loc(), b"not")
                    && literal_block(node).is_none()
                {
                    return Some((2, None, loc_is(c.closing_loc(), b")")));
                }
                return None;
            }
            if let Some(a) = node.as_and_node() {
                return (a.operator_loc().as_slice() == b"and").then_some((2, None, false));
            }
            if let Some(o) = node.as_or_node() {
                return (o.operator_loc().as_slice() == b"or").then_some((2, None, false));
            }
            if let Some(w) = node.as_while_node() {
                return (!w.is_begin_modifier()).then_some((2, None, false));
            }
            if let Some(w) = node.as_until_node() {
                return (!w.is_begin_modifier()).then_some((2, None, false));
            }
            if node.as_if_node().is_some()
                || node.as_unless_node().is_some()
                || node.as_case_node().is_some()
                || node.as_def_node().is_some()
                || node.as_class_node().is_some()
                || node.as_module_node().is_some()
                || node.as_for_node().is_some()
                || node.as_alias_method_node().is_some()
                || node.as_alias_global_variable_node().is_some()
                || node.as_rescue_modifier_node().is_some()
            {
                return Some((2, None, false));
            }
            if node.as_undef_node().is_some() {
                return Some((1, None, false));
            }
            None
        })();
        let Some((count, first_begin, parens)) = info else {
            return false;
        };
        if count == 1
            && let Some(p) = first_begin
        {
            return p;
        }
        count == 0 || parens
    }

    fn disallowed_literal(&self, x: &BeginX<'pr>, node: &Node<'pr>) -> bool {
        if node.as_range_node().is_none() {
            return true;
        }
        x.parent
            .as_ref()
            .is_some_and(|p| matches!(p.kind, PK::Begin | PK::Interp) && p.children == 1)
    }

    fn is_variable(&self, n: &Node<'pr>) -> bool {
        (n.as_local_variable_read_node().is_some() && !numbered_param_send(n, self.cfg.ruby))
            || n.as_instance_variable_read_node().is_some()
            || n.as_class_variable_read_node().is_some()
            || n.as_global_variable_read_node().is_some()
            || (n.as_it_local_variable_read_node().is_some() && self.cfg.it_lvar)
    }

    fn chained(&self, x: &BeginX<'pr>) -> bool {
        x.parent
            .as_ref()
            .is_some_and(|p| p.is_call() && p.x_is_recv)
    }

    /// `body_range?`.
    fn body_range(&self, x: &BeginX<'pr>, node: &Node<'pr>) -> bool {
        if self.chained(x) {
            return false;
        }
        let Some(r) = node.as_range_node() else {
            return false;
        };
        if !matches!(self.pkind(x), Some(PK::Begin | PK::Interp)) {
            return false;
        }
        // The parent `begin`'s children: the statements holding `x`.
        let me = &self.stack[x.idx];
        let siblings: Vec<Node<'pr>> = match self.stack.get(x.idx.wrapping_sub(1)) {
            Some(s) if s.as_statements_node().is_some() => {
                s.as_statements_node().unwrap().body().iter().collect()
            }
            _ => vec![dup(me)],
        };
        let eq = |other: &Node<'pr>| {
            same(other, me)
                || super::util::parser_sexp(self.src, other)
                    == super::util::parser_sexp(self.src, me)
        };
        (r.left().is_none() && siblings.first().is_some_and(eq))
            || (r.right().is_none() && siblings.last().is_some_and(eq))
    }

    fn disallowed_one_line_pattern_matching(&self, x: &BeginX<'pr>, node: &Node<'pr>) -> bool {
        if let Some(p) = &x.parent {
            if matches!(p.kind, PK::Def | PK::Defs) && p.endless {
                return false;
            }
            if p.kind == PK::Asgn {
                return false;
            }
        }
        (node.as_match_predicate_node().is_some() || node.as_match_required_node().is_some())
            && !self.stack[..x.idx]
                .iter()
                .any(|a| a.as_and_node().is_some() || a.as_or_node().is_some())
    }

    /// `receiver != begin_node` / `condition == begin_node`: Parser `==`.
    fn equal_to_x(&self, other: &Node<'pr>, x: &BeginX<'pr>) -> bool {
        let me = &self.stack[x.idx];
        is_paren(other)
            && super::util::parser_sexp(self.src, other) == super::util::parser_sexp(self.src, me)
    }

    fn argument_of_parenthesized_call(&self, x: &BeginX<'pr>, node: &Node<'pr>) -> bool {
        if is_basic_conditional(node)
            || node.as_rescue_modifier_node().is_some()
            || self.method_call_parentheses_required(node)
        {
            return false;
        }
        let Some(p) = &x.parent else {
            return false;
        };
        if !(p.is_call() && p.parenthesized) {
            return false;
        }
        if p.x_is_recv {
            return false;
        }
        match &p.recv {
            None => true,
            Some(r) => !self.equal_to_x(r, x),
        }
    }

    fn method_call_parentheses_required(&self, node: &Node<'pr>) -> bool {
        let Some(c) = node.as_call_node() else {
            return false;
        };
        if literal_block(node).is_some() {
            return false;
        }
        (c.receiver().is_none() || c.call_operator_loc().is_some()) && !call_args(&c).is_empty()
    }

    fn oneline_rescue_parentheses_required(&self, x: &BeginX<'pr>, node: &Node<'pr>) -> bool {
        if node.as_rescue_modifier_node().is_none() {
            return false;
        }
        let Some(p) = &x.parent else {
            return false;
        };
        if p.ternary() {
            return false;
        }
        if matches!(
            p.kind,
            PK::If | PK::While | PK::Until | PK::Case | PK::CaseMatch
        ) && (p.x_is_cond || p.cond.as_ref().is_some_and(|c| self.equal_to_x(c, x)))
        {
            return false;
        }
        !matches!(p.kind, PK::Send | PK::Csend | PK::Array | PK::Pair)
    }

    /// `node.respond_to?(:comparison_method?) && node.comparison_method?`.
    fn comparison_method(&self, node: &Node<'pr>) -> bool {
        let name = if let Some(c) = node.as_call_node() {
            if literal_block(node).is_some() {
                return false;
            }
            c.name().as_slice()
        } else if let Some(d) = node.as_def_node() {
            d.name().as_slice()
        } else {
            return false;
        };
        matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=" | b">" | b"<")
    }

    /// `call_node?`.
    fn call_node(&self, node: &Node<'pr>) -> bool {
        if self.call_type(node) {
            return true;
        }
        let braces = if let Some(b) = literal_block(node) {
            b.closing_loc().as_slice() == b"}"
        } else if let Some(l) = node.as_lambda_node() {
            l.closing_loc().as_slice() == b"}"
        } else {
            return false;
        };
        braces && matches!(lambda_or_proc(node), Lp::No)
    }

    /// `call_type?`: a `send` or `csend`.
    fn call_type(&self, node: &Node<'pr>) -> bool {
        (node.as_call_node().is_some() && literal_block(node).is_none())
            || (node.as_it_local_variable_read_node().is_some() && !self.cfg.it_lvar)
            || numbered_param_send(node, self.cfg.ruby)
    }

    fn check_send(&mut self, x: &BeginX<'pr>, node: &Node<'pr>) {
        // `node = node.send_node if node.any_block_type?`
        let mut s = Send::of(node, true, self.cfg);
        // A spaced sign folded into the literal under a postfix call: Parser's
        // node is the call (`(send (int -1) :abs)`).
        if self.cfg.parser.whitequark
            && let Some((operand, _)) = node
                .as_call_node()
                .and_then(|c| super::util::signed_numeric_operand(&c))
        {
            s = Send::of(&operand, true, self.cfg);
        }
        if s.unary() {
            return self.check_unary(x, &s);
        }
        if s.setter()
            && x.parent
                .as_ref()
                .is_some_and(|p| matches!(p.kind, PK::If | PK::While | PK::Until) && p.x_is_cond)
        {
            return;
        }
        if self.method_call_with_redundant_parentheses(x, &s) {
            self.offense(x, "a method call");
        }
    }

    fn check_unary(&mut self, x: &BeginX<'pr>, s: &Send<'pr>) {
        if self.chained(x) {
            return;
        }
        let mut cur = Send::of(&s.node, true, self.cfg);
        // `node = node.children.first while suspect_unary?(node)`
        while cur.suspect_unary() {
            let recv = cur.node.as_call_node().and_then(|c| c.receiver());
            let Some(r) = recv else {
                break;
            };
            cur = Send::of(&r, false, self.cfg);
        }
        if self.method_call_with_redundant_parentheses(x, &cur) {
            self.offense(x, "a unary operation");
        }
    }

    fn method_call_with_redundant_parentheses(&self, x: &BeginX<'pr>, s: &Send<'pr>) -> bool {
        if !s.call_like() {
            return false;
        }
        if s.prefix_not() {
            return false;
        }
        // singular_parenthesized_parent?
        match &x.parent {
            None => return true,
            Some(p) if matches!(p.kind, PK::Splat | PK::Kwsplat) => {}
            Some(p) => {
                if p.children == 1 {
                    return true;
                }
            }
        }
        s.args_empty() || s.parens() || s.square_brackets(self.cfg.ruby)
    }

    fn offense(&mut self, x: &BeginX<'pr>, msg: &'static str) {
        let key = (x.start, x.end);
        if let Some(&i) = self.keys.get(&key) {
            self.pending[i].msg = msg;
            return;
        }
        let fix = self.fix(x);
        let scope = self.reparse_scope(x.start, x.end);
        self.keys.insert(key, self.pending.len());
        self.pending.push(Pending {
            begin: x.start,
            end: x.end,
            msg,
            fix,
            scope,
        });
    }

    fn fix(&self, x: &BeginX<'pr>) -> Fix {
        let b = |r: usize| self.buf.pos(r);
        let last = x.children.last();
        let last_heredoc = last.filter(|l| is_heredoc(l)).map(|l| {
            let (s, e) = range(l);
            (b(s), b(e))
        });
        let question_adjacent = match x.parent.as_ref().and_then(|p| p.question) {
            Some(q) => self.idx.line_col(x.end).1 == self.idx.line_col(q).1,
            None => false,
        };
        Fix {
            open: (b(x.open.0), b(x.open.1)),
            close: (b(x.close.0), b(x.close.1)),
            last_end: last.map(|l| b(range(l).1)),
            last_heredoc,
            heredoc_before_close: self.heredoc_before_close(x),
            question_adjacent,
        }
    }

    /// `reparse_scope`: the innermost `def`/`defs`/`class`/`module`/`sclass`
    /// met descending from the root through the nodes containing the range.
    fn reparse_scope(&self, begin: usize, end: usize) -> Option<(usize, usize)> {
        let mut scope = None;
        for anc in &self.stack {
            if anc.as_statements_node().is_some() || anc.as_arguments_node().is_some() {
                continue;
            }
            let l = anc.location();
            if (l.start() as usize) > begin || (l.end() as usize) < end {
                break;
            }
            if anc.as_def_node().is_some()
                || anc.as_class_node().is_some()
                || anc.as_module_node().is_some()
                || anc.as_singleton_class_node().is_some()
            {
                scope = Some((l.start() as usize, l.end() as usize));
            }
        }
        scope
    }

    fn push(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn pop(&mut self) {
        self.stack.pop();
    }
}

/// The send-like node `check_send`/`check_unary` look at.
/// Before Ruby 2.7 Parser reads a numbered parameter (`_1`..`_9`, which
/// Prism always parses as a local variable read) as `(send nil :_1)`.
fn numbered_param_send(node: &Node<'_>, ruby: f64) -> bool {
    ruby < 2.7
        && node.as_local_variable_read_node().is_some_and(|l| {
            let n = l.name().as_slice();
            n.len() == 2 && n[0] == b'_' && (b'1'..=b'9').contains(&n[1])
        })
}

struct Send<'pr> {
    node: Node<'pr>,
    /// The node stands for a `send` (also when it is a call with a literal
    /// block, as the block's `send_node`).
    as_send: bool,
    ruby: f64,
    it_lvar: bool,
}

impl<'pr> Send<'pr> {
    fn of(node: &Node<'pr>, as_send: bool, cfg: &Configured) -> Send<'pr> {
        Send {
            node: dup(node),
            as_send,
            ruby: cfg.ruby,
            it_lvar: cfg.it_lvar,
        }
    }

    fn call(&self) -> Option<ruby_prism::CallNode<'pr>> {
        let c = self.node.as_call_node()?;
        if !self.as_send && literal_block(&self.node).is_some() {
            return None;
        }
        Some(c)
    }

    fn unary(&self) -> bool {
        let Some(c) = self.call() else {
            return false;
        };
        let Some(m) = c.message_loc() else {
            return false;
        };
        super::util::operator_method(c.name().as_slice()) && c.location().start() == m.start()
    }

    fn prefix_not(&self) -> bool {
        self.call()
            .is_some_and(|c| c.name().as_slice() == b"!" && loc_is(c.message_loc(), b"not"))
    }

    fn suspect_unary(&self) -> bool {
        self.call()
            .is_some_and(|c| !c.is_safe_navigation() && literal_block(&self.node).is_none())
            && self.unary()
            && !self.prefix_not()
    }

    fn setter(&self) -> bool {
        self.call().is_some_and(|c| c.equal_loc().is_some())
    }

    /// `type?(:call, :super, :yield, :defined?)`.
    fn call_like(&self) -> bool {
        if self.call().is_some() {
            return true;
        }
        if self.node.as_it_local_variable_read_node().is_some() {
            return !self.it_lvar;
        }
        if numbered_param_send(&self.node, self.ruby) {
            return true;
        }
        if let Some(s) = self.node.as_super_node() {
            return self.as_send || s.block().is_none_or(|b| b.as_block_node().is_none());
        }
        self.node.as_yield_node().is_some() || self.node.as_defined_node().is_some()
    }

    fn args_empty(&self) -> bool {
        if let Some(c) = self.call() {
            return call_args(&c).is_empty();
        }
        if let Some(s) = self.node.as_super_node() {
            return super::util::parser_args(s.arguments(), s.block()).is_empty();
        }
        if let Some(y) = self.node.as_yield_node() {
            return y.arguments().is_none();
        }
        if self.node.as_defined_node().is_some() {
            return false;
        }
        true
    }

    fn parens(&self) -> bool {
        if let Some(c) = self.call() {
            return loc_is(c.closing_loc(), b")");
        }
        if let Some(s) = self.node.as_super_node() {
            return loc_is(s.rparen_loc(), b")");
        }
        if let Some(y) = self.node.as_yield_node() {
            return loc_is(y.rparen_loc(), b")");
        }
        if let Some(d) = self.node.as_defined_node() {
            return loc_is(d.rparen_loc(), b")");
        }
        false
    }

    /// `square_brackets?`.
    fn square_brackets(&self, ruby: f64) -> bool {
        let Some(c) = self.call() else {
            return false;
        };
        if c.is_safe_navigation() || c.name().as_slice() != b"[]" {
            return false;
        }
        let Some(r) = c.receiver() else {
            return false;
        };
        let mut f = BracketFinder { ruby, found: false };
        f.visit(&r);
        f.found
    }
}

/// `` `{(send _recv _msg) str array hash const #variable?} ``.
struct BracketFinder {
    ruby: f64,
    found: bool,
}

impl BracketFinder {
    fn check(&mut self, n: &Node<'_>) {
        if self.found {
            return;
        }
        let hit = if let Some(c) = n.as_call_node() {
            !c.is_safe_navigation() && call_args(&c).is_empty()
        } else {
            n.as_lambda_node().is_some()
                || n.as_string_node().is_some()
                || n.as_source_file_node().is_some()
                || n.as_x_string_node()
                    .is_some_and(|x| !x.content_loc().as_slice().is_empty())
                || n.as_regular_expression_node()
                    .is_some_and(|x| !x.content_loc().as_slice().is_empty())
                || n.as_match_last_line_node()
                    .is_some_and(|x| !x.content_loc().as_slice().is_empty())
                || n.as_array_node().is_some()
                || n.as_hash_node().is_some()
                || n.as_keyword_hash_node().is_some()
                || n.as_constant_read_node().is_some()
                || n.as_constant_path_node().is_some()
                || n.as_local_variable_read_node().is_some()
                || n.as_instance_variable_read_node().is_some()
                || n.as_class_variable_read_node().is_some()
                || n.as_global_variable_read_node().is_some()
                || n.as_it_local_variable_read_node().is_some()
                || n.as_call_operator_write_node().is_some()
                || n.as_call_or_write_node().is_some()
                || n.as_call_and_write_node().is_some()
                || n.as_call_target_node().is_some()
        };
        let _ = self.ruby;
        if hit {
            self.found = true;
        }
    }
}

impl<'pr> Visit<'pr> for BracketFinder {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        self.check(&node.as_node());
        ruby_prism::visit_call_node(self, node);
    }
    fn visit_constant_path_node(&mut self, node: &ruby_prism::ConstantPathNode<'pr>) {
        self.check(&node.as_node());
        ruby_prism::visit_constant_path_node(self, node);
    }
}

/// Any heredoc in a subtree whose body ends before the `)` at `close`.
struct HeredocFinder {
    close: usize,
    found: bool,
}

impl HeredocFinder {
    fn check(&mut self, n: &Node<'_>) {
        let closing = if let Some(s) = n.as_string_node() {
            s.opening_loc()
                .filter(|o| o.as_slice().starts_with(b"<<"))
                .and(s.closing_loc())
        } else if let Some(s) = n.as_interpolated_string_node() {
            s.opening_loc()
                .filter(|o| o.as_slice().starts_with(b"<<"))
                .and(s.closing_loc())
        } else if let Some(s) = n.as_x_string_node() {
            Some(s.opening_loc())
                .filter(|o| o.as_slice().starts_with(b"<<"))
                .map(|_| s.closing_loc())
        } else if let Some(s) = n.as_interpolated_x_string_node() {
            Some(s.opening_loc())
                .filter(|o| o.as_slice().starts_with(b"<<"))
                .map(|_| s.closing_loc())
        } else {
            None
        };
        if let Some(c) = closing
            && (c.start() as usize) < self.close
        {
            self.found = true;
        }
    }
}

impl<'pr> Visit<'pr> for HeredocFinder {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }
}

/// A heredoc literal (`loc.is_a?(Parser::Source::Map::Heredoc)`).
fn is_heredoc(n: &Node<'_>) -> bool {
    let open = if let Some(s) = n.as_string_node() {
        s.opening_loc()
    } else if let Some(s) = n.as_interpolated_string_node() {
        s.opening_loc()
    } else if let Some(s) = n.as_x_string_node() {
        Some(s.opening_loc())
    } else {
        n.as_interpolated_x_string_node().map(|s| s.opening_loc())
    };
    open.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

fn is_literal(n: &Node<'_>) -> bool {
    n.as_string_node().is_some()
        || n.as_interpolated_string_node().is_some()
        || n.as_x_string_node().is_some()
        || n.as_interpolated_x_string_node().is_some()
        || n.as_integer_node().is_some()
        || n.as_float_node().is_some()
        || n.as_symbol_node().is_some()
        || n.as_interpolated_symbol_node().is_some()
        || n.as_array_node().is_some()
        || n.as_hash_node().is_some()
        || n.as_regular_expression_node().is_some()
        || n.as_interpolated_regular_expression_node().is_some()
        || n.as_true_node().is_some()
        || n.as_false_node().is_some()
        || n.as_nil_node().is_some()
        || n.as_range_node().is_some()
        || n.as_imaginary_node().is_some()
        || n.as_rational_node().is_some()
        || n.as_source_file_node().is_some()
        || n.as_source_line_node().is_some()
}

/// `assignment?`.
fn is_assignment(n: &Node<'_>) -> bool {
    n.as_local_variable_write_node().is_some()
        || n.as_instance_variable_write_node().is_some()
        || n.as_class_variable_write_node().is_some()
        || n.as_global_variable_write_node().is_some()
        || n.as_constant_write_node().is_some()
        || n.as_constant_path_write_node().is_some()
        || n.as_multi_write_node().is_some()
        || n.as_local_variable_operator_write_node().is_some()
        || n.as_instance_variable_operator_write_node().is_some()
        || n.as_class_variable_operator_write_node().is_some()
        || n.as_global_variable_operator_write_node().is_some()
        || n.as_constant_operator_write_node().is_some()
        || n.as_constant_path_operator_write_node().is_some()
        || n.as_call_operator_write_node().is_some()
        || n.as_index_operator_write_node().is_some()
        || n.as_local_variable_or_write_node().is_some()
        || n.as_instance_variable_or_write_node().is_some()
        || n.as_class_variable_or_write_node().is_some()
        || n.as_global_variable_or_write_node().is_some()
        || n.as_constant_or_write_node().is_some()
        || n.as_constant_path_or_write_node().is_some()
        || n.as_call_or_write_node().is_some()
        || n.as_index_or_write_node().is_some()
        || n.as_local_variable_and_write_node().is_some()
        || n.as_instance_variable_and_write_node().is_some()
        || n.as_class_variable_and_write_node().is_some()
        || n.as_global_variable_and_write_node().is_some()
        || n.as_constant_and_write_node().is_some()
        || n.as_constant_path_and_write_node().is_some()
        || n.as_call_and_write_node().is_some()
        || n.as_index_and_write_node().is_some()
}

/// `basic_conditional?`: `if`, `while`, `until` (not the `*_post` loops).
fn is_basic_conditional(n: &Node<'_>) -> bool {
    n.as_if_node().is_some()
        || n.as_unless_node().is_some()
        || n.as_while_node().is_some_and(|w| !w.is_begin_modifier())
        || n.as_until_node().is_some_and(|w| !w.is_begin_modifier())
}

/// `and`/`or` nodes: (`and_type?`, `semantic_operator?`).
fn logical(n: &Node<'_>) -> Option<(bool, bool)> {
    if let Some(a) = n.as_and_node() {
        return Some((true, a.operator_loc().as_slice() == b"and"));
    }
    if let Some(o) = n.as_or_node() {
        return Some((false, o.operator_loc().as_slice() == b"or"));
    }
    None
}

fn keyword_logical_operator(n: &Node<'_>) -> bool {
    logical(n).is_some_and(|(_, s)| s)
}

/// `is_global_const?(:Proc)`.
fn is_proc_const(n: &Node<'_>) -> bool {
    super::util::is_global_const(n, &[b"Proc"])
}

/// `lambda_or_proc?` and what `find_offense_message` does with it.
fn lambda_or_proc(n: &Node<'_>) -> Lp {
    if n.as_lambda_node().is_some() {
        return Lp::Yes(true);
    }
    let Some(c) = n.as_call_node() else {
        return Lp::No;
    };
    if c.arguments().is_some() {
        return Lp::No;
    }
    let block = c.block();
    if block
        .as_ref()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return Lp::No;
    }
    let lit = block.and_then(|b| b.as_block_node());
    let name = c.name().as_slice();
    let plain_block = lit
        .as_ref()
        .is_some_and(|b| super::util::block_kind(b) == super::util::BlockKind::Block);
    let braces = lit
        .as_ref()
        .is_some_and(|b| b.closing_loc().as_slice() == b"}");
    match c.receiver() {
        None if name == b"lambda" && lit.is_some() => Lp::Yes(braces),
        None if name == b"proc" && plain_block => Lp::Yes(braces),
        Some(r) if name == b"new" && !c.is_safe_navigation() && is_proc_const(&r) => {
            if lit.is_none() {
                Lp::Raises
            } else if plain_block {
                Lp::Yes(braces)
            } else {
                Lp::No
            }
        }
        _ => Lp::No,
    }
}

/// The node kinds Prism's visitor reaches without the enter/leave hooks.
fn typed(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::ArgumentsNode { .. }
            | Node::BlockArgumentNode { .. }
            | Node::BlockNode { .. }
            | Node::CallNode { .. }
            | Node::ConstantPathNode { .. }
            | Node::ElseNode { .. }
            | Node::EnsureNode { .. }
            | Node::LocalVariableTargetNode { .. }
            | Node::ParametersNode { .. }
            | Node::RescueNode { .. }
            | Node::SplatNode { .. }
            | Node::StatementsNode { .. }
    )
}

/// Visits of the typed child kinds, each wrapped in `push`/`pop`.
macro_rules! typed_visits {
    ($($m:ident, $t:ident;)*) => {$(
        fn $m(&mut self, node: &ruby_prism::$t<'pr>) {
            self.push(node.as_node());
            ruby_prism::$m(self, node);
            self.pop();
        }
    )*};
}

impl<'pr> Visit<'pr> for Finder<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if typed(&node) {
            self.hooks.push(false);
            return;
        }
        self.hooks.push(true);
        let interesting =
            node.as_parentheses_node().is_some() || node.as_pinned_expression_node().is_some();
        self.push(node);
        if interesting {
            let i = self.stack.len() - 1;
            if let Some(x) = self.begin_x(i) {
                self.on_begin(&x);
            }
        }
    }

    fn visit_branch_node_leave(&mut self) {
        if self.hooks.pop() == Some(true) {
            self.pop();
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if typed(&node) {
            self.hooks.push(false);
            return;
        }
        self.hooks.push(true);
        self.push(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        if self.hooks.pop() == Some(true) {
            self.pop();
        }
    }

    typed_visits! {
        visit_arguments_node, ArgumentsNode;
        visit_block_argument_node, BlockArgumentNode;
        visit_block_node, BlockNode;
        visit_call_node, CallNode;
        visit_constant_path_node, ConstantPathNode;
        visit_else_node, ElseNode;
        visit_ensure_node, EnsureNode;
        visit_local_variable_target_node, LocalVariableTargetNode;
        visit_parameters_node, ParametersNode;
        visit_rescue_node, RescueNode;
        visit_splat_node, SplatNode;
        visit_statements_node, StatementsNode;
    }
}

// ---------------------------------------------------------------------------
// ReparsedEquivalence

mod reparse {
    use super::{Buf, Fix, Parser, correct};
    use crate::corrector::Corrector;
    use crate::source::SourceFile;
    use ruby_prism::{Node, Visit};
    use std::collections::HashMap;
    use std::hash::{DefaultHasher, Hash, Hasher};

    /// `MAX_VERIFICATION_FRAGMENT_SIZE`.
    const MAX_VERIFICATION_FRAGMENT_SIZE: usize = 64 * 1024;

    pub struct Item {
        pub id: usize,
        pub fix: Fix,
        /// The raw range of the item's `reparse_scope` (`None`: the file).
        pub scope: Option<(usize, usize)>,
    }

    /// `verified_by_reparse(items)` (`oversized: :report`): the ids of the
    /// verified items.
    pub fn verified_by_reparse(
        source: &SourceFile,
        buf: &Buf,
        parser: Parser,
        items: &[Item],
    ) -> Vec<usize> {
        let mut v = Verifier {
            source,
            parser,
            buf,
            crlf: source.raw.windows(2).filter(|w| w == b"\r\n").count(),
            originals: HashMap::new(),
            binary_values: HashMap::new(),
        };
        v.precompute(items);
        let mut order: Vec<Option<(usize, usize)>> = vec![];
        let mut groups: HashMap<Option<(usize, usize)>, Vec<&Item>> = HashMap::new();
        for it in items {
            groups
                .entry(it.scope)
                .or_insert_with(|| {
                    order.push(it.scope);
                    vec![]
                })
                .push(it);
        }
        let mut out = vec![];
        for scope in order {
            let group = &groups[&scope];
            if v.too_large(scope) {
                out.extend(group.iter().map(|i| i.id));
            } else {
                out.extend(v.verified_subset(scope, group));
            }
        }
        out
    }

    struct Verifier<'a> {
        source: &'a SourceFile,
        parser: Parser,
        buf: &'a Buf,
        crlf: usize,
        originals: HashMap<Option<(usize, usize)>, Option<Tree>>,
        /// Per scope: [`binary_mismatch`] of its original source.
        binary_values: HashMap<(usize, usize), bool>,
    }

    impl Verifier<'_> {
        fn binary(&self) -> bool {
            self.source.encoding().is_binary()
        }

        /// The in-context trees of the scopes, from one parse.
        fn precompute(&mut self, items: &[Item]) {
            let mut wanted = HashMap::new();
            for it in items {
                if let Some((b, e)) = it.scope {
                    let (bb, be) = (self.buf.pos(b), self.buf.pos(e));
                    if !self.buf.bytes[bb..be].windows(8).any(|w| w == b"__LINE__") {
                        wanted.insert((bb, be), (b, e));
                    }
                }
            }
            if wanted.is_empty() {
                return;
            }
            let opts = options(self.parser, self.binary());
            let parse = ruby_prism::parse_with_options(&self.buf.bytes, &opts);
            let mut finder = ScopeFinder {
                buffer: &self.buf.bytes,
                comments: comment_ranges(&parse),
                wanted: &wanted,
                found: HashMap::new(),
                whitequark: self.parser.whitequark,
            };
            finder.visit(&parse.node());
            let found = finder.found;
            for (bufr, rawr) in &wanted {
                self.originals.insert(Some(*rawr), found.get(bufr).cloned());
            }
        }

        fn too_large(&self, scope: Option<(usize, usize)>) -> bool {
            let idx = self.source.line_index();
            let size = match scope {
                Some((b, e)) => idx.char_len(b, e),
                None => idx.char_len(0, self.source.raw.len()) + self.crlf,
            };
            size > MAX_VERIFICATION_FRAGMENT_SIZE
        }

        fn verified_subset(
            &mut self,
            scope: Option<(usize, usize)>,
            group: &[&Item],
        ) -> Vec<usize> {
            if self.corrections_verify(scope, group) {
                return group.iter().map(|i| i.id).collect();
            }
            if group.len() == 1 {
                return vec![];
            }
            let half = group.len() / 2;
            let mut out = self.verified_subset(scope, &group[..half]);
            out.extend(self.verified_subset(scope, &group[half..]));
            out
        }

        fn corrections_verify(&mut self, scope: Option<(usize, usize)>, items: &[&Item]) -> bool {
            let buffer = &self.buf.bytes;
            let mut c = Corrector::new(buffer.len());
            for it in items {
                if correct(&mut c, &it.fix, buffer, &|p| p).is_err() {
                    return false; // Parser::ClobberingError
                }
            }
            let corrected_all = c.rewrite(buffer);
            let corrected = match scope {
                Some((b, e)) => {
                    // corrected_scope_fragment: `scope.end_pos + delta`, where
                    // the delta also counts the raw source's CRs.
                    let (bb, be) = (self.buf.pos(b), self.buf.pos(e));
                    let delta = corrected_all.len() as isize - buffer.len() as isize;
                    let end =
                        ((be as isize + delta).max(bb as isize) as usize).min(corrected_all.len());
                    let mut frag = corrected_all[bb.min(end)..end].to_vec();
                    let mut len = frag.len();
                    for _ in 0..self.crlf {
                        if len == 0 {
                            break;
                        }
                        len -= 1;
                        while len > 0 && (frag[len] & 0xC0) == 0x80 {
                            len -= 1;
                        }
                    }
                    frag.truncate(len);
                    frag
                }
                None => {
                    if self.source.encoding() != crate::source::encodings::Encoding::UTF_8 {
                        // The magic comment makes Parser decode the UTF-8 text again.
                        let again = SourceFile::from_bytes(self.source.path.clone(), corrected_all);
                        if again.encoding_error().is_some() {
                            return false;
                        }
                        match again.buffer_source() {
                            Some((b, _)) => b,
                            None => again.raw,
                        }
                    } else {
                        corrected_all
                    }
                }
            };
            if let Some((b, e)) = scope
                && self.binary()
                && self.binary_scope_differs((b, e), &corrected)
            {
                return false;
            }
            let Some(original) = self.original(scope) else {
                return false;
            };
            let magic = scope.is_none() && self.binary();
            tree(&corrected, self.parser, scope.is_some(), magic).is_some_and(|t| t == original)
        }

        /// In a binary file, `ProcessedSource` forces the corrected scope
        /// fragment to UTF-8: it does not parse unless it is valid UTF-8, and
        /// unless the original side is reparsed too (`__LINE__`), each of its
        /// non-ASCII string or symbol values (UTF-8) differs from the
        /// original's (ASCII-8BIT).
        fn binary_scope_differs(&mut self, scope: (usize, usize), corrected: &[u8]) -> bool {
            if std::str::from_utf8(corrected).is_err() {
                return true;
            }
            let (bb, be) = (self.buf.pos(scope.0), self.buf.pos(scope.1));
            let text = &self.buf.bytes[bb..be];
            if text.windows(8).any(|w| w == b"__LINE__") {
                return false;
            }
            let parser = self.parser;
            *self
                .binary_values
                .entry(scope)
                .or_insert_with(|| binary_mismatch(text, parser))
        }

        /// `normalized_original`: the original side's tree, cached.
        fn original(&mut self, scope: Option<(usize, usize)>) -> Option<Tree> {
            if let Some(o) = self.originals.get(&scope) {
                return o.clone();
            }
            let t = match scope {
                None => tree(&self.buf.bytes, self.parser, false, self.binary()),
                Some((b, e)) => {
                    let (bb, be) = (self.buf.pos(b), self.buf.pos(e));
                    tree(&self.buf.bytes[bb..be], self.parser, true, false)
                }
            };
            self.originals.insert(scope, t.clone());
            t
        }
    }

    /// Whether the Parser AST of `text` (a valid UTF-8 scope of a binary
    /// file) holds an ASCII-8BIT non-ASCII string or symbol: a non-ASCII
    /// byte outside comments (string contents, identifiers, regexp sources)
    /// or an escape that unescapes to one (Parser keeps a regexp's source
    /// unescaped). `parser_whitequark` makes a value with a `\u` escape
    /// UTF-8, which the fragment's matches; the Prism translation does not.
    fn binary_mismatch(text: &[u8], parser: Parser) -> bool {
        let opts = ruby_prism::Options::default()
            .version(parser.version)
            .encoding("ASCII-8BIT")
            .encoding_locked(true)
            .build();
        let parse = ruby_prism::parse_with_options(text, &opts);
        let mut v = NonAsciiValue {
            found: false,
            whitequark: parser.whitequark,
            delimiters: vec![],
        };
        v.visit(&parse.node());
        if v.found {
            return true;
        }
        // Comments and heredoc delimiters (`<<~'ID'` and its terminator
        // line) are not values.
        let mut skip = comment_ranges(&parse);
        skip.extend(v.delimiters);
        skip.sort_unstable();
        let mut cursor = 0;
        for &(a, b) in &skip {
            if text[cursor.min(a)..a].iter().any(|c| !c.is_ascii()) {
                return true;
            }
            cursor = cursor.max(b);
        }
        text[cursor.min(text.len())..].iter().any(|c| !c.is_ascii())
    }

    struct NonAsciiValue {
        found: bool,
        whitequark: bool,
        /// The opening and closing ranges of heredocs.
        delimiters: Vec<(usize, usize)>,
    }

    impl NonAsciiValue {
        fn heredoc(
            &mut self,
            open: Option<ruby_prism::Location<'_>>,
            close: Option<ruby_prism::Location<'_>>,
        ) {
            if open
                .as_ref()
                .is_some_and(|o| o.as_slice().starts_with(b"<<"))
            {
                for l in [open, close].into_iter().flatten() {
                    self.delimiters.push((l.start() as usize, l.end() as usize));
                }
            }
        }

        fn check(&mut self, value: &[u8], forced_utf8: bool) {
            self.found |= !(self.whitequark && forced_utf8) && value.iter().any(|c| !c.is_ascii());
        }

        /// A regexp's string parts are its source, not unescaped values.
        fn regexp_parts<'pr>(&mut self, parts: ruby_prism::NodeList<'pr>) {
            for part in &parts {
                if part.as_string_node().is_none() {
                    self.visit(&part);
                }
            }
        }
    }

    impl<'pr> Visit<'pr> for NonAsciiValue {
        fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
            self.heredoc(node.opening_loc(), node.closing_loc());
            self.check(node.unescaped(), node.is_forced_utf8_encoding());
        }

        fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
            self.heredoc(Some(node.opening_loc()), Some(node.closing_loc()));
            self.check(node.unescaped(), node.is_forced_utf8_encoding());
        }

        fn visit_interpolated_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedStringNode<'pr>,
        ) {
            self.heredoc(node.opening_loc(), node.closing_loc());
            ruby_prism::visit_interpolated_string_node(self, node);
        }

        fn visit_interpolated_x_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedXStringNode<'pr>,
        ) {
            self.heredoc(Some(node.opening_loc()), Some(node.closing_loc()));
            ruby_prism::visit_interpolated_x_string_node(self, node);
        }

        fn visit_symbol_node(&mut self, node: &ruby_prism::SymbolNode<'pr>) {
            self.check(node.unescaped(), node.is_forced_utf8_encoding());
        }

        fn visit_interpolated_regular_expression_node(
            &mut self,
            node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
        ) {
            self.regexp_parts(node.parts());
        }

        fn visit_interpolated_match_last_line_node(
            &mut self,
            node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
        ) {
            self.regexp_parts(node.parts());
        }
    }

    fn options(parser: Parser, magic: bool) -> ruby_prism::ParseOptions {
        let opts = ruby_prism::Options::default().version(parser.version);
        if magic {
            opts.build()
        } else {
            opts.encoding("UTF-8").encoding_locked(true).build()
        }
    }

    fn comment_ranges(parse: &ruby_prism::ParseResult<'_>) -> Vec<(usize, usize)> {
        let mut v: Vec<(usize, usize)> = parse
            .comments()
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        v.sort_unstable();
        v
    }

    /// A normalized tree: node kind, a hash of the node's own source text
    /// (without whitespace and comments), children.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Tree {
        kind: u64,
        text: u64,
        children: Vec<Tree>,
    }

    /// Statements and parentheses: Parser's `begin`.
    const SEQ: u64 = 1;
    const AND: u64 = 2;
    const OR: u64 = 3;
    const PIN: u64 = 4;

    /// The normalized tree of `text` (`None` unless it parses without
    /// errors): the whole program, or with `single` its only top-level node.
    pub fn tree(text: &[u8], parser: Parser, single: bool, magic: bool) -> Option<Tree> {
        let opts = options(parser, magic);
        let parse = ruby_prism::parse_with_options(text, &opts);
        if parse.errors().next().is_some() {
            return None;
        }
        let root = parse.node();
        let mut b = Builder::new(text, comment_ranges(&parse), parser.whitequark);
        if single {
            let program = root.as_program_node()?;
            let body: Vec<Node<'_>> = program.statements().body().iter().collect();
            if body.len() != 1 {
                return None;
            }
            b.visit(&body[0]);
        } else {
            b.visit(&root);
        }
        b.out
    }

    struct ScopeFinder<'a> {
        buffer: &'a [u8],
        comments: Vec<(usize, usize)>,
        wanted: &'a HashMap<(usize, usize), (usize, usize)>,
        found: HashMap<(usize, usize), Tree>,
        whitequark: bool,
    }

    impl<'pr> Visit<'pr> for ScopeFinder<'_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            let l = node.location();
            let r = (l.start() as usize, l.end() as usize);
            if self.wanted.contains_key(&r)
                && !self.found.contains_key(&r)
                && (node.as_def_node().is_some()
                    || node.as_class_node().is_some()
                    || node.as_module_node().is_some()
                    || node.as_singleton_class_node().is_some())
            {
                let mut b = Builder::new(self.buffer, self.comments.clone(), self.whitequark);
                b.visit(&node);
                if let Some(t) = b.out {
                    self.found.insert(r, t);
                }
            }
        }
    }

    struct Frame {
        start: usize,
        end: usize,
        kind: u64,
        line: Option<i32>,
        covered: Vec<(usize, usize)>,
        extra: Vec<(usize, usize)>,
        children: Vec<Tree>,
        /// See [`sign_fold_depth`].
        fold: usize,
    }

    struct Builder<'a> {
        src: &'a [u8],
        comments: Vec<(usize, usize)>,
        whitequark: bool,
        frames: Vec<Frame>,
        hooks: Vec<bool>,
        out: Option<Tree>,
    }

    impl<'a> Builder<'a> {
        fn new(src: &'a [u8], comments: Vec<(usize, usize)>, whitequark: bool) -> Builder<'a> {
            Builder {
                src,
                comments,
                whitequark,
                frames: vec![],
                hooks: vec![],
                out: None,
            }
        }

        fn enter(&mut self, node: Node<'_>) {
            let loc = node.location();
            let kind =
                if node.as_parentheses_node().is_some() || node.as_statements_node().is_some() {
                    SEQ
                } else if node.as_and_node().is_some() {
                    AND
                } else if node.as_or_node().is_some() {
                    OR
                } else if node.as_pinned_expression_node().is_some()
                    || node.as_pinned_variable_node().is_some()
                {
                    PIN
                } else {
                    let mut h = DefaultHasher::new();
                    std::mem::discriminant(&node).hash(&mut h);
                    h.finish() | 8
                };
            let line = node.as_source_line_node().map(|_| loc.start_line());
            // A heredoc's body and terminator lie outside its range: they
            // belong to it (not to whichever ancestor's text holds them).
            let span = |l: ruby_prism::Location<'_>| (l.start() as usize, l.end() as usize);
            let mut extra = vec![];
            if super::is_heredoc(&node) {
                if let Some(s) = node.as_string_node() {
                    extra.push((
                        span(s.content_loc()).0,
                        s.closing_loc().map_or(0, |c| span(c).1),
                    ));
                } else if let Some(s) = node.as_x_string_node() {
                    extra.push((span(s.content_loc()).0, span(s.closing_loc()).1));
                } else if let Some(s) = node.as_interpolated_string_node() {
                    if let Some(c) = s.closing_loc() {
                        extra.push(span(c));
                    }
                } else if let Some(s) = node.as_interpolated_x_string_node() {
                    extra.push(span(s.closing_loc()));
                }
            }
            extra.retain(|&(a, b)| a < b);
            // Implicit block parameters span the whole block.
            let implicit = node.as_numbered_parameters_node().is_some()
                || node.as_it_parameters_node().is_some();
            let start = loc.start() as usize;
            let fold = if self.whitequark {
                node.as_call_node().map_or(0, |c| sign_fold_depth(&c))
            } else {
                0
            };
            self.frames.push(Frame {
                start,
                end: if implicit { start } else { loc.end() as usize },
                kind,
                line,
                covered: extra.clone(),
                extra,
                children: vec![],
                fold,
            });
        }

        /// Hashes `src[a..b]` without the comments and whitespace in it.
        fn hash_text(&self, h: &mut DefaultHasher, a: usize, b: usize) {
            let mut cursor = a;
            let mut i = self.comments.partition_point(|c| c.1 <= a);
            let put = |h: &mut DefaultHasher, x: usize, y: usize| {
                for &c in &self.src[x..y] {
                    if !matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c | b'\\') {
                        h.write_u8(c);
                    }
                }
            };
            while i < self.comments.len() && self.comments[i].0 < b {
                let (cs, ce) = self.comments[i];
                if cs > cursor {
                    put(h, cursor, cs);
                }
                cursor = cursor.max(ce.min(b));
                i += 1;
            }
            if cursor < b {
                put(h, cursor, b);
            }
        }

        fn leave(&mut self) {
            let Some(mut f) = self.frames.pop() else {
                return;
            };
            let text = if f.kind > PIN {
                let mut h = DefaultHasher::new();
                f.line.hash(&mut h);
                for &(a, b) in &f.extra {
                    self.hash_text(&mut h, a, b);
                }
                f.covered.sort_unstable();
                let mut cursor = f.start;
                for &(s, e) in &f.covered {
                    let s = s.clamp(f.start, f.end);
                    let e = e.clamp(f.start, f.end);
                    if s > cursor {
                        self.hash_text(&mut h, cursor, s);
                    }
                    cursor = cursor.max(e);
                }
                if cursor < f.end {
                    self.hash_text(&mut h, cursor, f.end);
                }
                h.finish()
            } else {
                0
            };
            let mut t = normalize(Tree {
                kind: f.kind,
                text,
                children: std::mem::take(&mut f.children),
            });
            if f.fold > 0 {
                t = sink_sign(t, f.fold);
            }
            match self.frames.last_mut() {
                Some(parent) => {
                    parent.covered.push((f.start, f.end));
                    parent.covered.extend(
                        f.covered
                            .into_iter()
                            .filter(|&(s, e)| s < f.start || e > f.end),
                    );
                    parent.children.push(t);
                }
                None => self.out = Some(t),
            }
        }
    }

    /// parser_whitequark lexes `- 1` as one literal also when a call chain
    /// follows: `- 1.abs` is `(send (int -1) :abs)`, where Prism has
    /// `-(1.abs)`. For a `-@`/`+@` call over such a chain, the number of
    /// postfix calls (`.m`, `&.m`, `::m`, `[]`) between the sign and the
    /// unsigned numeric literal at its root (0: not such a chain).
    fn sign_fold_depth(call: &ruby_prism::CallNode<'_>) -> usize {
        if !matches!(call.name().as_slice(), b"-@" | b"+@")
            || call.call_operator_loc().is_some()
            || call.arguments().is_some()
            || call.block().is_some()
        {
            return 0;
        }
        let Some(mut cur) = call.receiver() else {
            return 0;
        };
        let mut depth = 0;
        loop {
            if let Some(c) = cur.as_call_node() {
                let postfix = c.call_operator_loc().is_some()
                    || (c.name().as_slice() == b"[]"
                        && c.opening_loc().is_some_and(|o| o.as_slice() == b"["));
                match c.receiver() {
                    Some(r) if postfix => {
                        depth += 1;
                        cur = r;
                    }
                    _ => return 0,
                }
            } else {
                let numeric = cur.as_integer_node().is_some()
                    || cur.as_float_node().is_some()
                    || cur.as_rational_node().is_some()
                    || cur.as_imaginary_node().is_some();
                let unsigned = cur
                    .location()
                    .as_slice()
                    .first()
                    .is_some_and(u8::is_ascii_digit);
                return if numeric && unsigned { depth } else { 0 };
            }
        }
    }

    /// Moves the sign at the top of `t` down `depth` receivers, onto the
    /// literal (each call's receiver is its first child).
    fn sink_sign(t: Tree, depth: usize) -> Tree {
        let Tree {
            kind,
            text,
            mut children,
        } = t;
        if children.len() != 1 {
            return Tree {
                kind,
                text,
                children,
            };
        }
        let mut chain = children.pop().unwrap();
        let mut links = vec![];
        for _ in 0..depth {
            if chain.children.is_empty() {
                break;
            }
            let recv = chain.children.remove(0);
            links.push(chain);
            chain = recv;
        }
        let mut out = Tree {
            kind,
            text,
            children: vec![chain],
        };
        while let Some(mut link) = links.pop() {
            link.children.insert(0, out);
            out = link;
        }
        out
    }

    /// `normalize_reparsed_ast` on a node whose children are normalized.
    fn normalize(t: Tree) -> Tree {
        if t.kind == SEQ {
            let mut children = Vec::with_capacity(t.children.len());
            for c in t.children {
                if c.kind == SEQ {
                    children.extend(c.children);
                } else {
                    children.push(c);
                }
            }
            if children.len() == 1 {
                return children.pop().unwrap();
            }
            return Tree {
                kind: SEQ,
                text: 0,
                children,
            };
        }
        rotate(t)
    }

    /// `rotate_same_operator`.
    fn rotate(t: Tree) -> Tree {
        if !(t.kind == AND || t.kind == OR) || t.children.len() != 2 || t.children[1].kind != t.kind
        {
            return t;
        }
        let kind = t.kind;
        let mut it = t.children.into_iter();
        let lhs = it.next().unwrap();
        let right = it.next().unwrap();
        if right.children.len() != 2 {
            return Tree {
                kind,
                text: 0,
                children: vec![lhs, right],
            };
        }
        let mut rit = right.children.into_iter();
        let (rl, rr) = (rit.next().unwrap(), rit.next().unwrap());
        let rotated_left = rotate(Tree {
            kind,
            text: 0,
            children: vec![lhs, rl],
        });
        rotate(Tree {
            kind,
            text: 0,
            children: vec![rotated_left, rr],
        })
    }

    macro_rules! typed_visits {
        ($($m:ident, $t:ident;)*) => {$(
            fn $m(&mut self, node: &ruby_prism::$t<'pr>) {
                self.enter(node.as_node());
                ruby_prism::$m(self, node);
                self.leave();
            }
        )*};
    }

    impl<'pr> Visit<'pr> for Builder<'_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            let own = !super::typed(&node);
            self.hooks.push(own);
            if own {
                self.enter(node);
            }
        }

        fn visit_branch_node_leave(&mut self) {
            if self.hooks.pop() == Some(true) {
                self.leave();
            }
        }

        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            let own = !super::typed(&node);
            self.hooks.push(own);
            if own {
                self.enter(node);
            }
        }

        fn visit_leaf_node_leave(&mut self) {
            if self.hooks.pop() == Some(true) {
                self.leave();
            }
        }

        typed_visits! {
            visit_arguments_node, ArgumentsNode;
            visit_block_argument_node, BlockArgumentNode;
            visit_block_node, BlockNode;
            visit_call_node, CallNode;
            visit_constant_path_node, ConstantPathNode;
            visit_else_node, ElseNode;
            visit_ensure_node, EnsureNode;
            visit_local_variable_target_node, LocalVariableTargetNode;
            visit_parameters_node, ParametersNode;
            visit_rescue_node, RescueNode;
            visit_splat_node, SplatNode;
            visit_statements_node, StatementsNode;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Parser;
    use super::reparse::tree;

    const P34: Parser = Parser {
        version: ruby_prism::Version::CRuby3_4,
        whitequark: false,
        target: 3.4,
    };

    fn same(a: &str, b: &str) -> bool {
        let (x, y) = (
            tree(a.as_bytes(), P34, false, false),
            tree(b.as_bytes(), P34, false, false),
        );
        x.is_some() && x == y
    }

    #[test]
    fn trees_ignore_redundant_parentheses() {
        assert!(same("x = (1)\n", "x = 1\n"));
        assert!(same("x do\n  (_1; bar)\nend\n", "x do\n  _1; bar\nend\n"));
        assert!(same("def x; (a; b); end\n", "def x; a; b; end\n"));
        assert!(same("a && (b && c)\n", "a && b && c\n"));
        assert!(same("a = 1\nx in ^(a)\n", "a = 1\nx in ^a\n"));
        assert!(same("\"#{(a)}\"\n", "\"#{a}\"\n"));
        assert!(same(
            "x = (<<-S\n  foo\nS\n).strip\n",
            "x = <<-S\n  foo\nS\n.strip\n"
        ));
        assert!(same("[ (1) ]\n", "[ 1]\n"));
    }

    #[test]
    fn trees_see_changes() {
        assert!(!same("-(1).abs\n", "-1.abs\n"));
        assert!(!same("x = (a; b)\n", "x = a; b\n"));
        assert!(!same("a || (b && c)\n", "a || b && c && d\n"));
        assert!(!same("x = <<-S\n  foo\nS\n", "x = <<-S\n  bar\nS\n"));
        assert!(!same("a = 1\n", "a = 2\n"));
    }

    #[test]
    fn whitequark_folds_a_spaced_sign_into_a_chain_root() {
        let wq = Parser {
            version: ruby_prism::Version::CRuby3_3,
            whitequark: true,
            target: 3.3,
        };
        let t = |s: &str, p: Parser| tree(s.as_bytes(), p, false, false);
        assert_eq!(t("(- 1).abs\n", wq), t("- 1.abs\n", wq));
        assert_eq!(t("(- 1)[0].x\n", wq), t("- 1[0].x\n", wq));
        assert_ne!(t("(- 1).abs\n", P34), t("- 1.abs\n", P34));
        assert_ne!(t("(- a).abs\n", wq), t("- a.abs\n", wq));
    }
}
