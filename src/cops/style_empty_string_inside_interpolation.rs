//! `Style/EmptyStringInsideInterpolation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_interpolation` (the `Interpolation`
//! mixin) for every `begin` child of a `dstr`/`dsym`/`regexp`/`xstr`, i.e.
//! every Prism `EmbeddedStatementsNode`, and looks at its direct `if`
//! children (Prism `IfNode`/`UnlessNode` statements of the `#{}`):
//!
//! * `trailing_conditional`: a non-modifier conditional whose truthy branch
//!   (`if_branch`, source order for `unless`) is `nil` or an empty `str` is
//!   flagged with its `else_branch` as outcome (keyword `unless`), then one
//!   whose `else_branch` is empty with its `if_branch` (keyword `if`); the
//!   second offense at the same node is dropped. No offense when the
//!   outcome is missing or multiline. Correction: remove from the node's
//!   start to the outcome, replace from the outcome's end to the node's end
//!   with ` keyword condition`; skipped (offense not correctable) when the
//!   condition holds an interpolated non-modifier `if` with an empty branch.
//! * `ternary`: a modifier `if`/`unless` flags the whole `#{}` (once per
//!   interpolation); it is rewritten to `cond ? branch : ''` (a command call
//!   branch gets parentheses), unless a modifier conditional is interpolated
//!   somewhere inside it.
//!
//! Parser shapes: an empty heredoc or percent literal (`%q()`) is a `dstr`
//! (Prism `StringNode`), so neither is an empty `str`; an `elsif` ends at its last branch
//! (or `else`/`then`/condition), not at the shared `end`; a body of two or
//! more statements is a `begin` from the first to the last statement; a
//! call with a literal block is a `block` (not a command call), a `&blk`
//! is an argument.

use super::util::{line0, operator_method};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{EmbeddedStatementsNode, IfNode, Node, StatementsNode, UnlessNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/EmptyStringInsideInterpolation";

const MSG_TRAILING_CONDITIONAL: &str = "Do not use trailing conditionals in string interpolation.";
const MSG_TERNARY: &str = "Do not return empty strings in string interpolation.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyStringInsideInterpolation),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (g01-g02, both styles), src + default repos, rubocop spec suite (35 offenses), EnforcedStyle ternary and trailing_conditional on the default repos, edge cases (elsif/unless outcomes, nil/empty heredoc and %q() outcomes, multi-statement bodies, command calls with &./super/yield/&blk/block, setter/operator branches, nested interpolation in dsym/regexp/xstr, numblock/itblock, CRLF, ISO-8859-1, Shift_JIS, Ruby 2.7/3.4); unknown EnforcedStyle goes to the bridge",
};

pub struct EmptyStringInsideInterpolation;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    TrailingConditional,
    Ternary,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for EmptyStringInsideInterpolation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) {
            Some("trailing_conditional") => Style::TrailingConditional,
            Some("ternary") => Style::Ternary,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            file,
            style: self.style,
            seen: HashSet::new(),
            offenses: Vec::new(),
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

/// A Parser `if` node: `if`/`unless`/ternary/`elsif`.
enum Cond<'pr> {
    If(IfNode<'pr>),
    Unless(UnlessNode<'pr>),
}

/// A Parser branch of an `if`.
enum Branch<'pr> {
    /// A single node.
    Node(Node<'pr>),
    /// An implicit `begin` of two or more statements: its range.
    Begin(usize, usize),
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// A compound body as Parser builds it: nothing, the statement, or `begin`.
fn body(s: Option<StatementsNode<'_>>) -> Option<Branch<'_>> {
    let body: Vec<Node<'_>> = s?.body().iter().collect();
    match body.len() {
        0 => None,
        1 => Some(Branch::Node(body.into_iter().next().unwrap())),
        _ => Some(Branch::Begin(
            range(&body[0]).0,
            range(&body[body.len() - 1]).1,
        )),
    }
}

impl<'pr> Cond<'pr> {
    fn from_node(n: &Node<'pr>) -> Option<Cond<'pr>> {
        if let Some(i) = n.as_if_node() {
            return Some(Cond::If(i));
        }
        n.as_unless_node().map(Cond::Unless)
    }

    /// Parser's expression range.
    fn range(&self) -> (usize, usize) {
        match self {
            Cond::If(i) if is_elsif(i) => (i.location().start() as usize, elsif_end(i)),
            Cond::If(i) => range(&i.as_node()),
            Cond::Unless(u) => range(&u.as_node()),
        }
    }

    fn is_unless(&self) -> bool {
        matches!(self, Cond::Unless(_))
    }

    /// `modifier_form?`: an `if` or `unless` (not ternary, not `elsif`)
    /// without `end`.
    fn is_modifier(&self) -> bool {
        match self {
            Cond::If(i) => {
                i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
                    && i.end_keyword_loc().is_none()
            }
            Cond::Unless(u) => u.end_keyword_loc().is_none(),
        }
    }

    fn condition(&self) -> Node<'pr> {
        match self {
            Cond::If(i) => i.predicate(),
            Cond::Unless(u) => u.predicate(),
        }
    }

    fn if_branch(&self) -> Option<Branch<'pr>> {
        match self {
            Cond::If(i) => body(i.statements()),
            Cond::Unless(u) => body(u.statements()),
        }
    }

    fn else_branch(&self) -> Option<Branch<'pr>> {
        match self {
            Cond::If(i) => {
                let s = i.subsequent()?;
                if let Some(e) = s.as_else_node() {
                    body(e.statements())
                } else {
                    Some(Branch::Node(s))
                }
            }
            Cond::Unless(u) => body(u.else_clause()?.statements()),
        }
    }
}

fn is_elsif(n: &IfNode<'_>) -> bool {
    n.if_keyword_loc().is_some_and(|l| l.as_slice() == b"elsif")
}

/// The end of Parser's `elsif` expression (`condition_map` without an
/// `end` token): its `else` body, else `else`, the `then` body, `then` (or
/// a `;` in its place), or the condition.
fn elsif_end(n: &IfNode<'_>) -> usize {
    if let Some(s) = n.subsequent() {
        if let Some(e) = s.as_if_node() {
            return elsif_end(&e);
        }
        if let Some(e) = s.as_else_node() {
            if let Some(b) = body(e.statements()) {
                return branch_range(&b).1;
            }
            return e.else_keyword_loc().end() as usize;
        }
    }
    if let Some(b) = body(n.statements()) {
        return branch_range(&b).1;
    }
    let cond_end = n.predicate().location().end() as usize;
    // Prism gives an `elsif` without `then` the `then` of the `if` before
    // it; only a `then` after the condition is this one's.
    if let Some(t) = n
        .then_keyword_loc()
        .filter(|t| t.start() as usize >= cond_end)
    {
        return t.end() as usize;
    }
    // Parser's `then` token can be a `;` (a newline has no location).
    let src = n.location().as_slice();
    let base = n.location().start() as usize;
    let mut i = cond_end - base;
    while i < src.len() {
        match src[i] {
            b' ' | b'\t' | b'\x0b' | b'\x0c' => i += 1,
            b'\\' if src[i + 1..].starts_with(b"\n") => i += 2,
            b'\\' if src[i + 1..].starts_with(b"\r\n") => i += 3,
            b';' => return base + i + 1,
            _ => break,
        }
    }
    cond_end
}

fn branch_range(b: &Branch<'_>) -> (usize, usize) {
    match b {
        Branch::Node(n) => match n.as_if_node() {
            Some(i) if is_elsif(&i) => (i.location().start() as usize, elsif_end(&i)),
            _ => range(n),
        },
        Branch::Begin(s, e) => (*s, *e),
    }
}

/// `empty_branch_outcome?`: `nil` or an empty `str`.
fn empty_branch_outcome(b: &Option<Branch<'_>>) -> bool {
    let Some(Branch::Node(n)) = b else {
        return false;
    };
    if n.as_nil_node().is_some() {
        return true;
    }
    // Parser builds an empty heredoc or percent literal (`%q()`, `%()`,
    // even `%Q(\<newline>)`) as a `dstr`; `''`, `""` and `"\<newline>"`
    // are a `str`.
    n.as_string_node().is_some_and(|s| {
        s.unescaped().is_empty()
            && matches!(s.opening_loc().map(|o| o.as_slice()), Some(b"'" | b"\""))
    })
}

/// Whether some `#{}` among `node`'s descendants (not `node` itself, which
/// is never one here) holds a direct `if` child satisfying `pred`.
fn any_interpolated_if<'pr>(node: &Node<'pr>, pred: &dyn Fn(&Cond<'pr>) -> bool) -> bool {
    struct Finder<'f, 'pr> {
        pred: &'f dyn Fn(&Cond<'pr>) -> bool,
        found: bool,
    }
    impl<'pr> Visit<'pr> for Finder<'_, 'pr> {
        fn visit_embedded_statements_node(&mut self, node: &EmbeddedStatementsNode<'pr>) {
            if self.found {
                return;
            }
            if let Some(s) = node.statements()
                && s.body()
                    .iter()
                    .any(|c| Cond::from_node(&c).is_some_and(|c| (self.pred)(&c)))
            {
                self.found = true;
                return;
            }
            ruby_prism::visit_embedded_statements_node(self, node);
        }
    }
    let mut f = Finder { pred, found: false };
    f.visit(node);
    f.found
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    style: Style,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_embedded_statements_node(&mut self, node: &EmbeddedStatementsNode<'pr>) {
        self.on_interpolation(node);
        ruby_prism::visit_embedded_statements_node(self, node);
    }
}

impl Checker<'_, '_> {
    fn on_interpolation(&mut self, node: &EmbeddedStatementsNode<'_>) {
        let Some(stmts) = node.statements() else {
            return;
        };
        for child in stmts.body().iter() {
            let Some(cond) = Cond::from_node(&child) else {
                continue;
            };
            match self.style {
                Style::TrailingConditional => self.trailing_conditional_correction(&cond),
                Style::Ternary => self.ternary_correction(node, &cond),
            }
        }
    }

    fn trailing_conditional_correction(&mut self, cond: &Cond<'_>) {
        if cond.is_modifier() {
            return;
        }
        if empty_branch_outcome(&cond.if_branch()) {
            self.ternary_style_autocorrect(cond, cond.else_branch(), "unless");
        }
        if !empty_branch_outcome(&cond.else_branch()) {
            return;
        }
        self.ternary_style_autocorrect(cond, cond.if_branch(), "if");
    }

    fn ternary_style_autocorrect(
        &mut self,
        cond: &Cond<'_>,
        outcome: Option<Branch<'_>>,
        keyword: &str,
    ) {
        let Some(outcome) = outcome else {
            return;
        };
        let src = self.file.source;
        let (ob, oe) = branch_range(&outcome);
        if line0(src, oe) > line0(src, ob) {
            return;
        }
        let (nb, ne) = cond.range();
        if !self.seen.insert((nb, ne)) {
            return;
        }
        let edits = if empty_string_conditional_in_condition(cond) {
            None
        } else {
            let (cb, ce) = range(&cond.condition());
            let replacement = format!(" {keyword} {}", src.text(cb, ce));
            Some(vec![
                Edit {
                    begin: nb,
                    end: ob,
                    replacement: Vec::new(),
                    replacement_json: None,
                },
                Edit {
                    begin: oe,
                    end: ne,
                    replacement: replacement.into_bytes(),
                    replacement_json: None,
                },
            ])
        };
        self.add(nb, ne, MSG_TERNARY, edits);
    }

    fn ternary_correction(&mut self, node: &EmbeddedStatementsNode<'_>, cond: &Cond<'_>) {
        if !cond.is_modifier() {
            return;
        }
        let (b, e) = range(&node.as_node());
        if !self.seen.insert((b, e)) {
            return;
        }
        let edits = if nested_trailing_conditional(cond) {
            None
        } else {
            Some(vec![self.autocorrect_to_ternary(cond)])
        };
        self.add(b, e, MSG_TRAILING_CONDITIONAL, edits);
    }

    fn autocorrect_to_ternary(&self, cond: &Cond<'_>) -> Edit {
        let src = self.file.source;
        let (cb, ce) = range(&cond.condition());
        let condition = src.text(cb, ce);
        let branch = match cond.if_branch() {
            Some(b) => self.ternary_branch_source(&b),
            None => String::new(),
        };
        let outcomes = if cond.is_unless() {
            format!("'' : {branch}")
        } else {
            format!("{branch} : ''")
        };
        let (nb, ne) = cond.range();
        Edit {
            begin: nb,
            end: ne,
            replacement: format!("{condition} ? {outcomes}").into_bytes(),
            replacement_json: None,
        }
    }

    fn ternary_branch_source(&self, branch: &Branch<'_>) -> String {
        let src = self.file.source;
        let (bb, be) = branch_range(branch);
        let Branch::Node(n) = branch else {
            return src.text(bb, be).into_owned();
        };
        let Some((first, last)) = command_call_args(n) else {
            return src.text(bb, be).into_owned();
        };
        let args_begin = first.0;
        let args_end = last.1.max(first.1);
        let method = src.text(bb, args_begin);
        let method = method.trim_end_matches(['\0', '\t', '\n', '\x0b', '\x0c', '\r', ' ']);
        format!("{method}({})", src.text(args_begin, args_end))
    }

    fn add(&mut self, begin: usize, end: usize, message: &str, edits: Option<Vec<Edit>>) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: edits.is_some(),
            edits: edits.unwrap_or_default(),
            ..Default::default()
        });
    }
}

/// `command_call?`: a `send`/`csend` (not an operator or setter method),
/// `super` or `yield` with arguments and no parentheses. Returns the
/// ranges of its first and last Parser arguments.
fn command_call_args(n: &Node<'_>) -> Option<((usize, usize), (usize, usize))> {
    let (args, block, paren) = if let Some(c) = n.as_call_node() {
        if c.block().is_some_and(|b| b.as_block_node().is_some()) {
            return None;
        }
        if operator_method(c.name().as_slice()) || c.is_attribute_write() {
            return None;
        }
        let paren = c.closing_loc().is_some_and(|l| l.as_slice() == b")");
        (c.arguments(), c.block(), paren)
    } else if let Some(s) = n.as_super_node() {
        if s.block().is_some_and(|b| b.as_block_node().is_some()) {
            return None;
        }
        (s.arguments(), s.block(), s.rparen_loc().is_some())
    } else {
        let y = n.as_yield_node()?;
        (y.arguments(), None, y.rparen_loc().is_some())
    };
    let mut list: Vec<(usize, usize)> = args
        .map(|a| a.arguments().iter().map(|x| range(&x)).collect())
        .unwrap_or_default();
    if let Some(b) = block {
        list.push(range(&b));
    }
    if list.is_empty() || paren {
        return None;
    }
    Some((list[0], list[list.len() - 1]))
}

/// `nested_trailing_conditional?`: a modifier `if` interpolated inside.
fn nested_trailing_conditional(cond: &Cond<'_>) -> bool {
    let node = match cond {
        Cond::If(i) => i.as_node(),
        Cond::Unless(u) => u.as_node(),
    };
    // The node itself is a direct child of the outer `#{}`, which the
    // finder (starting at the node) never visits.
    any_interpolated_if(&node, &|c| c.is_modifier())
}

/// `empty_string_conditional_in_condition?`: an interpolated non-modifier
/// `if` with an empty branch inside the condition.
fn empty_string_conditional_in_condition(cond: &Cond<'_>) -> bool {
    any_interpolated_if(&cond.condition(), &|c| {
        !c.is_modifier()
            && (empty_branch_outcome(&c.if_branch()) || empty_branch_outcome(&c.else_branch()))
    })
}
