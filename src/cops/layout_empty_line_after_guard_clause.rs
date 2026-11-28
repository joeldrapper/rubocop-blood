//! `Layout/EmptyLineAfterGuardClause` (rubocop 1.92.3).
//!
//! Upstream's `on_if` over Prism's `IfNode`s and `UnlessNode`s. It only
//! reports an `if` whose Parser parent is a `begin`/`kwbegin` and that has a
//! right sibling, i.e. a statement of a Prism `StatementsNode` with two or
//! more statements that is not the last one (a lone statement of a `begin`,
//! `(...)` or `"#{...}"` has no right sibling), so the walk looks only there.
//! An `elsif` and a pattern guard (`in x if y`, Parser's `if_guard`) never
//! are.
//!
//! The Parser view upstream reads (`if_branch`, `guard_clause?`,
//! `children.first`/`.last`, `arguments`, `receiver`, `begin` unwrapping) is
//! rebuilt from Prism: a `StatementsNode` of two or more statements, a
//! `ParenthesesNode` and an `EmbeddedStatementsNode` stand for a Parser
//! `begin`; a call with a literal block, a lambda and a `def` answer
//! `arguments` with nothing that can hold a heredoc (Parser `args`). Values
//! that are no node in Parser (a method name, a literal's value) are `None`,
//! as `nil` behaves the same in every helper.
//!
//! Upstream quirks kept:
//! - `last_heredoc_argument` unwraps a `begin` to its *first* child, takes
//!   only `return`'s first parenthesized argument group
//!   (`WrappedArguments`), never looks into hashes, arrays or splats, and an
//!   `or` branch (`foo(<<~X) or return if y`) is searched from its right
//!   side only, so its heredoc is missed and the offense goes on the whole
//!   `if` (the correction then inserts into the heredoc body).
//! - The line checked after a heredoc is the `if`'s last line plus the
//!   heredoc body's line count plus one, whichever heredoc was found.
//! - Any comment starting on the next line counts, trailing ones included,
//!   when it is an enabling directive or a SimpleCov marker.
//! - `processed_source[line]` past the end (after `__END__` or EOF) is
//!   `nil.blank?`: the `NoMethodError` is reproduced, as is
//!   `nil.and_type?` for a nested `if` argument with an empty branch.

use super::FileContext;
use crate::directives::{Comment, DirectiveComment};
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};
use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLineAfterGuardClause),
    status: super::Status::Ported,
    notes: "",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/EmptyLineAfterGuardClause";
const MSG: &str = "Add empty line after guard clause.";

/// `SIMPLECOV_COMMENT_PATTERN`.
static SIMPLECOV_RE: LazyLock<regex::bytes::Regex> = LazyLock::new(|| {
    regex::bytes::Regex::new(r"(?-u)\A#\s*(?::nocov:|simplecov\s*:\s*(?:disable|enable)(?u:\b))")
        .expect("simplecov regex")
});

/// The native-cop hook.
pub struct EmptyLineAfterGuardClause;

struct Cfg;

impl super::NativeCop for EmptyLineAfterGuardClause {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let mut comments = HashMap::new();
        let idx = file.source.line_index();
        for c in crate::directives::comments(file.parse) {
            comments.insert(idx.line_of(c.begin), c);
        }
        let mut checker = Checker {
            file,
            raw: &file.source.raw,
            comments,
            offenses: Vec::new(),
            seen: HashSet::new(),
            cut: OnceCell::new(),
        };
        checker.visit(&file.parse.node());
        checker.offenses
    }
}

/// `nil.blank?` or `nil.and_type?`: upstream's callback raises.
struct NilError(&'static str);

struct Checker<'a, 'f> {
    file: &'a FileContext<'f>,
    raw: &'a [u8],
    /// `processed_source.comment_at_line`, by 0-based line.
    comments: HashMap<usize, Comment>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
    /// Where `processed_source.lines` stops (`trim_lines_after_data_marker`).
    cut: OnceCell<Option<usize>>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let body: Vec<Node<'pr>> = node.body().iter().collect();
        if body.len() >= 2 {
            for pair in body.windows(2) {
                if is_if(&pair[0]) {
                    self.on_if(&pair[0], &pair[1]);
                }
            }
        }
        ruby_prism::visit_statements_node(self, node);
    }
}

impl<'a> Checker<'a, '_> {
    fn line0(&self, byte: usize) -> usize {
        self.file.source.line_index().line_of(byte)
    }

    /// Parser's `last_line`: the line of `end_pos`.
    fn last_line0(&self, node: &Node<'_>) -> usize {
        self.line0(node.location().end() as usize)
    }

    fn first_line0(&self, node: &Node<'_>) -> usize {
        self.line0(node.location().start() as usize)
    }

    fn single_line(&self, node: &Node<'_>) -> bool {
        self.first_line0(node) == self.last_line0(node)
    }

    fn on_if(&mut self, node: &Node<'_>, sibling: &Node<'_>) {
        // `correct_style?`
        let Some(branch) = if_branch(node) else {
            return;
        };
        if !self.guard_clause(&branch) {
            return;
        }
        if is_if(sibling) && self.contains_guard_clause(sibling) {
            return;
        }
        // `multiple_statements_on_line?`
        let last0 = self.last_line0(node);
        if last0 == self.first_line0(sibling) {
            return;
        }
        if modifier_form(node) {
            match self.last_heredoc_argument(Some(dup(node))) {
                Err(e) => return self.nil_error(node, e),
                Ok(Some(heredoc)) => {
                    let (body_first0, term0) = self.heredoc_lines(&heredoc);
                    // `heredoc_line` (1-based) is the index checked.
                    let line = last0 + 1 + (term0 - body_first0) + 1;
                    match self.next_line_empty_or_allowed_directive_comment(line) {
                        Err(e) => return self.nil_error(node, e),
                        Ok(true) => return,
                        Ok(false) => {}
                    }
                    let begin = self.file.source.line_index().line_start(term0);
                    let end = self.content_end(term0);
                    let range = (self.line_start_of(body_first0), end);
                    return self.add_offense(begin, end, range, term0 + 1);
                }
                Ok(None) => {}
            }
        }
        match self.next_line_empty_or_allowed_directive_comment(last0 + 1) {
            Err(e) => return self.nil_error(node, e),
            Ok(true) => return,
            Ok(false) => {}
        }
        let (begin, end) = offense_location(node);
        let start = node.location().start() as usize;
        let range = (
            self.line_start_of(self.line0(start)),
            self.content_end(last0),
        );
        self.add_offense(begin, end, range, last0 + 1);
    }

    fn line_start_of(&self, line0: usize) -> usize {
        self.file.source.line_index().line_start(line0)
    }

    /// `guard_clause?`: the node (the right side of an `and`/`or`) is a
    /// single-line `raise`/`fail`/`return`/`break`/`next`.
    fn guard_clause(&self, node: &Node<'_>) -> bool {
        let node = operator_rhs(node).unwrap_or_else(|| dup(node));
        guard_clause_branch(&node) && self.single_line(&node)
    }

    fn contains_guard_clause(&self, node: &Node<'_>) -> bool {
        let Some(branch) = if_branch(node) else {
            return false;
        };
        self.guard_clause(&branch) || guard_clause_branch(&branch)
    }

    /// `next_line_empty_or_allowed_directive_comment?(line)`, with `line`
    /// the 0-based index of the line after the guard clause.
    fn next_line_empty_or_allowed_directive_comment(&self, line: usize) -> Result<bool, NilError> {
        if self.next_line_empty(line)? {
            return Ok(true);
        }
        Ok(self.allowed_directive_comment(line).is_some() && self.next_line_empty(line + 1)?)
    }

    /// `processed_source[line].blank?`.
    fn next_line_empty(&self, line: usize) -> Result<bool, NilError> {
        let text = self.line(line).ok_or(NilError("blank?"))?;
        Ok(text
            .iter()
            .all(|b| matches!(b, b'\0' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')))
    }

    /// `next_line_allowed_directive_comment?` for the 0-based `line0`: the
    /// comment starting there, if it enables cops or is a SimpleCov marker.
    fn allowed_directive_comment(&self, line0: usize) -> Option<Comment> {
        let c = *self.comments.get(&line0)?;
        let text = c.text(self.raw);
        let enabled = DirectiveComment::new(Some(c), text.to_vec(), line0 as i64 + 1).enabled();
        (enabled || SIMPLECOV_RE.is_match(text)).then_some(c)
    }

    /// `processed_source[ix]`: `Buffer#source_lines`, cut at the first
    /// `__END__` line after the last token's line.
    fn line(&self, ix: usize) -> Option<Cow<'_, [u8]>> {
        let src = self.file.source;
        if ix >= src.line_count() {
            return None;
        }
        let cut = *self.cut.get_or_init(|| {
            let count = src.line_count();
            let data = |i: &usize| src.line_bytes(*i).as_ref() == b"__END__";
            (0..count).find(data)?;
            let tokens = self.file.tokens();
            let last = tokens.as_slice().last().map_or(count, |t| tokens.line(t));
            (last..count).find(data)
        });
        if cut.is_some_and(|c| ix >= c) {
            return None;
        }
        Some(src.line_bytes(ix))
    }

    /// The end of the 0-based line's text as `Buffer#source_line` has it
    /// (before the line break, and before one CR that `chomp` removes).
    fn content_end(&self, line0: usize) -> usize {
        let idx = self.file.source.line_index();
        let raw = self.raw;
        let start = idx.line_start(line0);
        let mut end = if line0 + 1 < idx.line_count() {
            let mut e = idx.line_start(line0 + 1) - 1;
            if e > start && raw[e - 1] == b'\r' {
                e -= 1;
            }
            e
        } else {
            raw.len()
        };
        if end > start && raw[end - 1] == b'\r' {
            end -= 1;
        }
        end
    }

    /// The 0-based lines of a heredoc's `heredoc_body` begin and of its
    /// terminator (where `heredoc_body` ends).
    fn heredoc_lines(&self, node: &Node<'_>) -> (usize, usize) {
        let (body, closing) = if let Some(s) = node.as_string_node() {
            (
                Some(s.content_loc().start()),
                s.closing_loc().map(|c| c.start()),
            )
        } else if let Some(s) = node.as_interpolated_string_node() {
            (
                s.parts().iter().next().map(|p| p.location().start()),
                s.closing_loc().map(|c| c.start()),
            )
        } else if let Some(s) = node.as_x_string_node() {
            (Some(s.content_loc().start()), Some(s.closing_loc().start()))
        } else if let Some(s) = node.as_interpolated_x_string_node() {
            (
                s.parts().iter().next().map(|p| p.location().start()),
                Some(s.closing_loc().start()),
            )
        } else {
            (None, None)
        };
        let closing = closing.unwrap_or(node.location().end()) as usize;
        let body = body.map_or(closing, |b| b as usize);
        (self.line0(body), self.line0(closing))
    }

    /// `last_heredoc_argument`.
    fn last_heredoc_argument<'pr>(
        &self,
        node: Option<Node<'pr>>,
    ) -> Result<Option<Node<'pr>>, NilError> {
        let mut n = self.last_heredoc_argument_node(node)?;
        while let Some(b) = n.as_ref().filter(|b| is_begin(b)) {
            n = begin_first(b);
        }
        let Some(n) = n else {
            return Ok(None);
        };
        if heredoc(&n) {
            return Ok(Some(n));
        }
        let Some((args, receiver)) = arguments_and_receiver(&n) else {
            return Ok(None);
        };
        for arg in args {
            if let Some(found) = self.last_heredoc_argument(Some(arg))? {
                return Ok(Some(found));
            }
        }
        match receiver {
            Some(r) => self.last_heredoc_argument(r),
            None => Ok(None),
        }
    }

    /// `last_heredoc_argument_node`.
    fn last_heredoc_argument_node<'pr>(
        &self,
        node: Option<Node<'pr>>,
    ) -> Result<Option<Node<'pr>>, NilError> {
        let Some(node) = node else {
            return Ok(None);
        };
        if !is_if(&node) {
            return Ok(Some(node));
        }
        let branch = if_branch(&node).ok_or(NilError("and_type?"))?;
        if let Some(and) = branch.as_and_node() {
            return Ok(Some(and.left()));
        }
        let condition = predicate(&node);
        if heredoc_in_descendants(&condition) {
            return Ok(Some(condition));
        }
        Ok(last_child(&branch))
    }

    fn add_offense(&mut self, begin: usize, end: usize, range: (usize, usize), next0: usize) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        // `autocorrect`: after the whole lines, or after an allowed
        // directive comment on the next line.
        let (rb, re) = match self.allowed_directive_comment(next0) {
            Some(c) => (c.begin, c.end),
            None => range,
        };
        let mut corrector = crate::corrector::Corrector::new(self.raw.len());
        let ok = corrector.insert_after(rb, re, b"\n".to_vec()).is_ok();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: ok.then_some(corrector),
            ..Default::default()
        });
    }

    fn nil_error(&self, node: &Node<'_>, e: NilError) {
        let start = node.location().start() as usize;
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(super::util::line0(self.file.source, start) as u64 + 1),
            column: Some(super::util::column(self.file.source, start) as u64),
            class: "NoMethodError".into(),
            message: format!("undefined method `{}' for nil", e.0),
        });
    }
}

fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the
    // parse result's lifetime, and has no `Drop` impl; a bitwise copy is
    // just another handle to the same node.
    unsafe { std::ptr::read(n) }
}

/// A Parser `if`: `if`/`elsif`/ternary/modifier `IfNode`s and `UnlessNode`s.
fn is_if(node: &Node<'_>) -> bool {
    node.as_if_node().is_some() || node.as_unless_node().is_some()
}

fn predicate<'pr>(node: &Node<'pr>) -> Node<'pr> {
    match node.as_if_node() {
        Some(n) => n.predicate(),
        None => node.as_unless_node().expect("unless").predicate(),
    }
}

/// `IfNode#if_branch` (the truthy branch, normalized for `unless`).
fn if_branch<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let stmts = match node.as_if_node() {
        Some(n) => n.statements(),
        None => node.as_unless_node()?.statements(),
    };
    body(stmts)
}

/// The Parser node a body becomes: nothing, its one statement, or a `begin`
/// (the `StatementsNode` itself).
fn body<'pr>(stmts: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let stmts = stmts?;
    let body = stmts.body();
    match body.len() {
        0 => None,
        1 => body.iter().next(),
        _ => Some(stmts.as_node()),
    }
}

/// A Parser body from an optional Prism body node.
fn body_node<'pr>(node: Option<Node<'pr>>) -> Option<Node<'pr>> {
    let node = node?;
    match node.as_statements_node() {
        Some(s) => body(Some(s)),
        None => Some(node),
    }
}

/// `IfNode#modifier_form?`: `if`/`unless` without `end` (not a ternary).
fn modifier_form(node: &Node<'_>) -> bool {
    if let Some(n) = node.as_if_node() {
        return n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
            && n.end_keyword_loc().is_none();
    }
    node.as_unless_node()
        .is_some_and(|n| n.end_keyword_loc().is_none())
}

/// `offense_location`: the `end` keyword, else the whole node.
fn offense_location(node: &Node<'_>) -> (usize, usize) {
    let end_kw = match node.as_if_node() {
        Some(n) => n.end_keyword_loc(),
        None => node.as_unless_node().and_then(|n| n.end_keyword_loc()),
    };
    let loc = end_kw.unwrap_or_else(|| node.location());
    (loc.start() as usize, loc.end() as usize)
}

/// The `rhs` of an `and`/`or` (`operator_keyword?`).
fn operator_rhs<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(n) = node.as_and_node() {
        return Some(n.right());
    }
    node.as_or_node().map(|n| n.right())
}

/// `{(send nil? {:raise :fail} ...) return break next}`.
fn guard_clause_branch(node: &Node<'_>) -> bool {
    if let Some(call) = node.as_call_node() {
        return call.receiver().is_none()
            && matches!(call.name().as_slice(), b"raise" | b"fail")
            && !call.block().is_some_and(|b| b.as_block_node().is_some());
    }
    node.as_return_node().is_some()
        || node.as_break_node().is_some()
        || node.as_next_node().is_some()
}

/// `StrNode#heredoc?`.
fn heredoc(node: &Node<'_>) -> bool {
    let opening = if let Some(s) = node.as_string_node() {
        s.opening_loc()
    } else if let Some(s) = node.as_interpolated_string_node() {
        s.opening_loc()
    } else if let Some(s) = node.as_x_string_node() {
        Some(s.opening_loc())
    } else if let Some(s) = node.as_interpolated_x_string_node() {
        Some(s.opening_loc())
    } else {
        None
    };
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

/// A node that is a Parser `begin`.
fn is_begin(node: &Node<'_>) -> bool {
    node.as_parentheses_node().is_some()
        || node.as_statements_node().is_some()
        || node.as_embedded_statements_node().is_some()
}

/// The statements of a Parser `begin`.
fn begin_children<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    let inner = if let Some(p) = node.as_parentheses_node() {
        p.body()
    } else if let Some(e) = node.as_embedded_statements_node() {
        e.statements().map(|s| s.as_node())
    } else {
        Some(dup(node))
    };
    match inner {
        None => vec![],
        Some(n) => match n.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![n],
        },
    }
}

/// A `begin`'s `children.first`.
fn begin_first<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    begin_children(node).into_iter().next()
}

/// The arguments of a node that responds to `arguments`, with its
/// `receiver` when it responds to that too.
#[allow(clippy::type_complexity)]
fn arguments_and_receiver<'pr>(
    node: &Node<'pr>,
) -> Option<(Vec<Node<'pr>>, Option<Option<Node<'pr>>>)> {
    if let Some(call) = node.as_call_node() {
        if call.block().is_some_and(|b| b.as_block_node().is_some()) {
            // A Parser `block`: its `args` hold no heredoc.
            return Some((vec![], None));
        }
        let args = super::util::parser_args(call.arguments(), call.block());
        return Some((args, Some(call.receiver())));
    }
    if node.as_lambda_node().is_some() {
        return Some((vec![], None));
    }
    if let Some(s) = node.as_super_node() {
        if s.block().is_some_and(|b| b.as_block_node().is_some()) {
            return Some((vec![], None));
        }
        let args = super::util::parser_args(s.arguments(), s.block());
        return Some((args, Some(None)));
    }
    if let Some(s) = node.as_forwarding_super_node() {
        if s.block().is_some() {
            return Some((vec![], None));
        }
        return Some((vec![], Some(None)));
    }
    if let Some(y) = node.as_yield_node() {
        let args = super::util::parser_args(y.arguments(), None);
        return Some((args, Some(None)));
    }
    if let Some(d) = node.as_defined_node() {
        return Some((vec![d.value()], Some(None)));
    }
    let wrapped = if let Some(r) = node.as_return_node() {
        Some(r.arguments())
    } else if let Some(b) = node.as_break_node() {
        Some(b.arguments())
    } else {
        node.as_next_node().map(|n| n.arguments())
    };
    if let Some(args) = wrapped {
        // `WrappedArguments`: a leading `begin`'s children, else all.
        let args: Vec<Node<'pr>> = args
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        return Some(match args.first() {
            Some(first) if first.as_parentheses_node().is_some() => (begin_children(first), None),
            _ => (args, None),
        });
    }
    if let Some(d) = node.as_def_node() {
        // `def`'s `children[-4]` is `nil`; `defs` has its receiver.
        return Some((vec![], Some(d.receiver())));
    }
    None
}

/// `children.last` of a Parser node, `None` when that is no node.
fn last_child<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(r) = operator_rhs(node) {
        return Some(r);
    }
    if let Some(call) = node.as_call_node() {
        if let Some(b) = call.block().and_then(|b| b.as_block_node()) {
            return body_node(b.body());
        }
        return super::util::parser_args(call.arguments(), call.block()).pop();
    }
    if let Some(l) = node.as_lambda_node() {
        return body_node(l.body());
    }
    if let Some(s) = node.as_super_node() {
        if let Some(b) = s.block().and_then(|b| b.as_block_node()) {
            return body_node(b.body());
        }
        return super::util::parser_args(s.arguments(), s.block()).pop();
    }
    let args = if let Some(r) = node.as_return_node() {
        Some(r.arguments())
    } else if let Some(b) = node.as_break_node() {
        Some(b.arguments())
    } else if let Some(n) = node.as_next_node() {
        Some(n.arguments())
    } else {
        node.as_yield_node().map(|y| y.arguments())
    };
    if let Some(args) = args {
        return args.and_then(|a| a.arguments().iter().last());
    }
    if let Some(d) = node.as_defined_node() {
        return Some(d.value());
    }
    if is_begin(node) {
        return begin_children(node).pop();
    }
    if let Some(a) = node.as_array_node() {
        return a.elements().iter().last();
    }
    if let Some(h) = node.as_hash_node() {
        return h.elements().iter().last();
    }
    if let Some(h) = node.as_keyword_hash_node() {
        return h.elements().iter().last();
    }
    if let Some(a) = node.as_assoc_node() {
        return Some(a.value());
    }
    if let Some(a) = node.as_assoc_splat_node() {
        return a.value();
    }
    if let Some(s) = node.as_splat_node() {
        return s.expression();
    }
    if let Some(n) = node.as_if_node() {
        return match n.subsequent() {
            None => None,
            Some(s) => match s.as_else_node() {
                Some(e) => body(e.statements()),
                None => Some(s),
            },
        };
    }
    if let Some(n) = node.as_unless_node() {
        return body(n.statements());
    }
    if let Some(s) = node.as_interpolated_string_node() {
        return s.parts().iter().last().map(dstr_part);
    }
    if let Some(s) = node.as_interpolated_x_string_node() {
        return s.parts().iter().last().map(dstr_part);
    }
    if let Some(w) = node.as_while_node() {
        return body(w.statements());
    }
    if let Some(w) = node.as_until_node() {
        return body(w.statements());
    }
    write_value(node)
}

/// A `dstr` part: `"#@a"` is the variable itself.
fn dstr_part(part: Node<'_>) -> Node<'_> {
    match part.as_embedded_variable_node() {
        Some(v) => v.variable(),
        None => part,
    }
}

/// The value of an assignment (the last child of Parser's `*asgn`).
fn write_value<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value {
        ($($m:ident),*) => {
            $(if let Some(n) = node.$m() {
                return Some(n.value());
            })*
        };
    }
    value!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_multi_write_node
    );
    None
}

/// `condition.descendants.any?(&:heredoc?)`.
fn heredoc_in_descendants(node: &Node<'_>) -> bool {
    struct Finder {
        root: (usize, usize),
        found: bool,
    }
    impl Finder {
        fn check(&mut self, node: &Node<'_>) {
            let loc = node.location();
            if (loc.start() as usize, loc.end() as usize) != self.root && heredoc(node) {
                self.found = true;
            }
        }
    }
    impl<'pr> Visit<'pr> for Finder {
        fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
            self.check(&node.as_node());
        }
        fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
            self.check(&node.as_node());
        }
        fn visit_interpolated_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedStringNode<'pr>,
        ) {
            self.check(&node.as_node());
            ruby_prism::visit_interpolated_string_node(self, node);
        }
        fn visit_interpolated_x_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedXStringNode<'pr>,
        ) {
            self.check(&node.as_node());
            ruby_prism::visit_interpolated_x_string_node(self, node);
        }
    }
    let loc = node.location();
    let mut finder = Finder {
        root: (loc.start() as usize, loc.end() as usize),
        found: false,
    };
    finder.visit(node);
    finder.found
}
