//! `Style/MapCompactWithConditionalBlock`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), in `on_send`/`on_csend` for `compact` and
//! `filter_map`:
//!
//! * when the receiver is a `conditional_block` (below), the call must be a
//!   `compact` without Parser arguments (else nothing, even for a
//!   `filter_map`); the offense runs from the block call's selector to the
//!   end of the `compact` send;
//! * otherwise, when the call's parent is a `conditional_block` (the call is
//!   a `filter_map` with a literal block), the offense runs from its
//!   selector to the end of the block.
//!
//! `conditional_block` is a Parser `block` (not a numblock or itblock) of a
//! `map`/`filter_map` call without arguments, with exactly one plain `arg`
//! (`|a|`, `|a,|`; no shadow args), whose body is one of six shapes, tried
//! in order (the first that matches wins, even when its `lvar` is not the
//! block argument):
//!
//! 1. `(if $c $(lvar) {next nil?})`, 2. `(if $c {next nil?} $(lvar))`,
//! 3. `(if $c (next $(lvar)) {next (nil) nil?})`,
//! 4. `(if $c {next (nil) nil?} (next $(lvar)))`,
//! 5. `(begin (if $c next nil?)|(if $c nil? next) $(lvar))`,
//! 6. `(begin (if $c (next $(lvar)) nil?)|(if $c nil? (next $(lvar))) (nil))`.
//!
//! Parser's `if` children are Prism's branches swapped for `unless`; a
//! `begin` is two statements, or one parenthesized pair. The offense needs
//! the `lvar` to name the block argument. `select` vs `reject`: shapes 1, 3
//! and 6 with the `next` first are `select` (upstream compares Parser's
//! second child structurally, which agrees here); for shape 5 upstream reads
//! `if_branch.arguments`: `select` when an `if` guard's `next` has
//! arguments or an `unless` guard's has none, and a `NoMethodError` when
//! the `if_branch` is the absent branch (`if c; else; next; end`),
//! reproduced as a cop error. The `elsif?` check is dead code here.
//!
//! The corrector block (run only when the offense's lines are enabled)
//! returns early, dropping the offense altogether, when the call lies within
//! an ignored node, and otherwise replaces the range with
//! `select { |a| cond }` and ignores the call: so `filter_map { ... }.compact`
//! reports once, and nested chains only the outermost.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/MapCompactWithConditionalBlock";

pub const COP: super::Cop = super::Cop {
    native: Some(&MapCompactWithConditionalBlock),
    status: super::Status::Verified,
    notes: "verified 0 diffs: spec corpus, 5 default repos, enabled + TargetRubyVersion 3.4 variants, -a/-A acdiff (spec, rails/mastodon/sinatra, edge files: CRLF/BOM, multibyte, tabs, heredoc, comments, `&.`, it/numbered blocks, `next()` guards via `NextNode#arguments` begin-unwrapping); NoMethodError on `if c; else; next; end` guards reproduced",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MapCompactWithConditionalBlock;

struct Configured;

impl super::NativeCop for MapCompactWithConditionalBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            seen: HashSet::new(),
            ignored: vec![],
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    /// Ranges of the ignored send nodes.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// A Parser `if` child: absent, one node, or something else (a `begin` of
/// several statements, an `elsif`).
enum Branch<'pr> {
    Absent,
    One(Node<'pr>),
    Other,
}

fn branch<'pr>(stmts: Option<StatementsNode<'pr>>) -> Branch<'pr> {
    let Some(s) = stmts else {
        return Branch::Absent;
    };
    let body = s.body();
    match body.len() {
        0 => Branch::Absent,
        1 => Branch::One(body.iter().next().unwrap()),
        _ => Branch::Other,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Keyword {
    If,
    Unless,
    Ternary,
}

/// A Parser `if`: condition, second and third children, keyword.
struct ParserIf<'pr> {
    cond: Node<'pr>,
    child1: Branch<'pr>,
    child2: Branch<'pr>,
    keyword: Keyword,
}

fn parser_if<'pr>(node: &Node<'pr>) -> Option<ParserIf<'pr>> {
    if let Some(i) = node.as_if_node() {
        let child2 = match i.subsequent() {
            None => Branch::Absent,
            Some(s) => match s.as_else_node() {
                Some(e) => branch(e.statements()),
                None => Branch::Other,
            },
        };
        return Some(ParserIf {
            cond: i.predicate(),
            child1: branch(i.statements()),
            child2,
            keyword: if i.if_keyword_loc().is_some() {
                Keyword::If
            } else {
                Keyword::Ternary
            },
        });
    }
    let u = node.as_unless_node()?;
    Some(ParserIf {
        cond: u.predicate(),
        child1: match u.else_clause() {
            None => Branch::Absent,
            Some(e) => branch(e.statements()),
        },
        child2: branch(u.statements()),
        keyword: Keyword::Unless,
    })
}

fn lvar_name<'pr>(b: &Branch<'pr>) -> Option<&'pr [u8]> {
    match b {
        Branch::One(n) => n.as_local_variable_read_node().map(|l| l.name().as_slice()),
        _ => None,
    }
}

/// `next` (any arguments): whether `NextNode#arguments` is non-empty.
/// rubocop-ast's `WrappedArguments#arguments` returns the children of a
/// leading Parser `begin` (a parenthesized first argument), so `next()` and
/// `next (), 1` have none.
fn next_args(b: &Branch<'_>) -> Option<bool> {
    let Branch::One(n) = b else {
        return None;
    };
    let args = n.as_next_node()?.arguments();
    let Some(first) = args.as_ref().and_then(|a| a.arguments().iter().next()) else {
        return Some(false);
    };
    Some(match first.as_parentheses_node() {
        Some(p) => p
            .body()
            .is_some_and(|body| match body.as_statements_node() {
                Some(st) => !st.body().is_empty(),
                None => true,
            }),
        None => true,
    })
}

fn is_next(b: &Branch<'_>) -> bool {
    next_args(b).is_some()
}

fn is_absent(b: &Branch<'_>) -> bool {
    matches!(b, Branch::Absent)
}

fn is_nil_lit(b: &Branch<'_>) -> bool {
    matches!(b, Branch::One(n) if n.as_nil_node().is_some())
}

/// `(next $(lvar _))`.
fn next_lvar<'pr>(b: &Branch<'pr>) -> Option<&'pr [u8]> {
    let Branch::One(n) = b else {
        return None;
    };
    let args = n.as_next_node()?.arguments()?.arguments();
    if args.len() != 1 {
        return None;
    }
    args.iter()
        .next()?
        .as_local_variable_read_node()
        .map(|l| l.name().as_slice())
}

/// What `truthy_branch?` makes of a match.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Truthy {
    Select,
    Reject,
    /// `if_branch.arguments` on nil.
    NoMethodError,
}

struct Match<'pr> {
    /// The block argument's range.
    arg: (usize, usize),
    arg_name: &'pr [u8],
    /// The condition's range.
    cond: (usize, usize),
    ret_name: &'pr [u8],
    truthy: Truthy,
}

/// The block's single plain Parser `arg`.
fn single_arg<'pr>(block: &BlockNode<'pr>) -> Option<((usize, usize), &'pr [u8])> {
    let bp = block.parameters()?.as_block_parameters_node()?;
    if !bp.locals().is_empty() {
        return None;
    }
    let p = bp.parameters()?;
    if !p.optionals().is_empty()
        || !p.posts().is_empty()
        || !p.keywords().is_empty()
        || p.keyword_rest().is_some()
        || p.block().is_some()
        || p.rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
        || p.requireds().len() != 1
    {
        return None;
    }
    let r = p.requireds().iter().next()?;
    let name = r.as_required_parameter_node()?.name().as_slice();
    Some((range(&r), name))
}

fn range(n: &Node<'_>) -> (usize, usize) {
    (n.location().start() as usize, n.location().end() as usize)
}

/// The children of a Parser `begin` block body with exactly two of them.
fn begin_pair<'pr>(body: &Node<'pr>) -> Option<(Node<'pr>, Node<'pr>)> {
    let stmts = body.as_statements_node()?.body();
    let list: Vec<Node<'pr>> = if stmts.len() == 1 {
        let paren = stmts.iter().next()?.as_parentheses_node()?;
        paren.body()?.as_statements_node()?.body().iter().collect()
    } else {
        stmts.iter().collect()
    };
    if list.len() != 2 {
        return None;
    }
    let mut it = list.into_iter();
    Some((it.next()?, it.next()?))
}

/// `conditional_block` on a call with a literal block.
fn conditional_block<'pr>(call: &CallNode<'pr>) -> Option<Match<'pr>> {
    if !matches!(call.name().as_slice(), b"map" | b"filter_map") || call.arguments().is_some() {
        return None;
    }
    let block = call.block()?.as_block_node()?;
    let (arg, arg_name) = single_arg(&block)?;
    let body = block.body()?;
    let stmts = body.as_statements_node()?;
    let only = if stmts.body().len() == 1 {
        stmts.body().iter().next()
    } else {
        None
    };
    let done = |cond: Node<'pr>, ret_name: &'pr [u8], truthy: Truthy| Match {
        arg,
        arg_name,
        cond: range(&cond),
        ret_name,
        truthy,
    };
    if let Some(n) = &only
        && let Some(i) = parser_if(n)
    {
        let next_or_absent = |b: &Branch<'_>| is_next(b) || is_absent(b);
        let next_nil_absent = |b: &Branch<'_>| is_next(b) || is_nil_lit(b) || is_absent(b);
        if let Some(r) = lvar_name(&i.child1)
            && next_or_absent(&i.child2)
        {
            return Some(done(i.cond, r, Truthy::Select));
        }
        if next_or_absent(&i.child1)
            && let Some(r) = lvar_name(&i.child2)
        {
            return Some(done(i.cond, r, Truthy::Reject));
        }
        if let Some(r) = next_lvar(&i.child1)
            && next_nil_absent(&i.child2)
        {
            return Some(done(i.cond, r, Truthy::Select));
        }
        if next_nil_absent(&i.child1)
            && let Some(r) = next_lvar(&i.child2)
        {
            return Some(done(i.cond, r, Truthy::Reject));
        }
        return None;
    }
    let (first, second) = begin_pair(&body)?;
    let i = parser_if(&first)?;
    // Shape 5.
    if let Some(lv) = second.as_local_variable_read_node() {
        let guard = (is_next(&i.child1) && is_absent(&i.child2))
            || (is_absent(&i.child1) && is_next(&i.child2));
        if !guard {
            return None;
        }
        // `truthy_branch_for_guard?`: `if_node.if?` reads the `if_branch`
        // (Parser's second child), otherwise the `if_branch` of an `unless`
        // (Parser's third child) or a ternary (its second).
        let if_kw = i.keyword == Keyword::If;
        let if_branch = match i.keyword {
            Keyword::Unless => &i.child2,
            _ => &i.child1,
        };
        let truthy = match next_args(if_branch) {
            None => Truthy::NoMethodError,
            Some(has) if has == if_kw => Truthy::Select,
            Some(_) => Truthy::Reject,
        };
        return Some(done(i.cond, lv.name().as_slice(), truthy));
    }
    // Shape 6.
    second.as_nil_node()?;
    if is_absent(&i.child2)
        && let Some(r) = next_lvar(&i.child1)
    {
        return Some(done(i.cond, r, Truthy::Select));
    }
    if is_absent(&i.child1)
        && let Some(r) = next_lvar(&i.child2)
    {
        return Some(done(i.cond, r, Truthy::Reject));
    }
    None
}

impl Checker<'_, '_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name().as_slice();
        if !matches!(name, b"compact" | b"filter_map") {
            return;
        }
        let Some(sel) = node.message_loc() else {
            return;
        };
        let receiver_call = node
            .receiver()
            .and_then(|r| r.as_call_node())
            .filter(|c| c.block().is_some_and(|b| b.as_block_node().is_some()));
        let (m, begin, end, current) = if let Some(rc) = receiver_call
            && let Some(m) = conditional_block(&rc)
        {
            if name != b"compact" || super::util::has_parser_args(node) {
                return;
            }
            let begin = rc.message_loc().map_or(0, |l| l.start() as usize);
            let end = super::util::send_range(node).1;
            let current = format!(
                "{} {{ ... }}.compact",
                String::from_utf8_lossy(rc.name().as_slice())
            );
            (m, begin, end, current)
        } else if let Some(m) = conditional_block(node) {
            if name != b"filter_map" {
                return;
            }
            let end = node.block().map_or(0, |b| b.location().end() as usize);
            (
                m,
                sel.start() as usize,
                end,
                "filter_map { ... }".to_string(),
            )
        } else {
            return;
        };
        if m.arg_name != m.ret_name {
            return;
        }
        let method = match m.truthy {
            Truthy::Select => "select",
            Truthy::Reject => "reject",
            Truthy::NoMethodError => {
                let (line, column) = self
                    .file
                    .source
                    .line_index()
                    .line_col(node.location().start() as usize);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "NoMethodError".into(),
                    message: "undefined method `arguments' for nil".into(),
                });
                return;
            }
        };
        if !self.seen.insert((begin, end)) {
            return;
        }
        let src = &self.file.source;
        if self.file.enabled_lines(COP_NAME, begin, end) {
            let (nb, ne) = super::util::send_range(node);
            if self.ignored.iter().any(|&(b, e)| b <= nb && e >= ne) {
                // The corrector block's `return` leaves `add_offense`.
                return;
            }
            self.ignored.push((nb, ne));
        }
        let (ab, ae) = m.arg;
        let (cb, ce) = m.cond;
        let replacement = format!("{method} {{ |{}| {} }}", src.text(ab, ae), src.text(cb, ce));
        let message = format!("Replace `{current}` with `{method}`.");
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }]),
        );
        // A `ClobberingError` merging the correction (an inner `filter_map`
        // in an outer one's block) is reported at the visited send.
        o.visited_at = Some(node.location().start() as usize);
        self.offenses.push(o);
    }
}
