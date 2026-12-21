//! `Style/DigChain`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) handles each `send`/`csend` named `dig` that has
//! a dot (`.`, `&.` or `::`) and matches `DigHelp#dig?`,
//! `(call _ :dig !{hash block_pass}+)`, and is not ignored. It walks up the
//! receivers while they match `dig?`, prepending their arguments and ignoring
//! them (so the inner calls of a chain report nothing, even when the outer
//! call then bails out), and reports from the innermost `dig` selector to the
//! end of the outer send unless a `...` would end up before the last
//! argument.
//!
//! Parser-vs-Prism mapping:
//!
//! * A `send`/`csend` is a `CallNode`; `loc.dot` is `call_operator_loc`. A
//!   call with a literal block is a `block` node in Parser, so a receiver
//!   with a literal block is not `dig?`; the outer call's range is the
//!   Parser `send` (`send_range`), without its block.
//! * Parser's arguments are the `ArgumentsNode` entries plus a
//!   `BlockArgumentNode` (`block_pass`). `hash` is a `HashNode` or a
//!   `KeywordHashNode` (bare keywords, `**h`, `**`); `forwarded_args` is a
//!   `ForwardingArgumentsNode`. An argument's source is its Prism location.
//! * The correction replaces the range and, for each comment
//!   `CommentsHelp#comments_in_range(node)` finds that starts before the
//!   range's end, inserts it (with a newline) before the outer send, last
//!   comment first. `comments_in_range` takes the comments starting on lines
//!   `node.line...find_end_line(node)`, and `find_end_line` for a send is the
//!   line of its Parser right sibling when that is a node with a location,
//!   else its parent's `loc.end` line when the parent has one, else the
//!   parent's first line (which never lies after the send's first line, so
//!   no comment qualifies), or the send's last line at the top of the file.
//!   [`end_line`] rebuilds that from the nearest Prism ancestor that is not a
//!   `StatementsNode`/`ArgumentsNode`/`ElseNode` wrapper: a body of two or
//!   more statements is an implicit `begin` (no `end`) unless it is the body
//!   of parentheses, `#{}` or a plain `begin ... end`; `unless` swaps its
//!   branches (`(if cond else then)`); an `elsif`, a ternary and a modifier
//!   form have no `loc.end` (Prism gives an `elsif` the shared `end`); a
//!   block's arguments are a sibling only when written (`|...|`); `rescue`
//!   bodies are followed by their `resbody` (which starts at `rescue`);
//!   `return`/`next`/`break` and `resbody`, `ensure`, assignments, `pair`,
//!   `and`/`or`, ranges and splats have no `loc.end`. RuboCop's builder
//!   does not emit `index`, so `recv[i]`, `recv[i] = v` and `recv[i] op= v`
//!   are `send`s of `:[]`/`:[]=` without `loc.end` (the receiver's sibling
//!   is the method name). `=> pattern`/`in pattern` make the pattern the
//!   value's sibling. Any other parent is taken to have none.
//! * Two chains whose corrections overlap (one inside the other's
//!   arguments) clobber when the team merges them: upstream's `add_offense`
//!   raises in `on_send` of the inner chain's outer send, which
//!   `visited_at` points the runner's error report at.

use super::nodes::{Id, NodeIndex};
use super::util::{line0, send_range};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Location, Node, StatementsNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/DigChain";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DigChain),
    notes: "0 diffs: spec corpus, rails/mastodon/discourse/sinatra/rubocop-rspec (own and default config), difftest -a/-A on rails/mastodon/discourse and -A on the rubocop specs, and comment-relocation fixtures for ~100 parent shapes under -a/-A (no options)",
};

pub struct DigChain;

struct Config;

impl super::NativeCop for DigChain {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity`, `AutoCorrect` and `Safe`
        // are applied by the runner.
        Ok(Box::new(Config))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments = file
            .parse
            .comments()
            .map(|c| {
                let loc = c.location();
                let (b, e) = (loc.start() as usize, loc.end() as usize);
                (line0(file.source, b), b, e)
            })
            .collect();
        let mut v = Checker {
            file,
            comments,
            nodes: file.nodes(),
            id: 0,
            ignored: HashSet::new(),
            offenses: vec![],
        };
        for (id, call) in file.nodes().calls() {
            v.id = id;
            v.on_send(&call);
        }
        v.offenses
    }
}

struct Checker<'f, 'a, 'pr> {
    file: &'f super::FileContext<'a>,
    /// Every comment: (0-based line, begin, end).
    comments: Vec<(usize, usize, usize)>,
    nodes: &'f NodeIndex<'pr>,
    /// The call being checked.
    id: Id,
    /// `ignore_node`: calls by the start of their selector.
    ignored: HashSet<usize>,
    offenses: Vec<Offense>,
}

fn start(loc: &Location<'_>) -> usize {
    loc.start() as usize
}

/// The call's arguments as Parser has them (a `&blk` last).
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

/// `dig?`: `(call _ :dig !{hash block_pass}+)` on the call's Parser `send`.
fn is_dig(call: &CallNode<'_>) -> bool {
    if call.name().as_slice() != b"dig" {
        return false;
    }
    let args = parser_args(call);
    !args.is_empty()
        && args.iter().all(|a| {
            a.as_hash_node().is_none()
                && a.as_keyword_hash_node().is_none()
                && a.as_block_argument_node().is_none()
        })
}

impl<'pr> Checker<'_, '_, 'pr> {
    fn on_send(&mut self, node: &CallNode<'pr>) {
        let Some(selector) = node.message_loc() else {
            return;
        };
        if self.ignored.contains(&start(&selector)) {
            return;
        }
        if node.call_operator_loc().is_none() || !is_dig(node) {
            return;
        }
        // `inspect_chain`.
        let mut arguments = parser_args(node);
        let (node_begin, end) = send_range(node);
        let mut begin = None;
        let mut current = node.receiver();
        while let Some(recv) = current {
            let Some(call) = recv.as_call_node() else {
                break;
            };
            // A receiver with a literal block is a Parser `block`.
            if call.block().is_some_and(|b| b.as_block_node().is_some()) || !is_dig(&call) {
                break;
            }
            let Some(sel) = call.message_loc() else {
                break;
            };
            begin = Some(start(&sel));
            let mut args = parser_args(&call);
            args.append(&mut arguments);
            arguments = args;
            self.ignored.insert(start(&sel));
            current = call.receiver();
        }
        // `invalid_arguments?`.
        if let Some(i) = arguments
            .iter()
            .position(|a| a.as_forwarding_arguments_node().is_some())
            && i < arguments.len() - 1
        {
            return;
        }
        let Some(begin) = begin else {
            return;
        };

        let src = self.file.source;
        let joined = arguments
            .iter()
            .map(|a| {
                let loc = a.location();
                src.text(loc.start() as usize, loc.end() as usize)
                    .into_owned()
            })
            .collect::<Vec<_>>()
            .join(", ");
        let replacement = format!("dig({joined})");
        let message = format!("Use `{replacement}` instead of chaining.");

        let mut c = Corrector::new(src.raw.len());
        let built = (|| {
            c.replace(begin, end, replacement.clone().into_bytes())?;
            let first = line0(src, node_begin);
            let last = match self.end_line(node) {
                End::Empty => first,
                End::At(byte) => line0(src, byte),
                End::NodeLast => line0(src, end),
            };
            for &(line, b, e) in self.comments.iter().rev() {
                if line < first || line >= last || b >= end {
                    continue;
                }
                let mut text = src.text(b, e).into_owned().into_bytes();
                text.push(b'\n');
                c.insert_before(node_begin, end, text)?;
            }
            Ok::<(), crate::corrector::CorrectorError>(())
        })();
        if built.is_err() {
            c = Corrector::new(src.raw.len());
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            corrector: Some(c),
            // A correction that clobbers an earlier one (a chain inside
            // another chain's arguments) raises in `on_send(node)`.
            visited_at: Some(node_begin),
            ..Default::default()
        });
    }

    /// `find_end_line(node)` for the outer send (see the module docs).
    fn end_line(&self, node: &CallNode<'pr>) -> End {
        if let Some(block) = node.block().and_then(|b| b.as_block_node()) {
            // `(block send args body)`: `args` has a location when written.
            return match block.parameters() {
                Some(p) if p.as_block_parameters_node().is_some() => At(start(&p.location())),
                _ => At(start(&block.closing_loc())),
            };
        }
        let loc = node.location();
        let n = (loc.start() as usize, loc.end() as usize);
        // The nearest ancestor ruby-prism's visitor entered (reached
        // through `Visit::visit`, not a typed field) that is not a wrapper.
        // A call reached through a typed field (`MatchWriteNode#call`, an
        // `=~`) is never a `dig`.
        let nodes = self.nodes;
        let parent = nodes
            .ancestors(self.id)
            .filter(|&a| nodes.entered(a))
            .map(|a| nodes.node(a))
            .find(|p| {
                p.as_statements_node().is_none()
                    && p.as_arguments_node().is_none()
                    && p.as_else_node().is_none()
            });
        match parent {
            Some(p) => parent_end(p, n),
            None => End::NodeLast,
        }
    }
}

/// Where `find_end_line` lands, as a byte on that line.
#[derive(Clone, Copy)]
enum End {
    /// A line not after the send's first line: no comment is in range.
    Empty,
    At(usize),
    /// No parent: the send's last line.
    NodeLast,
}
use End::{At, Empty};

fn is(node: &Node<'_>, n: (usize, usize)) -> bool {
    let loc = node.location();
    node.as_call_node().is_some() && loc.start() as usize == n.0 && loc.end() as usize == n.1
}

/// The node's position in a body of statements.
enum Slot {
    /// Followed by a statement starting at this byte.
    Next(usize),
    /// The last of two or more statements.
    Last,
    /// The only statement.
    Only,
}

fn slot(stmts: Option<StatementsNode<'_>>, n: (usize, usize)) -> Option<Slot> {
    let body: Vec<Node<'_>> = stmts?.body().iter().collect();
    let i = body.iter().position(|s| is(s, n))?;
    Some(if let Some(next) = body.get(i + 1) {
        Slot::Next(start(&next.location()))
    } else if body.len() == 1 {
        Slot::Only
    } else {
        Slot::Last
    })
}

/// Where a body (Parser: `nil`, its statement or a `begin`) starts.
fn body_start(stmts: Option<StatementsNode<'_>>) -> Option<usize> {
    stmts?.body().iter().next().map(|s| start(&s.location()))
}

/// A body's end for a node in it: the next statement, `only` when it is
/// the sole statement, `last` when it ends a `begin` of several.
fn in_body(
    stmts: Option<StatementsNode<'_>>,
    n: (usize, usize),
    only: End,
    last: End,
) -> Option<End> {
    Some(match slot(stmts, n)? {
        Slot::Next(b) => At(b),
        Slot::Only => only,
        Slot::Last => last,
    })
}

fn at_opt(loc: Option<Location<'_>>) -> End {
    loc.map_or(Empty, |l| At(start(&l)))
}

/// The next of `items` after the node, else `end`.
fn in_list<'pr>(items: &[Node<'pr>], n: (usize, usize), end: End) -> Option<End> {
    let i = items.iter().position(|a| is(a, n))?;
    Some(match items.get(i + 1) {
        Some(next) => At(start(&next.location())),
        None => end,
    })
}

/// A call's (or `super`'s, `yield`'s) Parser arguments.
fn args_of<'pr>(
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut list: Vec<Node<'pr>> = args
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = block
        && b.as_block_argument_node().is_some()
    {
        list.push(b);
    }
    list
}

fn parent_end(p: &Node<'_>, n: (usize, usize)) -> End {
    parent_end_opt(p, n).unwrap_or(Empty)
}

fn parent_end_opt(p: &Node<'_>, n: (usize, usize)) -> Option<End> {
    if let Some(prog) = p.as_program_node() {
        return in_body(Some(prog.statements()), n, End::NodeLast, Empty);
    }
    if let Some(call) = p.as_call_node() {
        // RuboCop's builder does not emit `index`: `recv[...]` is a `send`
        // of `:[]`/`:[]=` whose map has no `end`.
        let index = call.opening_loc().is_some_and(|o| o.as_slice() == b"[");
        let end = if index {
            Empty
        } else {
            at_opt(call.closing_loc())
        };
        if call.receiver().is_some_and(|r| is(&r, n)) {
            return Some(end);
        }
        return in_list(&args_of(call.arguments(), call.block()), n, end);
    }
    if let Some(s) = p.as_super_node() {
        return in_list(
            &args_of(s.arguments(), s.block()),
            n,
            at_opt(s.rparen_loc()),
        );
    }
    if let Some(y) = p.as_yield_node() {
        return in_list(&args_of(y.arguments(), None), n, at_opt(y.rparen_loc()));
    }
    if let Some(r) = p.as_return_node() {
        return in_list(&args_of(r.arguments(), None), n, Empty);
    }
    if let Some(r) = p.as_next_node() {
        return in_list(&args_of(r.arguments(), None), n, Empty);
    }
    if let Some(r) = p.as_break_node() {
        return in_list(&args_of(r.arguments(), None), n, Empty);
    }
    if let Some(d) = p.as_defined_node() {
        return Some(at_opt(d.rparen_loc()));
    }
    if let Some(a) = p.as_array_node() {
        let items: Vec<_> = a.elements().iter().collect();
        return in_list(&items, n, at_opt(a.closing_loc()));
    }
    if let Some(a) = p.as_and_node() {
        return Some(if is(&a.left(), n) {
            At(start(&a.right().location()))
        } else {
            Empty
        });
    }
    if let Some(o) = p.as_or_node() {
        return Some(if is(&o.left(), n) {
            At(start(&o.right().location()))
        } else {
            Empty
        });
    }
    if let Some(a) = p.as_assoc_node() {
        return Some(if is(&a.key(), n) {
            At(start(&a.value().location()))
        } else {
            Empty
        });
    }
    if let Some(r) = p.as_rescue_modifier_node() {
        return Some(if is(&r.expression(), n) {
            At(start(&r.keyword_loc()))
        } else {
            Empty
        });
    }
    if let Some(r) = p.as_range_node() {
        return Some(match (r.left(), r.right()) {
            (Some(l), Some(right)) if is(&l, n) => At(start(&right.location())),
            _ => Empty,
        });
    }
    if let Some(w) = p.as_index_operator_write_node() {
        return index_target(w.receiver(), w.arguments(), w.block(), n);
    }
    if let Some(w) = p.as_index_or_write_node() {
        return index_target(w.receiver(), w.arguments(), w.block(), n);
    }
    if let Some(w) = p.as_index_and_write_node() {
        return index_target(w.receiver(), w.arguments(), w.block(), n);
    }
    if let Some(d) = p.as_def_node() {
        let end = at_opt(d.end_keyword_loc());
        return in_body(d.body().and_then(|b| b.as_statements_node()), n, end, Empty);
    }
    if let Some(b) = p.as_block_node() {
        let end = At(start(&b.closing_loc()));
        return in_body(b.body().and_then(|b| b.as_statements_node()), n, end, Empty);
    }
    if let Some(l) = p.as_lambda_node() {
        let end = At(start(&l.closing_loc()));
        return in_body(l.body().and_then(|b| b.as_statements_node()), n, end, Empty);
    }
    if let Some(c) = p.as_class_node() {
        let end = At(start(&c.end_keyword_loc()));
        if c.superclass().is_some_and(|s| is(&s, n)) {
            return Some(match c.body() {
                Some(b) => At(start(&b.location())),
                None => end,
            });
        }
        return in_body(c.body().and_then(|b| b.as_statements_node()), n, end, Empty);
    }
    if let Some(m) = p.as_module_node() {
        let end = At(start(&m.end_keyword_loc()));
        return in_body(m.body().and_then(|b| b.as_statements_node()), n, end, Empty);
    }
    if let Some(s) = p.as_singleton_class_node() {
        let end = At(start(&s.end_keyword_loc()));
        if is(&s.expression(), n) {
            return Some(match s.body() {
                Some(b) => At(start(&b.location())),
                None => end,
            });
        }
        return in_body(s.body().and_then(|b| b.as_statements_node()), n, end, Empty);
    }
    if let Some(paren) = p.as_parentheses_node() {
        let end = At(start(&paren.closing_loc()));
        let body = paren.body()?;
        if is(&body, n) {
            return Some(end);
        }
        return in_body(
            body.as_statements_node(),
            n,
            end,
            At(start(&paren.closing_loc())),
        );
    }
    if let Some(e) = p.as_embedded_statements_node() {
        let end = At(start(&e.closing_loc()));
        return in_body(e.statements(), n, end, At(start(&e.closing_loc())));
    }
    if let Some(i) = p.as_if_node() {
        return if_end(&i, n);
    }
    if let Some(u) = p.as_unless_node() {
        let end = at_opt(u.end_keyword_loc());
        let else_stmts = u.else_clause().and_then(|e| e.statements());
        if is(&u.predicate(), n) {
            return Some(body_start(else_stmts).map_or(end, At));
        }
        if let Some(e) = in_body(u.statements(), n, at_opt(u.end_keyword_loc()), Empty) {
            return Some(e);
        }
        let then_start = body_start(u.statements()).map_or(end, At);
        return in_body(else_stmts, n, then_start, Empty);
    }
    if let Some(w) = p.as_while_node() {
        let end = at_opt(w.end_keyword_loc());
        if is(&w.predicate(), n) {
            return Some(body_start(w.statements()).map_or(end, At));
        }
        return in_body(w.statements(), n, at_opt(w.end_keyword_loc()), Empty);
    }
    if let Some(w) = p.as_until_node() {
        let end = at_opt(w.end_keyword_loc());
        if is(&w.predicate(), n) {
            return Some(body_start(w.statements()).map_or(end, At));
        }
        return in_body(w.statements(), n, at_opt(w.end_keyword_loc()), Empty);
    }
    if let Some(f) = p.as_for_node() {
        let end = At(start(&f.end_keyword_loc()));
        if is(&f.collection(), n) {
            return Some(body_start(f.statements()).map_or(end, At));
        }
        return in_body(f.statements(), n, end, Empty);
    }
    if let Some(c) = p.as_case_node() {
        let end = At(start(&c.end_keyword_loc()));
        if c.predicate().is_some_and(|s| is(&s, n)) {
            return c
                .conditions()
                .iter()
                .next()
                .map(|w| At(start(&w.location())));
        }
        return in_body(c.else_clause().and_then(|e| e.statements()), n, end, Empty);
    }
    if let Some(c) = p.as_case_match_node() {
        let end = At(start(&c.end_keyword_loc()));
        if c.predicate().is_some_and(|s| is(&s, n)) {
            return c
                .conditions()
                .iter()
                .next()
                .map(|w| At(start(&w.location())));
        }
        return in_body(c.else_clause().and_then(|e| e.statements()), n, end, Empty);
    }
    if let Some(w) = p.as_when_node() {
        let conds: Vec<_> = w.conditions().iter().collect();
        let after = body_start(w.statements()).map_or(Empty, At);
        if let Some(e) = in_list(&conds, n, after) {
            return Some(e);
        }
        return in_body(w.statements(), n, Empty, Empty);
    }
    if let Some(b) = p.as_begin_node() {
        return begin_end(&b, n);
    }
    // `BEGIN { }`/`END { }`: `(preexe body)`/`(postexe body)` end at `}`.
    if let Some(e) = p.as_pre_execution_node() {
        let end = At(start(&e.closing_loc()));
        return in_body(e.statements(), n, end, Empty);
    }
    if let Some(e) = p.as_post_execution_node() {
        let end = At(start(&e.closing_loc()));
        return in_body(e.statements(), n, end, Empty);
    }
    // `(match_pattern value pattern)`, `(match_pattern_p value pattern)`.
    if let Some(m) = p.as_match_required_node() {
        return Some(if is(&m.value(), n) {
            At(start(&m.pattern().location()))
        } else {
            Empty
        });
    }
    if let Some(m) = p.as_match_predicate_node() {
        return Some(if is(&m.value(), n) {
            At(start(&m.pattern().location()))
        } else {
            Empty
        });
    }
    None
}

/// The receiver or an index of `recv[...] op= v`, whose Parser target is
/// `(send recv :[] index...)` (no `loc.end`).
fn index_target<'pr>(
    recv: Option<Node<'pr>>,
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<ruby_prism::BlockArgumentNode<'pr>>,
    n: (usize, usize),
) -> Option<End> {
    if recv.is_some_and(|r| is(&r, n)) {
        return Some(Empty);
    }
    in_list(&args_of(args, block.map(|b| b.as_node())), n, Empty)
}

/// An `if`, `elsif`, ternary or modifier `if`: `(if cond then else)`.
fn if_end(i: &ruby_prism::IfNode<'_>, n: (usize, usize)) -> Option<End> {
    let keyword = i.if_keyword_loc();
    let elsif = keyword.as_ref().is_some_and(|k| k.as_slice() == b"elsif");
    // `elsif`, ternary and modifier forms have no `loc.end`.
    let end = match (keyword, i.end_keyword_loc()) {
        (Some(_), Some(e)) if !elsif => At(start(&e)),
        _ => Empty,
    };
    let else_start = |end: End| match i.subsequent() {
        Some(s) => match s.as_else_node() {
            Some(e) => body_start(e.statements()).map_or(end, At),
            None => At(start(&s.location())),
        },
        None => end,
    };
    if is(&i.predicate(), n) {
        return Some(match body_start(i.statements()) {
            Some(b) => At(b),
            None => else_start(end),
        });
    }
    if let Some(e) = in_body(i.statements(), n, else_start(end), Empty) {
        return Some(e);
    }
    let else_stmts = i
        .subsequent()
        .and_then(|s| s.as_else_node())
        .and_then(|e| e.statements());
    in_body(else_stmts, n, end, Empty)
}

/// `begin ... end` (Parser `kwbegin`), or the implicit `begin` of a body
/// with `rescue`/`ensure` (whose clauses Prism's visitor enters without
/// `visit_branch_node_enter`, so they are found from here).
fn begin_end(b: &ruby_prism::BeginNode<'_>, n: (usize, usize)) -> Option<End> {
    let ensure = b.ensure_clause();
    let (after, last) = if let Some(rescue) = b.rescue_clause() {
        // `(rescue body resbody... else)`: a `resbody` starts at `rescue`.
        (At(start(&rescue.location())), Empty)
    } else if let Some(ensure) = &ensure {
        // `(ensure body ensure_body)`.
        (body_start(ensure.statements()).map_or(Empty, At), Empty)
    } else {
        // `(kwbegin stmts...)`: the statements are its children.
        (at_opt(b.end_keyword_loc()), at_opt(b.end_keyword_loc()))
    };
    if let Some(e) = in_body(b.statements(), n, after, last) {
        return Some(e);
    }
    // A `resbody`'s body, the `else` body and the `ensure` body come last
    // in nodes without `loc.end`.
    let mut clause = b.rescue_clause();
    while let Some(r) = clause {
        if let Some(e) = in_body(r.statements(), n, Empty, Empty) {
            return Some(e);
        }
        clause = r.subsequent();
    }
    if let Some(e) = in_body(
        b.else_clause().and_then(|e| e.statements()),
        n,
        Empty,
        Empty,
    ) {
        return Some(e);
    }
    in_body(ensure.and_then(|e| e.statements()), n, Empty, Empty)
}
