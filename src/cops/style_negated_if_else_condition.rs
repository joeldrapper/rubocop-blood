//! `Style/NegatedIfElseCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` for every Parser `if` node (Prism
//! `IfNode`s, `UnlessNode`s and ternaries) that is not an `elsif`, has a
//! non-empty else branch (normalized for `unless`: the body after `else`)
//! that is not an `elsif`, and whose condition, unwrapped through
//! `begin`/`kwbegin` by taking the *first* child each time, is a `send`
//! (not `csend`) of `!` with a receiver (but not `!!x`, the pattern `(send
//! (send _ :!) :!)`), `!=` or `!~`, with fewer than two Parser arguments (a
//! block-pass counts; a call with a literal block is a `block`, not a
//! `send`).
//!
//! Parser shapes this relies on:
//!
//! * `(a; b)` is a `begin` whose first child is `a`; `()` and `begin; end`
//!   have none (no offense); a `begin` with `rescue`/`ensure` holds a
//!   `rescue`/`ensure` node.
//! * `loc.begin` of a non-ternary `if` is its `then` keyword, or the `;`
//!   ending the condition (Parser's `then: term`); a newline gives none.
//! * Pattern guards (`in x if y`) are Prism `IfNode`s but Parser
//!   `if_guard`s; they never have an else branch, so they never match.
//!
//! The corrector block (run only on enabled lines) does nothing for a node
//! inside an `if` whose block already corrected it (the offense is then
//! not correctable). Otherwise it replaces the condition with the receiver
//! (`!`) or `recv == arg` / `recv =~ arg`, and swaps the branches: for a
//! ternary the branch nodes, otherwise the text between `then`/`;`/the
//! condition and `else`, and between `else` and `end`; with an empty if
//! branch it removes the `else` keyword's whole lines. A `!=`/`!~` call
//! without arguments (`a.!=`) makes the block raise `NoMethodError`: no
//! offense, and the same cop error.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, IfNode, Node, UnlessNode};

pub const COP_NAME: &str = "Style/NegatedIfElseCondition";

pub const COP: super::Cop = super::Cop {
    native: Some(&NegatedIfElseCondition),
    status: super::Status::Verified,
    notes: "verified 0 diffs: spec corpus (28), 5 default repos (115), Enabled/TargetRubyVersion 2.7/3.4/SafeAutoCorrect:false variants on rails/discourse/mastodon, -a/-A acdiff on specs+rails/mastodon/sinatra+variants, edge files (CRLF, BOM, multibyte, tabs, heredocs, comments, &., _1/it, unless/then/;, begin unwrapping, directives); upstream NoMethodError/ClobberingError reproduced",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NegatedIfElseCondition;

impl super::NativeCop for NegatedIfElseCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters. `Offense#correction_safe` is
        // `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            corrected_depth: 0,
            out: vec![],
        };
        let nodes = file.nodes();
        // Subtree ends of the `if`/`unless` ancestors whose correction was
        // applied (the old walk's `corrected_depth` while inside them).
        let mut corrected: Vec<super::nodes::Id> = vec![];
        for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]) {
            while corrected.last().is_some_and(|&end| id >= end) {
                corrected.pop();
            }
            w.corrected_depth = corrected.len();
            let node = nodes.node(id);
            let shape = match node.as_if_node() {
                Some(n) => w.if_shape(&n),
                None => w.unless_shape(&node.as_unless_node().expect("an UnlessNode")),
            };
            if w.on_if(shape) {
                corrected.push(nodes.subtree(id).end);
            }
        }
        for o in &mut w.out {
            o.correction_safe = self.safe;
        }
        w.out
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// How many `if` ancestors of the visited node had their correction
    /// applied (`@corrected_nodes`).
    corrected_depth: usize,
    out: Vec<Offense>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn loc_range(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// The first statement of an optional statements node.
fn first_stmt<'pr>(s: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    s.and_then(|s| s.body().iter().next())
}

/// `unwrap_begin_nodes`: through `begin`/`kwbegin`, first child each time.
fn unwrap_begin_nodes<'pr>(mut node: Node<'pr>) -> Option<Node<'pr>> {
    loop {
        if let Some(p) = node.as_parentheses_node() {
            let body = p.body()?;
            node = match body.as_statements_node() {
                Some(s) => s.body().iter().next()?,
                None => body,
            };
        } else if let Some(b) = node.as_begin_node() {
            if b.begin_keyword_loc().is_none() {
                // Not a Parser `kwbegin` (Prism wraps implicit rescues).
                return Some(node);
            }
            if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
                // `(kwbegin (rescue ...))` / `(kwbegin (ensure ...))`.
                return Some(node);
            }
            node = first_stmt(b.statements())?;
        } else {
            return Some(node);
        }
    }
}

/// Number of Parser arguments of a call (a block-pass is one).
fn parser_arg_count(call: &CallNode<'_>) -> usize {
    let n = call.arguments().map_or(0, |a| a.arguments().iter().count());
    n + usize::from(
        call.block()
            .is_some_and(|b| b.as_block_argument_node().is_some()),
    )
}

/// A Parser `send` (not `csend`, not wrapped in a `block`).
fn as_plain_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    Some(call)
}

/// `double_negation?`: `(send (send _ :!) :!)`.
fn double_negation(call: &CallNode<'_>) -> bool {
    if call.name().as_slice() != b"!" || parser_arg_count(call) != 0 {
        return false;
    }
    let Some(recv) = call.receiver() else {
        return false;
    };
    let Some(inner) = as_plain_send(&recv) else {
        return false;
    };
    inner.name().as_slice() == b"!" && parser_arg_count(&inner) == 0
}

/// The first Parser argument's range.
fn first_argument(call: &CallNode<'_>) -> Option<(usize, usize)> {
    if let Some(a) = call.arguments().and_then(|a| a.arguments().iter().next()) {
        return Some(range(&a));
    }
    call.block()
        .filter(|b| b.as_block_argument_node().is_some())
        .map(|b| range(&b))
}

/// The pieces of a Parser `if` that the cop reads.
struct IfShape<'pr> {
    node: Node<'pr>,
    ternary: bool,
    condition: Node<'pr>,
    /// `loc.begin`: `then`, or the `;` after the condition.
    begin: Option<(usize, usize)>,
    /// The normalized if branch (`None` when empty).
    if_branch: Option<Node<'pr>>,
    else_branch: Node<'pr>,
    /// `loc.else` (`:` for a ternary).
    else_loc: (usize, usize),
    /// `loc.end` (non-ternary).
    end_loc: Option<(usize, usize)>,
}

impl<'a, 'f> Walker<'a, 'f> {
    /// Parser's `loc.begin`: `then`, else a `;` right after the condition.
    fn begin_loc(
        &self,
        then: Option<ruby_prism::Location<'_>>,
        condition: &Node<'_>,
    ) -> Option<(usize, usize)> {
        if let Some(t) = then {
            return Some(loc_range(&t));
        }
        let raw = &self.file.source.raw;
        let mut i = range(condition).1;
        while i < raw.len() {
            match raw[i] {
                b' ' | b'\t' | b'\x0c' | b'\x0b' => i += 1,
                b'\\' if raw.get(i + 1) == Some(&b'\n') => i += 2,
                b'\\' if raw.get(i + 1) == Some(&b'\r') && raw.get(i + 2) == Some(&b'\n') => i += 3,
                b';' => return Some((i, i + 1)),
                _ => return None,
            }
        }
        None
    }

    fn if_shape<'pr>(&self, node: &IfNode<'pr>) -> Option<IfShape<'pr>> {
        let ternary = node.if_keyword_loc().is_none();
        if node
            .if_keyword_loc()
            .is_some_and(|k| k.as_slice() == b"elsif")
        {
            return None;
        }
        // An `elsif` else branch.
        let else_node = node.subsequent()?.as_else_node()?;
        let else_branch = first_stmt(else_node.statements())?;
        let condition = node.predicate();
        let begin = if ternary {
            None
        } else {
            self.begin_loc(node.then_keyword_loc(), &condition)
        };
        Some(IfShape {
            node: node.as_node(),
            ternary,
            begin,
            if_branch: first_stmt(node.statements()),
            else_branch,
            else_loc: loc_range(&else_node.else_keyword_loc()),
            end_loc: node.end_keyword_loc().map(|l| loc_range(&l)),
            condition,
        })
    }

    fn unless_shape<'pr>(&self, node: &UnlessNode<'pr>) -> Option<IfShape<'pr>> {
        let else_node = node.else_clause()?;
        let else_branch = first_stmt(else_node.statements())?;
        let condition = node.predicate();
        Some(IfShape {
            node: node.as_node(),
            ternary: false,
            begin: self.begin_loc(node.then_keyword_loc(), &condition),
            if_branch: first_stmt(node.statements()),
            else_branch,
            else_loc: loc_range(&else_node.else_keyword_loc()),
            end_loc: node.end_keyword_loc().map(|l| loc_range(&l)),
            condition,
        })
    }

    /// An exception raised by `on_if` for the node starting at `begin`.
    fn error(&self, begin: usize, class: &str, message: &str) {
        let src = self.file.source;
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(super::util::line0(src, begin) as u64 + 1),
            column: Some(super::util::column(src, begin) as u64),
            class: class.to_string(),
            message: message.to_string(),
        });
    }

    /// `on_if`; whether the node's correction was applied.
    fn on_if(&mut self, shape: Option<IfShape<'_>>) -> bool {
        let Some(shape) = shape else {
            return false;
        };
        let outer_condition = range(&shape.condition);
        let Some(condition) = unwrap_begin_nodes(shape.condition) else {
            return false;
        };
        let Some(cond) = as_plain_send(&condition) else {
            return false;
        };
        let name = cond.name();
        let name = name.as_slice();
        let negation = name == b"!" && cond.receiver().is_some();
        if double_negation(&cond) || !(negation || name == b"!=" || name == b"!~") {
            return false;
        }
        if parser_arg_count(&cond) >= 2 {
            return false;
        }
        let src = self.file.source;
        let (begin, end) = range(&shape.node);
        let message = format!(
            "Invert the negated condition and swap the {} branches.",
            if shape.ternary { "ternary" } else { "if-else" }
        );
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            ..Default::default()
        };
        let mut corrected = false;
        if self.file.enabled_lines(COP_NAME, begin, end) && self.corrected_depth == 0 {
            // `correct_negated_condition`.
            let text = |r: (usize, usize)| src.text(r.0, r.1).into_owned();
            let recv = cond.receiver().map(|r| text(range(&r)));
            let replacement = if negation {
                recv.unwrap_or_default()
            } else {
                let Some(arg) = first_argument(&cond) else {
                    self.error(begin, "NoMethodError", "undefined method `source' for nil");
                    return false;
                };
                let inverted = if name == b"!=" { "==" } else { "=~" };
                format!("{} {} {}", recv.unwrap_or_default(), inverted, text(arg))
            };
            let mut c = Corrector::new(src.raw.len());
            let (cb, ce) = range(&condition);
            let ok = c.replace(cb, ce, replacement).is_ok() && {
                // `swap_branches`.
                if let Some(if_branch) = &shape.if_branch {
                    let (r1, r2) = if shape.ternary {
                        (range(if_branch), range(&shape.else_branch))
                    } else {
                        let if_start = shape.begin.unwrap_or(outer_condition);
                        let end_loc = shape.end_loc.unwrap_or((end, end));
                        (
                            (if_start.1, shape.else_loc.0),
                            (shape.else_loc.1, end_loc.0),
                        )
                    };
                    // `Corrector#swap` of two non-adjacent ranges.
                    let (t1, t2) = (text(r1), text(r2));
                    c.replace(r1.0, r1.1, t2).is_ok() && c.replace(r2.0, r2.1, t1).is_ok()
                } else {
                    let e = super::util::whole_lines_removal(
                        &src.raw,
                        shape.else_loc.0,
                        shape.else_loc.1,
                    );
                    c.remove(e.begin, e.end).is_ok()
                }
            };
            if !ok {
                self.error(
                    begin,
                    "Parser::ClobberingError",
                    "Parser::Source::TreeRewriter detected clobbering",
                );
                return false;
            }
            offense.correctable = true;
            offense.corrector = Some(c);
            corrected = true;
        }
        self.out.push(offense);
        corrected
    }
}
