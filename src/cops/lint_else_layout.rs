//! `Lint/ElseLayout`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` for every Parser `if` node: `if`,
//! `unless` and each `elsif` (a nested `if` in Parser), skipping ternaries,
//! a `then` conditional whose else branch is not a `begin`, and single-line
//! nodes. It then looks at the node's `else` (or, for an `if` keyword whose
//! else is an `elsif`, at that `elsif`'s `else`, bypassing the `elsif`'s own
//! guards) and flags the else body's first expression when it shares the
//! `else` keyword's line. Parser-vs-Prism mapping:
//!
//! * The else branch is a `begin` when the body has two or more statements
//!   (its first child is the first statement) or is one parenthesized
//!   expression (its first child is the first statement inside, none for
//!   `()`).
//! * `then?` is `loc.begin` reading `then`. Under `parser_prism` the
//!   translation takes Prism's `then_keyword_loc`, which for an `elsif`
//!   without `then` can be a stale earlier `then`; we read the same field.
//!   Under `parser_whitequark` only a `then` after the condition counts.
//! * `single_line?` of an `elsif` ends at its else body (Parser's
//!   `condition_map` with no `end` token), of an `if`/`unless` at `end`.
//! * The correction inserts a newline after `else` (`insert_after` on the
//!   keyword) and replaces the gap up to the expression with
//!   `Alignment#indentation` of the node owning the `else` (its character
//!   column plus `IndentationWidth`, or `Layout/IndentationWidth: Width`, or
//!   2), built as a `Corrector` with upstream's two calls in order.

use super::util::{column, line0, offense};
use crate::config::value::Value;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{IfNode, Location, Node, UnlessNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/ElseLayout";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ElseLayout),
    notes: "a non-integer or negative `IndentationWidth`/`Width` goes to the bridge",
};

const MSG: &str = "Odd `else` layout detected. Did you mean to use `elsif`?";

pub struct ElseLayout;

struct Settings {
    width: usize,
}

/// A non-negative integer setting; `None` for unset/`nil`/`false` (Ruby's
/// `||` falls through).
fn width_param(v: Option<&Value>) -> Result<Option<usize>, String> {
    match v {
        None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
        Some(Value::Int(i)) if *i >= 0 => Ok(Some(*i as usize)),
        Some(other) => Err(format!("unsupported IndentationWidth {}", other.to_s())),
    }
}

impl super::NativeCop for ElseLayout {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let own = width_param(cop_config.get("IndentationWidth"))?;
        let width = match own {
            Some(w) => w,
            None => {
                let iw = config.for_cop("Layout/IndentationWidth");
                width_param(iw.and_then(|c| c.get("Width")))?.unwrap_or(2)
            }
        };
        if config.parser_engine() != "parser_prism" && config.parser_engine() != "parser_whitequark"
        {
            return Err("unsupported ParserEngine".into());
        }
        Ok(Box::new(Settings { width }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            width: self.width,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            seen: HashSet::new(),
            out: vec![],
        };
        use super::nodes::Kind;
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]) {
            let node = nodes.node(id);
            let c = if let Some(n) = node.as_if_node() {
                Cond::of_if(&n)
            } else if let Some(n) = node.as_unless_node() {
                Cond::of_unless(&n)
            } else {
                None
            };
            if let Some(c) = c {
                w.on_if(&c);
            }
        }
        w.out
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    width: usize,
    whitequark: bool,
    seen: HashSet<(usize, usize)>,
    out: Vec<Offense>,
}

/// The parts of a Parser `if` node the cop reads.
struct Cond<'pr> {
    /// Start of the keyword (`if`/`elsif`/`unless`): the node's column.
    start: usize,
    /// End of the node's expression (for `single_line?`).
    end: usize,
    predicate_end: usize,
    then_loc: Option<Location<'pr>>,
    /// The `else` keyword when the node's else is a plain `else`.
    else_kw: Option<Location<'pr>>,
    /// The else body's statements (empty when there is none).
    else_body: Vec<Node<'pr>>,
    /// The `elsif` node when the node's else is one.
    elsif: Option<IfNode<'pr>>,
    /// The keyword is `if` (`IfNode#if?`).
    is_if: bool,
}

fn stmts<'pr>(s: Option<ruby_prism::StatementsNode<'pr>>) -> Vec<Node<'pr>> {
    s.map(|s| s.body().iter().collect()).unwrap_or_default()
}

impl<'pr> Cond<'pr> {
    /// `None` for ternaries and modifier forms (which have no `else`).
    fn of_if(node: &IfNode<'pr>) -> Option<Cond<'pr>> {
        let kw = node.if_keyword_loc()?;
        let loc = node.location();
        if kw.start() as usize != loc.start() as usize {
            return None;
        }
        let is_if = kw.as_slice() == b"if";
        let (else_kw, else_body, elsif) = match node.subsequent() {
            Some(sub) => {
                if let Some(e) = sub.as_else_node() {
                    (Some(e.else_keyword_loc()), stmts(e.statements()), None)
                } else {
                    (None, vec![], sub.as_if_node())
                }
            }
            None => (None, vec![], None),
        };
        let end = if is_if {
            loc.end() as usize
        } else {
            // `condition_map` without an `end` token: the else body, else
            // the `else` keyword (only reached with a plain `else`; an
            // `elsif` or no else never gets an offense from this node).
            match (else_body.last(), &else_kw) {
                (Some(last), _) => last.location().end() as usize,
                (None, Some(k)) => k.end() as usize,
                (None, None) => loc.end() as usize,
            }
        };
        Some(Cond {
            start: kw.start() as usize,
            end,
            predicate_end: node.predicate().location().end() as usize,
            then_loc: node.then_keyword_loc(),
            else_kw,
            else_body,
            elsif,
            is_if,
        })
    }

    fn of_unless(node: &UnlessNode<'pr>) -> Option<Cond<'pr>> {
        let kw = node.unless_keyword_loc();
        let loc = node.location();
        if kw.start() as usize != loc.start() as usize {
            return None;
        }
        let (else_kw, else_body) = match node.else_clause() {
            Some(e) => (Some(e.else_keyword_loc()), stmts(e.statements())),
            None => (None, vec![]),
        };
        Some(Cond {
            start: kw.start() as usize,
            end: loc.end() as usize,
            predicate_end: node.predicate().location().end() as usize,
            then_loc: node.then_keyword_loc(),
            else_kw,
            else_body,
            elsif: None,
            is_if: false,
        })
    }

    /// `else_branch&.begin_type?` (an `elsif` is an `if`).
    fn else_is_begin(&self) -> bool {
        match self.else_body.as_slice() {
            [] => false,
            [one] => one.as_parentheses_node().is_some(),
            _ => true,
        }
    }

    /// The else branch's first expression as Parser sees it (`begin`'s first
    /// child, or the branch itself), when the else is a plain `else`.
    fn first_else(&self) -> Option<(usize, usize)> {
        let range = |n: &Node<'_>| (n.location().start() as usize, n.location().end() as usize);
        match self.else_body.as_slice() {
            [] => None,
            [one] => match one.as_parentheses_node() {
                Some(p) => {
                    let body = p.body()?;
                    match body.as_statements_node() {
                        Some(s) => s.body().iter().next().map(|n| range(&n)),
                        None => Some(range(&body)),
                    }
                }
                None => Some(range(one)),
            },
            [first, ..] => Some(range(first)),
        }
    }
}

impl Walker<'_, '_> {
    fn on_if(&mut self, c: &Cond<'_>) {
        let src = self.file.source;
        if self.then(c) && !c.else_is_begin() {
            return;
        }
        if line0(src, c.start) == line0(src, c.end) {
            return;
        }
        self.check(c);
    }

    /// `then?`: `loc.begin` is a `then`.
    fn then(&self, c: &Cond<'_>) -> bool {
        match &c.then_loc {
            Some(t) => {
                t.as_slice() == b"then"
                    && (!self.whitequark || t.start() as usize >= c.predicate_end)
            }
            None => false,
        }
    }

    fn check(&mut self, c: &Cond<'_>) {
        if c.else_kw.is_some() {
            self.check_else(c);
        } else if c.is_if
            && let Some(e) = &c.elsif
            && let Some(ec) = Cond::of_if(e)
        {
            // `check(else_branch)`: the `elsif`'s own `else` (`check_else`
            // returns at once unless it is plain); an `elsif` is not `if?`,
            // so no deeper.
            self.check_else(&ec);
        }
    }

    fn check_else(&mut self, c: &Cond<'_>) {
        let Some(else_kw) = &c.else_kw else { return };
        let Some((b, e)) = c.first_else() else { return };
        let src = self.file.source;
        let else_end = else_kw.end() as usize;
        if line0(src, b) != line0(src, else_kw.start() as usize) {
            return;
        }
        if !self.seen.insert((b, e)) {
            return;
        }
        let indent = " ".repeat(column(src, c.start) + self.width);
        // `corrector.insert_after(node.loc.else, "\n")`, then
        // `corrector.replace(range_between(else.end_pos, first_else.begin_pos),
        // indentation(node))`.
        let mut corrector = Corrector::new(src.raw.len());
        let built = corrector
            .insert_after(else_kw.start() as usize, else_end, "\n")
            .and_then(|()| corrector.replace(else_end, b, indent));
        let mut o = offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            b,
            e,
            built.is_ok().then(Vec::new),
        );
        if built.is_ok() {
            o.corrector = Some(corrector);
        }
        self.out.push(o);
    }
}
