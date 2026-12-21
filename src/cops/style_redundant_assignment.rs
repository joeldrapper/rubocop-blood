//! `Style/RedundantAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_branch` on the body of every `def`
//! and `defs`, descending through `case`/`case_match` branches, non-modifier
//! non-ternary `if`s, `rescue`/`resbody` children, the `ensure` branch, and
//! the last child of a `begin`/`kwbegin`. A `begin`/`kwbegin` whose last two
//! children are `(lvasgn name expr)` and `(lvar name)` is an offense on the
//! `lvasgn`; its correction replaces the assignment with `expr`'s source
//! and removes the `lvar`, unless a comment starts on any line from the
//! assignment's first line through the `lvar`'s line (then the corrector
//! stays empty and the offense is not correctable).
//!
//! Parser-vs-Prism mapping:
//!
//! * A branch or body held in a `StatementsNode`: no statements is `nil`,
//!   one is that node, two or more are a Parser `begin` of them. An endless
//!   def's body is a one-statement `StatementsNode` too.
//! * `ParenthesesNode`: a `begin` of its statements (any number).
//! * Keyword `BeginNode`: `kwbegin`; its children are its statements, or
//!   the single `rescue`/`ensure` node when it has a `rescue`/`ensure`
//!   clause (that child is never an assignment, so the `kwbegin` only
//!   recurses into it).
//! * Implicit `BeginNode` (a `def` body with `rescue`/`ensure`): `ensure`
//!   when it has an ensure clause (only the ensure clause's body is
//!   checked, as `EnsureNode#branch`), otherwise `rescue`, whose children
//!   are the main body, each `resbody` (whose exception list and variable
//!   are never checked types; only its body matters) and the `else` body.
//! * `RescueModifierNode` (`a rescue b`): Parser's `rescue` with `a` as body
//!   and a `resbody` with body `b`.
//! * `IfNode`: `if`; a ternary has no `if_keyword_loc`, a modifier no
//!   `end_keyword_loc` (an `elsif` always has one, and is never a modifier
//!   upstream since its keyword is not `if`). An `elsif` is the `else`
//!   branch. `UnlessNode` is `if` with the branches swapped (the order does
//!   not matter here); a modifier has no `end_keyword_loc`.
//! * `CaseNode`/`CaseMatchNode`: `when`/`in` bodies and the `else` body.
//! * `lvasgn`/`lvar`: `LocalVariableWriteNode`/`LocalVariableReadNode`,
//!   names compared as bytes.

use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BeginNode, DefNode, Node, StatementsNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/RedundantAssignment";

const MSG: &str = "Redundant assignment before returning detected.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantAssignment),
    notes: "0 diffs: spec corpus, corpus (own/default config), autocorrect -a/-A (repos and specs); no options",
};

pub struct RedundantAssignment;

struct Cfg;

impl super::NativeCop for RedundantAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            comment_lines: None,
            offenses: vec![],
        };
        w.walk(file.nodes());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// 0-based start lines of the file's comments, built on first use.
    comment_lines: Option<HashSet<usize>>,
    offenses: Vec<Offense>,
}

fn stmts<'pr>(s: Option<StatementsNode<'pr>>) -> Vec<Node<'pr>> {
    s.map(|s| s.body().iter().collect()).unwrap_or_default()
}

impl Walker<'_, '_> {
    /// `check_branch` of a Parser node held in a `StatementsNode`.
    fn check_stmts(&mut self, s: Option<StatementsNode<'_>>) {
        let children = stmts(s);
        match children.len() {
            0 => {}
            1 => self.check_branch(&children[0]),
            _ => self.check_begin_node(&children),
        }
    }

    /// `check_branch` of a Parser node that is one Prism node.
    fn check_branch(&mut self, node: &Node<'_>) {
        if let Some(n) = node.as_case_node() {
            for c in n.conditions().iter() {
                if let Some(w) = c.as_when_node() {
                    self.check_stmts(w.statements());
                }
            }
            if let Some(e) = n.else_clause() {
                self.check_stmts(e.statements());
            }
        } else if let Some(n) = node.as_case_match_node() {
            for c in n.conditions().iter() {
                if let Some(i) = c.as_in_node() {
                    self.check_stmts(i.statements());
                }
            }
            if let Some(e) = n.else_clause() {
                self.check_stmts(e.statements());
            }
        } else if let Some(n) = node.as_if_node() {
            if n.if_keyword_loc().is_none() || n.end_keyword_loc().is_none() {
                return;
            }
            self.check_stmts(n.statements());
            if let Some(s) = n.subsequent() {
                match s.as_else_node() {
                    Some(e) => self.check_stmts(e.statements()),
                    None => self.check_branch(&s),
                }
            }
        } else if let Some(n) = node.as_unless_node() {
            if n.end_keyword_loc().is_none() {
                return;
            }
            self.check_stmts(n.statements());
            if let Some(e) = n.else_clause() {
                self.check_stmts(e.statements());
            }
        } else if let Some(n) = node.as_rescue_modifier_node() {
            self.check_branch(&n.expression());
            self.check_branch(&n.rescue_expression());
        } else if let Some(n) = node.as_begin_node() {
            let exception = n.rescue_clause().is_some() || n.ensure_clause().is_some();
            if n.begin_keyword_loc().is_none() {
                if exception {
                    self.check_exception(&n);
                }
            } else if exception {
                // A `kwbegin` whose only child is the `rescue`/`ensure`.
                self.check_exception(&n);
            } else {
                let children = stmts(n.statements());
                self.check_begin_node(&children);
            }
        } else if let Some(n) = node.as_parentheses_node() {
            let children = match n.body() {
                None => vec![],
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().collect(),
                    None => vec![b],
                },
            };
            self.check_begin_node(&children);
        }
    }

    /// The Parser `ensure` or `rescue` node of a `BeginNode`.
    fn check_exception(&mut self, n: &BeginNode<'_>) {
        if let Some(e) = n.ensure_clause() {
            // `check_ensure_node`: only `EnsureNode#branch`.
            self.check_stmts(e.statements());
            return;
        }
        // `check_rescue_node`: body, every `resbody`, `else`.
        self.check_stmts(n.statements());
        let mut r = n.rescue_clause();
        while let Some(rc) = r {
            self.check_stmts(rc.statements());
            r = rc.subsequent();
        }
        if let Some(e) = n.else_clause() {
            self.check_stmts(e.statements());
        }
    }

    /// `check_begin_node` on a Parser `begin`/`kwbegin` with `children`.
    fn check_begin_node(&mut self, children: &[Node<'_>]) {
        let n = children.len();
        if n >= 2
            && let (Some(asgn), Some(read)) = (
                children[n - 2].as_local_variable_write_node(),
                children[n - 1].as_local_variable_read_node(),
            )
            && asgn.name().as_slice() == read.name().as_slice()
        {
            let loc = asgn.location();
            let value = asgn.value().location();
            let rloc = read.location();
            self.add_offense(
                (loc.start() as usize, loc.end() as usize),
                (value.start() as usize, value.end() as usize),
                (rloc.start() as usize, rloc.end() as usize),
            );
            return;
        }
        if let Some(last) = children.last() {
            self.check_branch(last);
        }
    }

    fn add_offense(&mut self, asgn: (usize, usize), value: (usize, usize), read: (usize, usize)) {
        let src = self.file.source;
        let idx = src.line_index();
        let (l0, l1) = (idx.line_of(asgn.0), idx.line_of(read.0));
        let comments = self.comment_lines.get_or_insert_with(|| {
            self.file
                .parse
                .comments()
                .map(|c| idx.line_of(c.location().start() as usize))
                .collect()
        });
        let edits = if (l0..=l1).any(|l| comments.contains(&l)) {
            None
        } else {
            Some(vec![
                Edit {
                    begin: asgn.0,
                    end: asgn.1,
                    replacement: src.text(value.0, value.1).as_bytes().to_vec(),
                    replacement_json: None,
                },
                Edit {
                    begin: read.0,
                    end: read.1,
                    replacement: vec![],
                    replacement_json: None,
                },
            ])
        };
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            asgn.0,
            asgn.1,
            edits,
        ));
    }
}

impl Walker<'_, '_> {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        for (_, node) in nodes.of(super::nodes::Kind::DefNode) {
            self.at_def(&node.as_def_node().unwrap());
        }
    }

    fn at_def(&mut self, node: &DefNode<'_>) {
        if let Some(body) = node.body() {
            match body.as_statements_node() {
                Some(s) => self.check_stmts(Some(s)),
                None => self.check_branch(&body),
            }
        }
    }
}
