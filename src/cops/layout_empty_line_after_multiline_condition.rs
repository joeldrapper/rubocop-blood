//! `Layout/EmptyLineAfterMultilineCondition`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) wants an empty line after a multiline condition
//! of an `if`/`unless`/`elsif`, `while`/`until` (and their modifier and
//! `begin ... end while` forms), the conditions of a `when`, and the
//! exceptions of a `rescue` clause, unless the body starts on the
//! condition's last line. The correction inserts a line break after the
//! condition's last line (`range_by_whole_lines` + `insert_after`).
//!
//! Parser shapes and their Prism nodes:
//! - `if` (not ternary): `IfNode` with an `if`/`elsif` keyword, `UnlessNode`.
//!   `if_branch` is normalized for `unless`, so it is always `statements`.
//!   Modifier forms (`if`/`unless` keyword, no `end`; `elsif` never is one)
//!   are checked against their right sibling only when their parent is a
//!   `begin`/`kwbegin`, i.e. when they are a non-last element of a Prism
//!   `StatementsNode` (every Prism statement list of two or more is a
//!   Parser `begin`/`kwbegin`, and a list of one has no right sibling).
//! - `while`/`until`: `WhileNode`/`UntilNode`; modifier when it has no
//!   `end_keyword_loc`. `while_post`/`until_post` (`is_begin_modifier`) is
//!   handled as a modifier, as `on_while_post` does.
//! - `case`/`when`: `CaseNode` (not `CaseMatchNode`) and its `WhenNode`s.
//! - `rescue`/`resbody`: every `RescueNode` clause; `RescueModifierNode` has
//!   no exceptions and never registers.
//!
//! Lines are `processed_source.lines` (the `__END__` cut never matters: a
//! checked line is always followed by code). No tokens.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    CaseNode, IfNode, Node, RescueNode, StatementsNode, UnlessNode, UntilNode, WhileNode,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/EmptyLineAfterMultilineCondition";

const MSG: &str = "Use empty line after multiline condition.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyLineAfterMultilineCondition),
    notes: "0 diffs incl. -a/-A: spec corpus (9 offenses), 5 default repos default + enabled config (1097), edge cases (all node shapes and parents, block/lambda conditions, heredocs, comments, tabs, CRLF, BOM, multibyte, __END__; 65); no options",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyLineAfterMultilineCondition;

struct Settings;

impl super::NativeCop for EmptyLineAfterMultilineCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: file.source,
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::StatementsNode,
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::WhileNode,
            Kind::UntilNode,
            Kind::CaseNode,
            Kind::RescueNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_statements_node() {
                v.visit_statements_node(&n);
            } else if let Some(n) = node.as_if_node() {
                v.visit_if_node(&n);
            } else if let Some(n) = node.as_unless_node() {
                v.visit_unless_node(&n);
            } else if let Some(n) = node.as_while_node() {
                v.visit_while_node(&n);
            } else if let Some(n) = node.as_until_node() {
                v.visit_until_node(&n);
            } else if let Some(n) = node.as_case_node() {
                v.visit_case_node(&n);
            } else if let Some(n) = node.as_rescue_node() {
                v.visit_rescue_node(&n);
            }
        }
        v.offenses
    }
}

/// A Parser expression range, as byte offsets into the raw source.
#[derive(Clone, Copy)]
struct Rng {
    begin: usize,
    end: usize,
}

impl Rng {
    fn of(node: &Node<'_>) -> Rng {
        let loc = node.location();
        Rng {
            begin: loc.start() as usize,
            end: loc.end() as usize,
        }
    }
}

struct Checker<'a> {
    src: &'a SourceFile,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_> {
    /// 0-based line of `byte`.
    fn line0(&self, byte: usize) -> usize {
        crate::cops::util::line0(self.src, byte)
    }

    /// `Node#first_line` (0-based).
    fn first_line(&self, r: Rng) -> usize {
        self.line0(r.begin)
    }

    /// `Node#last_line` (0-based).
    fn last_line(&self, r: Rng) -> usize {
        self.line0(r.end)
    }

    /// `check_condition`.
    fn check_condition(&mut self, predicate: &Node<'_>, following: Option<usize>) {
        let condition = Rng::of(predicate);
        if !self.multiline(predicate, condition) {
            return;
        }
        let last = self.last_line(condition);
        if self.next_line_empty(last) || body_on_line(following, last) {
            return;
        }
        self.add(condition, condition);
    }

    /// `Node#multiline?`, which `BlockNode` (blocks and lambdas) overrides
    /// to compare the lines of its `{`/`do` and `}`/`end`.
    fn multiline(&self, node: &Node<'_>, r: Rng) -> bool {
        let block = if let Some(call) = node.as_call_node() {
            call.block()
        } else if let Some(sup) = node.as_super_node() {
            sup.block()
        } else if let Some(sup) = node.as_forwarding_super_node() {
            sup.block().map(|b| b.as_node())
        } else {
            None
        };
        let delimiters = if let Some(block) = block.as_ref().and_then(|b| b.as_block_node()) {
            Some((block.opening_loc(), block.closing_loc()))
        } else {
            node.as_lambda_node()
                .map(|l| (l.opening_loc(), l.closing_loc()))
        };
        match delimiters {
            Some((open, close)) => {
                self.line0(open.start() as usize) != self.line0(close.start() as usize)
            }
            None => self.first_line(r) != self.last_line(r),
        }
    }

    /// `next_line_empty?`: `processed_source[line].blank?` with the 1-based
    /// `line`, i.e. the line after the 0-based `last0`; `nil` (past the
    /// end) is blank. `String#blank?` is `lstrip.empty?`.
    fn next_line_empty(&self, last0: usize) -> bool {
        let next = last0 + 1;
        if next >= self.src.line_count() {
            return true;
        }
        self.src
            .line_text(next)
            .bytes()
            .all(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' | b'\0'))
    }

    /// `on_if` / `on_while` / `on_until` for the non-modifier forms:
    /// `check_condition(node.condition, node.if_branch / node.body)`.
    fn check_block_form(&mut self, predicate: &Node<'_>, body: Option<StatementsNode<'_>>) {
        let following = body.as_ref().and_then(first_statement_line_start);
        let following = following.map(|b| self.line0(b));
        self.check_condition(predicate, following);
    }

    /// The modifier forms, when `followed_by_statement?`:
    /// `check_condition(node.condition, node.right_sibling)`.
    fn check_modifier(&mut self, node: &Node<'_>, sibling: &Node<'_>) {
        let predicate = if let Some(n) = node.as_if_node() {
            if !is_modifier_if(&n) {
                return;
            }
            n.predicate()
        } else if let Some(n) = node.as_unless_node() {
            if n.end_keyword_loc().is_some() {
                return;
            }
            n.predicate()
        } else if let Some(n) = node.as_while_node() {
            if n.end_keyword_loc().is_some() {
                return;
            }
            n.predicate()
        } else if let Some(n) = node.as_until_node() {
            if n.end_keyword_loc().is_some() {
                return;
            }
            n.predicate()
        } else {
            return;
        };
        let following = self.line0(sibling.location().start() as usize);
        self.check_condition(&predicate, Some(following));
    }

    /// `on_case`, for each `when` branch.
    fn check_when(&mut self, when: &ruby_prism::WhenNode<'_>) {
        let conditions: Vec<Node<'_>> = when.conditions().iter().collect();
        let (Some(first), Some(last)) = (conditions.first(), conditions.last()) else {
            return;
        };
        let last = Rng::of(last);
        let last_line = self.last_line(last);
        // multiline_when_condition?
        if self.first_line(Rng::of(first)) == last_line {
            return;
        }
        let body = when.statements();
        let following = body
            .as_ref()
            .and_then(first_statement_line_start)
            .map(|b| self.line0(b));
        if self.next_line_empty(last_line) || body_on_line(following, last_line) {
            return;
        }
        // The `when` node's expression: the keyword to the body's end, or
        // to the last condition's end without a body (`keyword_map`).
        let end = body
            .as_ref()
            .and_then(last_statement_end)
            .unwrap_or(last.end);
        let range = Rng {
            begin: when.when_keyword_loc().start() as usize,
            end,
        };
        self.add(range, last);
    }

    /// `on_rescue`, for one `resbody` branch.
    fn check_resbody(&mut self, node: &RescueNode<'_>) {
        let exceptions: Vec<Node<'_>> = node.exceptions().iter().collect();
        // multiline_rescue_exceptions?
        if exceptions.len() <= 1 {
            return;
        }
        let first = Rng::of(&exceptions[0]);
        let last = Rng::of(&exceptions[exceptions.len() - 1]);
        let last_line = self.last_line(last);
        if self.first_line(first) == last_line {
            return;
        }
        let body = node.statements();
        let following = body
            .as_ref()
            .and_then(first_statement_line_start)
            .map(|b| self.line0(b));
        if self.next_line_empty(last_line) || body_on_line(following, last_line) {
            return;
        }
        // The `resbody` expression (`rescue_body_map`): the keyword to the
        // body, else `then`, else the variable, else the exception list.
        let end = body
            .as_ref()
            .and_then(last_statement_end)
            .or_else(|| node.then_keyword_loc().map(|l| l.end() as usize))
            .or_else(|| node.reference().map(|r| r.location().end() as usize))
            .unwrap_or(last.end);
        let range = Rng {
            begin: node.keyword_loc().start() as usize,
            end,
        };
        self.add(range, last);
    }

    /// `add_offense(node, &autocorrect(corrected))`: the correction inserts
    /// `"\n"` after `range_by_whole_lines(corrected.source_range)`.
    fn add(&mut self, offense: Rng, corrected: Rng) {
        if !self.seen.insert((offense.begin, offense.end)) {
            return;
        }
        let begin = crate::cops::util::line_start_of(self.src, corrected.begin);
        let end = crate::cops::util::line_end_of(&self.src.raw, corrected.end);
        let mut c = Corrector::new(self.src.raw.len());
        let _ = c.insert_after(begin, end, "\n");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: offense.begin,
            end: offense.end,
            correctable: true,
            corrector: Some(c),
            ..Offense::default()
        });
    }
}

/// `body_on_line?`: `body&.first_line == line`.
fn body_on_line(following: Option<usize>, line: usize) -> bool {
    following == Some(line)
}

/// The start of a body (the first statement; a Parser `begin` of several
/// starts there too).
fn first_statement_line_start(body: &StatementsNode<'_>) -> Option<usize> {
    body.body()
        .iter()
        .next()
        .map(|n| n.location().start() as usize)
}

/// The end of a body's Parser expression (its last statement).
fn last_statement_end(body: &StatementsNode<'_>) -> Option<usize> {
    body.body()
        .iter()
        .last()
        .map(|n| n.location().end() as usize)
}

/// `IfNode#modifier_form?`: an `if` keyword (not `elsif`, not a ternary)
/// and no `end`.
fn is_modifier_if(node: &IfNode<'_>) -> bool {
    node.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if") && node.end_keyword_loc().is_none()
}

impl<'pr> Checker<'_> {
    /// Modifier forms: `followed_by_statement?` holds for every element of
    /// a statement list but the last.
    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let body: Vec<Node<'pr>> = node.body().iter().collect();
        for pair in body.windows(2) {
            self.check_modifier(&pair[0], &pair[1]);
        }
    }

    /// `on_if`, non-modifier `if` and `elsif` (ternaries have no keyword).
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        if node.if_keyword_loc().is_some() && !is_modifier_if(node) {
            self.check_block_form(&node.predicate(), node.statements());
        }
    }

    /// `on_if`, non-modifier `unless`.
    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        if node.end_keyword_loc().is_some() {
            self.check_block_form(&node.predicate(), node.statements());
        }
    }

    /// `on_while`, non-modifier form.
    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        if node.end_keyword_loc().is_some() {
            self.check_block_form(&node.predicate(), node.statements());
        }
    }

    /// `on_until`, non-modifier form.
    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        if node.end_keyword_loc().is_some() {
            self.check_block_form(&node.predicate(), node.statements());
        }
    }

    /// `on_case`.
    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        for when in node.conditions().iter() {
            if let Some(when) = when.as_when_node() {
                self.check_when(&when);
            }
        }
    }

    /// `on_rescue`, one clause at a time.
    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        self.check_resbody(node);
    }
}
