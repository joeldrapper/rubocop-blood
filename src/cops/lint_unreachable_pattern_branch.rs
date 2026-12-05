//! `Lint/UnreachablePatternBranch`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) walks a `case_match`'s `in_pattern` branches
//! in order. Once a branch has an unguarded catch-all pattern, every later
//! `in` branch is flagged (whole `in_pattern` node), and so is the `else`
//! keyword if there is one. The cop needs Ruby 2.7 (the runner applies
//! `minimum_target_ruby_version`). It does not autocorrect. Parser-vs-Prism
//! mapping:
//!
//! * `case_match` = CaseMatchNode; `in_pattern_branches` = its `conditions`
//!   (InNodes); `loc.else` = the ElseNode's `else_keyword_loc` (an empty
//!   `else` is still `else?`, as Parser's `empty_else`).
//! * The guard (`in_pattern.children[1]`, an `if_guard`/`unless_guard`) is
//!   Prism's wrapping of the pattern in a modifier IfNode/UnlessNode whose
//!   only statement is the real pattern and whose `predicate` is the guard
//!   condition.
//! * `catch_all_pattern?`: `match_var` = LocalVariableTargetNode (`x`, `_`);
//!   `match_as` (left side) = CapturePatternNode's `value`; `begin` (a
//!   parenthesized pattern) = ParenthesesNode's `body`; `match_alt` =
//!   AlternationPatternNode (either side). Everything else is not a
//!   catch-all.
//! * The `in_pattern` range is Parser's `keyword_map`: from `in` to the end
//!   of the last non-nil child of `[pattern, guard, body]`, so a `then`
//!   keyword is never included (Prism's InNode location includes it when
//!   there is no body). The body's end is the StatementsNode's end; the
//!   guard's end is its predicate's end.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CaseMatchNode, Node, Visit};

pub const COP_NAME: &str = "Lint/UnreachablePatternBranch";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnreachablePatternBranch),
    notes: "zero diffs: spec corpus, 5 repos default/src (0 offenses there), \
            edge cases (parenthesized/alias/alternation catch-alls, guards, \
            `then` without body, empty/nested else) at TargetRubyVersion \
            2.6/2.7/3.4; no options, no autocorrect",
};

const MSG: &str = "Unreachable `in` pattern branch detected.";
const MSG_ELSE: &str = "Unreachable `else` branch detected.";

pub struct UnreachablePatternBranch;

pub struct Cfg;

impl super::NativeCop for UnreachablePatternBranch {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// Splits an `in` branch's Prism pattern into Parser's pattern and guard
/// condition.
fn pattern_and_guard<'pr>(pattern: Node<'pr>) -> (Node<'pr>, Option<Node<'pr>>) {
    let guarded = match &pattern {
        Node::IfNode { .. } => {
            let i = pattern.as_if_node().unwrap();
            i.if_keyword_loc()
                .and_then(|_| Some((i.statements()?, i.predicate())))
        }
        Node::UnlessNode { .. } => {
            let u = pattern.as_unless_node().unwrap();
            u.statements().map(|s| (s, u.predicate()))
        }
        _ => None,
    };
    match guarded.and_then(|(s, g)| s.body().iter().next().map(|p| (p, g))) {
        Some((p, g)) => (p, Some(g)),
        None => (pattern, None),
    }
}

fn catch_all_pattern(pattern: &Node<'_>) -> bool {
    match pattern {
        Node::LocalVariableTargetNode { .. } => true,
        Node::CapturePatternNode { .. } => {
            catch_all_pattern(&pattern.as_capture_pattern_node().unwrap().value())
        }
        Node::ParenthesesNode { .. } => pattern
            .as_parentheses_node()
            .unwrap()
            .body()
            .is_some_and(|b| catch_all_pattern(&b)),
        Node::AlternationPatternNode { .. } => {
            let alt = pattern.as_alternation_pattern_node().unwrap();
            catch_all_pattern(&alt.left()) || catch_all_pattern(&alt.right())
        }
        _ => false,
    }
}

impl Walker {
    fn add(&mut self, begin: usize, end: usize, msg: &str) {
        if !self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                msg.to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    fn on_case_match(&mut self, node: &CaseMatchNode<'_>) {
        let mut catch_all_found = false;
        for cond in node.conditions().iter() {
            let Some(in_node) = cond.as_in_node() else {
                continue;
            };
            let (pattern, guard) = pattern_and_guard(in_node.pattern());
            if catch_all_found {
                let end = match (in_node.statements(), &guard) {
                    (Some(s), _) => s.location().end(),
                    (None, Some(g)) => g.location().end(),
                    (None, None) => pattern.location().end(),
                };
                self.add(in_node.in_keyword_loc().start() as usize, end as usize, MSG);
                continue;
            }
            if guard.is_none() && catch_all_pattern(&pattern) {
                catch_all_found = true;
            }
        }
        if !catch_all_found {
            return;
        }
        if let Some(e) = node.else_clause() {
            let kw = e.else_keyword_loc();
            self.add(kw.start() as usize, kw.end() as usize, MSG_ELSE);
        }
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_case_match_node(&mut self, node: &CaseMatchNode<'pr>) {
        self.on_case_match(node);
        ruby_prism::visit_case_match_node(self, node);
    }
}
