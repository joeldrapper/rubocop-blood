//! `Style/UnlessLogicalOperators`, matched on Prism's AST.
//!
//! Upstream's `on_if` only looks at `unless` nodes, then by `EnforcedStyle`:
//!
//! * `forbid_mixed_logical_operators`: the condition itself is an `or`
//!   holding an `and` anywhere below it (`` (if (or <`and ...>) ...) ``), or
//!   an `and` holding an `or`, or the `and` nodes of the condition (itself
//!   and `each_descendant(:and)`) mix `&&` with `and`, or its `or` nodes mix
//!   `||` with `or`;
//! * `forbid_logical_operators`: the condition itself is an `and` or `or`.
//!
//! The offense is the whole `unless` node; there is no correction.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `unless` is an `if` node; Prism's is an `UnlessNode`. The
//!   `unless` of a pattern guard (`in x unless y`) is an `InNode`'s pattern
//!   in Prism but Parser's `unless_guard`, which `on_if` never sees, so it
//!   is skipped (its children are still visited).
//! * Parser's `and`/`or` are Prism's `AndNode`/`OrNode` (both spellings);
//!   the operator is `operator_loc`. Every descendant counts, also inside
//!   blocks, `def`s, string interpolation or nested `unless`es.
//!
//! Upstream quirks reproduced: parentheses around the whole condition are a
//! `begin` node, so the two "condition is an `and`/`or`" checks miss it
//! (`x unless (a || b && c)` and, with `forbid_logical_operators`,
//! `x unless (a && b)` are accepted), while the spelling checks still see
//! the descendants (`x unless (a && b and c)` is an offense).

use crate::config::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::{AndNode, InNode, Node, OrNode, UnlessNode, Visit};

pub const COP_NAME: &str = "Style/UnlessLogicalOperators";

const FORBID_MIXED_LOGICAL_OPERATORS: &str = "Do not use mixed logical operators in an `unless`.";
const FORBID_LOGICAL_OPERATORS: &str = "Do not use any logical operator in an `unless`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnlessLogicalOperators),
    notes: "0 diffs (no autocorrect upstream): copdiff spec+default+src, difftest real-world+spec, \
            both EnforcedStyles on default repos and edge file (CRLF, heredoc, multibyte, &., \
            numblock/itblock, guards) at 2.7 and 3.4 parser_prism; parenthesized whole condition missed as upstream",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct UnlessLogicalOperators;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    ForbidMixed,
    ForbidAny,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for UnlessLogicalOperators {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises unless the style is one
        // of `SupportedStyles`; leave anything unusual to the bridge.
        let name = cop_config
            .get("EnforcedStyle")
            .and_then(Value::as_str)
            .ok_or("unsupported EnforcedStyle")?;
        let style = match name {
            "forbid_mixed_logical_operators" => Style::ForbidMixed,
            "forbid_logical_operators" => Style::ForbidAny,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        let supported = cop_config
            .get("SupportedStyles")
            .map(Value::to_array)
            .unwrap_or_default();
        if !supported.iter().any(|v| v.as_str() == Some(name)) {
            return Err("EnforcedStyle not in SupportedStyles".into());
        }
        Ok(Box::new(Configured { style }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), self.style)
    }
}

fn check(root: &Node<'_>, style: Style) -> Vec<Offense> {
    let mut v = Checker {
        style,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker {
    style: Style,
    offenses: Vec<Offense>,
}

/// The `and`/`or` nodes of a condition, with their operators.
#[derive(Default)]
struct Operators {
    /// `and` nodes: whether each is spelled `&&` (else `and`).
    ands: Vec<bool>,
    /// `or` nodes: whether each is spelled `||` (else `or`).
    ors: Vec<bool>,
}

impl<'pr> Visit<'pr> for Operators {
    fn visit_and_node(&mut self, node: &AndNode<'pr>) {
        self.ands.push(node.operator_loc().as_slice() == b"&&");
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &OrNode<'pr>) {
        self.ors.push(node.operator_loc().as_slice() == b"||");
        ruby_prism::visit_or_node(self, node);
    }
}

/// Neither all of one spelling nor all of the other (empty is fine).
fn mixed(spellings: &[bool]) -> bool {
    !(spellings.iter().all(|&s| s) || spellings.iter().all(|&s| !s))
}

impl Checker {
    /// `on_if` for an `unless` node.
    fn check(&mut self, node: &UnlessNode<'_>) {
        let cond = node.predicate();
        let message = match self.style {
            Style::ForbidMixed => {
                // The condition itself counts once in each list, as
                // `each_descendant(...) << node.condition` does.
                let mut ops = Operators::default();
                ops.visit(&cond);
                let is_and = cond.as_and_node().is_some();
                let is_or = cond.as_or_node().is_some();
                // `(or <`and ...>)`: an `and` below the `or` (the `or` is
                // not one); likewise for `and`.
                let or_with_and = is_or && !ops.ands.is_empty();
                let and_with_or = is_and && !ops.ors.is_empty();
                if or_with_and || and_with_or || mixed(&ops.ands) || mixed(&ops.ors) {
                    FORBID_MIXED_LOGICAL_OPERATORS
                } else {
                    return;
                }
            }
            Style::ForbidAny => {
                if cond.as_and_node().is_some() || cond.as_or_node().is_some() {
                    FORBID_LOGICAL_OPERATORS
                } else {
                    return;
                }
            }
        };
        let loc = node.location();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.check(node);
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        // A guard is Parser's `unless_guard`, not an `if` node.
        let pattern = node.pattern();
        if let Some(guard) = pattern.as_unless_node() {
            ruby_prism::visit_unless_node(self, &guard);
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offenses = check(&result.node(), style);
        offenses.sort_by_key(|o| o.begin);
        offenses
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    #[test]
    fn forbid_mixed() {
        let s = Style::ForbidMixed;
        for bad in [
            "x unless a || b && c",
            "x unless a && b || c",
            "x unless a && b and c",
            "x unless a || b or c",
            "x unless a && b or c",
            "x unless a || b and c",
            "x unless a || (b && c) || d",
            "x unless (a && b and c)",
            "x unless foo { a and b } && c",
        ] {
            assert_eq!(
                run(bad, s),
                vec![(bad.to_string(), FORBID_MIXED_LOGICAL_OPERATORS.to_string())],
                "{bad}"
            );
        }
        for good in [
            "x unless a && b && c",
            "x unless a || b || c",
            "x unless a and b and c",
            "x unless a or b or c",
            "x unless a?",
            "x unless (a || b && c)",
            "x if a || b && c",
            "case 1\nin x unless a || b && c\nend",
        ] {
            assert!(run(good, s).is_empty(), "{good}");
        }
        assert_eq!(run("unless a || b && c\n  x\nend", s).len(), 1);
    }

    #[test]
    fn forbid_any() {
        let s = Style::ForbidAny;
        for bad in [
            "x unless a || b",
            "x unless a and b",
            "x unless a && b || c",
        ] {
            assert_eq!(
                run(bad, s),
                vec![(bad.to_string(), FORBID_LOGICAL_OPERATORS.to_string())],
                "{bad}"
            );
        }
        for good in ["x unless a", "x unless (a && b)", "x unless !(a || b)"] {
            assert!(run(good, s).is_empty(), "{good}");
        }
    }
}
