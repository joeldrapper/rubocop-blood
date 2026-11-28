//! `Style/NegatedWhile`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `while`/`until` node
//! (`on_while`, aliased `on_until`) with
//! `NegativeConditional#check_negative_conditional` and corrects it with
//! `ConditionCorrector.correct_negative_condition`. Both are reused from
//! [`super::style_negated_if::negative_conditional`]; the cop has no options.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `while`/`until` are Prism's `WhileNode`/`UntilNode` without
//!   the `begin_modifier` flag. `begin ... end while x` is Parser's
//!   `while_post`/`until_post`, which `on_while` never sees, so it is
//!   skipped (its children are still visited).
//! * `node.keyword`/`node.inverse_keyword` are fixed per node type
//!   (`while`/`until`); the keyword range is `while_keyword_loc`/
//!   `until_keyword_loc`.
//! * `node.if_type? && node.else?` is always false, so `has_else` is false.
//! * The offense is the whole node (for a modifier, from the body to the end
//!   of the condition), as Prism's location gives it.
//!
//! Upstream quirk reproduced: a condition whose innermost parentheses are
//! empty but nested (`while (()); end`, `x until (a; ())`) makes the
//! unwrapping loop call `begin_type?` on `nil`; upstream's `NoMethodError`
//! is reported as a cop error at the loop node, with no offense.

use super::style_negated_if::negative_conditional::{self, Negation};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, UntilNode, Visit, WhileNode};

pub const COP_NAME: &str = "Style/NegatedWhile";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NegatedWhile),
    notes: "zero diffs (offenses + corrections): spec corpus, 5 repos default/src, autocorrect -a/-A on rails/mastodon/discourse and -A on rubocop specs, adversarial inputs incl. `begin...end while !x` and the `while (())` NoMethodError",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NegatedWhile;

struct Config;

impl super::NativeCop for NegatedWhile {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    /// `on_while` / `on_until`.
    fn check(
        &mut self,
        loc: Location<'_>,
        keyword: Location<'_>,
        predicate: Node<'_>,
        (current, inverse): (&str, &str),
    ) {
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        match negative_conditional::check_negative_conditional(predicate, false) {
            Negation::None => {}
            Negation::Error => {
                self.file.cop_error(negative_conditional::begin_type_error(
                    COP_NAME,
                    self.file.source,
                    begin,
                ));
            }
            Negation::Single(call) => {
                let edits = negative_conditional::correct_negative_condition(
                    self.file.source,
                    (keyword.start() as usize, keyword.end() as usize),
                    inverse,
                    &call,
                );
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: negative_conditional::message(inverse, current),
                    begin,
                    end,
                    correctable: true,
                    edits,
                    ..Default::default()
                });
            }
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        if !node.is_begin_modifier() {
            self.check(
                node.location(),
                node.while_keyword_loc(),
                node.predicate(),
                ("while", "until"),
            );
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        if !node.is_begin_modifier() {
            self.check(
                node.location(),
                node.until_keyword_loc(),
                node.predicate(),
                ("until", "while"),
            );
        }
        ruby_prism::visit_until_node(self, node);
    }
}
