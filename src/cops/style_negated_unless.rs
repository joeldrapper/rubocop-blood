//! `Style/NegatedUnless`, matched on Prism's AST.
//!
//! Upstream's `on_if` only looks at `unless` (not `if`, `elsif` or a
//! ternary), skips the form `EnforcedStyle` leaves alone (`prefix` skips
//! modifiers, `postfix` skips the keyword form), then runs
//! `NegativeConditional#check_negative_conditional` and corrects with
//! `ConditionCorrector`; both are the shared port in
//! [`super::style_negated_if::negative_conditional`].
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `unless` is an `if` node; Prism's is an `UnlessNode`. The
//!   `unless` of a pattern guard (`in x unless y`) is an `InNode`'s
//!   pattern in Prism but Parser's `unless_guard`, which `on_if` never
//!   sees, so it is skipped (its children are still visited).
//! * `modifier_form?` (`loc.end` is nil) is a missing `end_keyword_loc`;
//!   `node.if_type? && node.else?` is an `else_clause`.
//!
//! Upstream quirk reproduced: a `()` nested in the condition's parentheses
//! (`x unless (())`, `x unless (a; ())`) raises `NoMethodError`
//! (`begin_type?` on `nil`), reported as a cop error at the `unless` node.

use super::style_negated_if::negative_conditional::{self, Negation, Style};
use crate::offense::{Offense, Severity};
use ruby_prism::{InNode, UnlessNode, Visit};

pub const COP_NAME: &str = "Style/NegatedUnless";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NegatedUnless),
    notes: "verified 0 diffs vs 1.92.3: spec corpus (7 offenses), 5 src + 5 default repos, \
            EnforcedStyle prefix/postfix (spec corpus, default repos, fixtures), \
            ISO-8859-1/Shift_JIS LF/CRLF fixtures (-a/-A byte-identical), difftest -a/-A on \
            rails/mastodon/discourse and -A on the rubocop specs; reproduces upstream's \
            NoMethodError on a `()` nested in the condition's parentheses",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NegatedUnless;

struct Config {
    style: Style,
}

impl super::NativeCop for NegatedUnless {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config {
            style: negative_conditional::enforced_style(cop_config)?,
        }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let (offenses, errors) = check(file.source, &file.parse.node(), self.style);
        for begin in errors {
            file.cop_error(negative_conditional::begin_type_error(
                COP_NAME,
                file.source,
                begin,
            ));
        }
        offenses
    }
}

/// Runs the cop over one parsed file: the offenses, and the start of each
/// `unless` node whose `on_if` raised upstream.
pub fn check(
    source: &crate::source::SourceFile,
    root: &ruby_prism::Node<'_>,
    style: Style,
) -> (Vec<Offense>, Vec<usize>) {
    let mut v = Checker {
        source,
        style,
        offenses: vec![],
        errors: vec![],
    };
    v.visit(root);
    (v.offenses, v.errors)
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    style: Style,
    offenses: Vec<Offense>,
    errors: Vec<usize>,
}

impl Checker<'_> {
    /// `on_if` for an `unless` node.
    fn check(&mut self, node: &UnlessNode<'_>) {
        if self.style.correct_style(node.end_keyword_loc().is_none()) {
            return;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        match negative_conditional::check_negative_conditional(
            node.predicate(),
            node.else_clause().is_some(),
        ) {
            Negation::None => {}
            Negation::Error => self.errors.push(begin),
            Negation::Single(call) => {
                let keyword = node.unless_keyword_loc();
                let edits = negative_conditional::correct_negative_condition(
                    self.source,
                    (keyword.start() as usize, keyword.end() as usize),
                    "if",
                    &call,
                );
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: negative_conditional::message("if", "unless"),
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

impl<'pr> Visit<'pr> for Checker<'_> {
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
    use crate::source::SourceFile;

    fn run(src: &str, style: Style) -> (Vec<(String, String)>, Vec<usize>) {
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let (mut offenses, errors) = check(&file, &result.node(), style);
        offenses.sort_by_key(|o| o.begin);
        let found = offenses
            .into_iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                for e in o.edits.iter().rev() {
                    out.splice(e.begin..e.end, e.replacement.iter().copied());
                }
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect();
        (found, errors)
    }

    #[test]
    fn both() {
        let s = Style::Both;
        assert_eq!(
            run("x unless !a", s).0,
            vec![("x unless !a".into(), "x if a".into())]
        );
        assert_eq!(
            run("unless not(a) then b end", s).0,
            vec![("unless not(a) then b end".into(), "if a then b end".into())]
        );
        assert_eq!(run("x unless (a; !b)", s).0[0].1, "x if (a; b)");
        assert_eq!(run("x unless ((!c))", s).0[0].1, "x if ((c))");
        assert_eq!(run("x unless not()", s).0[0].1, "x if ()");
        assert_eq!(run("x unless !a&.!", s).0[0].1, "x if a&.!");
        assert!(run("x unless !!a", s).0.is_empty());
        assert!(run("x unless a&.!", s).0.is_empty());
        assert!(run("x unless a.!(&b)", s).0.is_empty());
        assert!(run("x unless ()", s).0.is_empty());
        assert!(run("unless !a\nelse\nend", s).0.is_empty());
        assert!(run("x if !a", s).0.is_empty());
        assert!(run("case 1\nin x unless !y\nend", s).0.is_empty());
        assert_eq!(run("case 1\nin x unless !(z unless !y)\nend", s).0.len(), 1);
    }

    #[test]
    fn styles() {
        assert!(run("x unless !a", Style::Prefix).0.is_empty());
        assert_eq!(run("unless !a\nend", Style::Prefix).0.len(), 1);
        assert!(run("unless !a\nend", Style::Postfix).0.is_empty());
        assert_eq!(run("x unless !a", Style::Postfix).0.len(), 1);
    }

    #[test]
    fn nil_begin_type() {
        assert_eq!(run("x\nx unless (())", Style::Both), (vec![], vec![2]));
        assert_eq!(run("x unless (a; ())", Style::Both).1, vec![0]);
        assert!(run("x unless (())", Style::Prefix).1.is_empty());
        assert_eq!(run("unless (())\nelse\nend", Style::Both).1, vec![0]);
    }
}
