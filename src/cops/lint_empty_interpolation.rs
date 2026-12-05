//! `Lint/EmptyInterpolation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3, `Interpolation` mixin) visits every `begin`
//! child of a `dstr`/`xstr`/`dsym`/`regexp` and flags it, removing its
//! range, when its children are all `nil` or `(str "")`, unless the nearest
//! `array` ancestor is a percent literal. Parser-vs-Prism mapping:
//!
//! * The interpolation `begin` = Prism's EmbeddedStatementsNode (always a
//!   part of an Interpolated{String,XString,Symbol,RegularExpression,
//!   MatchLastLine}Node); its children = the statements (none for `#{}`,
//!   `#{ }`, `#{;}` or a comment only).
//! * `nil` = NilNode. `(str "")` = an empty StringNode opened by `'` or
//!   `"`: Parser lexes those as one `tSTRING` token. Empty `%()`/`%q()`/
//!   `%Q()` literals and empty heredocs have no content token, so Parser
//!   builds an empty `(dstr)` for them, which is kept. `__FILE__` is a
//!   non-empty `str` upstream (SourceFileNode here), kept either way.
//! * Under `parser_prism` (Ruby >= 3.3 by default), Prism's Parser
//!   translator builds an empty `(dstr)` instead of `(str "")` for an
//!   empty string whose source holds a newline (`"\<newline>"`, only line
//!   continuations), so that one is kept there; `parser_whitequark` gives
//!   `(str "")` and flags it.
//! * `array` ancestors = ArrayNode (including implicit `a = 1, 2` and
//!   `a = *b`) and the exception list of a `rescue` clause (Parser's
//!   `resbody` wraps it in an `array`); percent = opening starts with `%`.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ArrayNode, EmbeddedStatementsNode, Node, RescueNode, Visit};

pub const COP_NAME: &str = "Lint/EmptyInterpolation";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyInterpolation),
    notes: "0 diffs: spec corpus (9), 10 real-repo runs (src+default), autocorrect a/A on rails/mastodon/discourse and A on rubocop specs (28), adversarial edges (nil/''/\"\" mixes, comments, %()/%q(), heredocs, %W/%I and implicit/rescue arrays, &., _1/it, regexp/xstr/dsym, CRLF, multibyte) under parser_whitequark (2.7, 3.3) and parser_prism (3.3, 3.4), incl. `\"\\<newline>\"` kept under Prism's translator",
};

const MSG: &str = "Empty interpolation detected.";

pub struct EmptyInterpolation;

pub struct Cfg {
    /// `ParserEngine` resolves to `parser_prism`.
    prism: bool,
}

impl super::NativeCop for EmptyInterpolation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            prism: config.parser_engine() == "parser_prism",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            prism: self.prism,
            arrays: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    prism: bool,
    /// Whether each enclosing Parser `array` is a percent literal.
    arrays: Vec<bool>,
    offenses: Vec<Offense>,
}

/// Parser's `nil_type? || (basic_literal? && str_content&.empty?)`.
fn ignorable(node: &Node<'_>, prism: bool) -> bool {
    if node.as_nil_node().is_some() {
        return true;
    }
    node.as_string_node().is_some_and(|s| {
        s.unescaped().is_empty()
            && s.opening_loc()
                .is_some_and(|o| matches!(o.as_slice(), b"'" | b"\""))
            && !(prism && s.content_loc().as_slice().contains(&b'\n'))
    })
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        let percent = node
            .opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"%"));
        self.arrays.push(percent);
        ruby_prism::visit_array_node(self, node);
        self.arrays.pop();
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        self.arrays.push(false);
        for e in &node.exceptions() {
            self.visit(&e);
        }
        self.arrays.pop();
        if let Some(r) = node.reference() {
            self.visit(&r);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit_rescue_node(&s);
        }
    }

    fn visit_embedded_statements_node(&mut self, node: &EmbeddedStatementsNode<'pr>) {
        let in_percent = self.arrays.last().copied().unwrap_or(false);
        let empty = node
            .statements()
            .is_none_or(|s| s.body().iter().all(|n| ignorable(&n, self.prism)));
        if !in_percent && empty {
            let loc = node.location();
            let (begin, end) = (loc.start() as usize, loc.end() as usize);
            let edit = Edit {
                begin,
                end,
                replacement: vec![],
                replacement_json: None,
            };
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                Some(vec![edit]),
            ));
        }
        ruby_prism::visit_embedded_statements_node(self, node);
    }
}
