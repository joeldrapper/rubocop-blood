//! `Style/InPatternThen`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `in_pattern` node
//! (`on_in_pattern`): one that is single-line, has a body and whose
//! `loc.begin` is not `then` (so it is the `;` term) gets an offense at that
//! `;`, corrected by `corrector.replace(node.loc.begin, ' then')`. The cop
//! has no options; `minimum_target_ruby_version 2.7` is applied by the
//! runner (and `case ... in` does not parse below 2.7 anyway).
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `in_pattern` is Prism's `InNode` (a `CaseMatchNode`
//!   condition). One-line `expr in pat` / `expr => pat` are Parser's
//!   `match_pattern(_p)` and Prism's `MatchPredicateNode`/
//!   `MatchRequiredNode`, which the cop never sees.
//! * `node.body` is Prism's `statements`; `nil` when there are none.
//! * `node.multiline?`: the Parser expression runs from `in` to the end of
//!   the body (`keyword_map` with the body as last child), so the node is
//!   single-line when no newline lies between `in_keyword_loc` and the end of
//!   `statements` (a heredoc body counts only its opening, in both ASTs).
//! * `node.then?` is Prism's `then_keyword_loc` being present (also for
//!   `in a; then b`, where Parser's `then` rule keeps the `then` token).
//! * `node.loc.begin` for `;`: Prism keeps no location for the `;` term, so
//!   it is found as the first non-blank byte after the pattern (after the
//!   guard, when there is one). On a single-line node only blanks can sit
//!   there; `in a;; b` reports the first `;`, as upstream does.
//! * The pattern: Prism wraps a guarded pattern (`in a if b`) in an
//!   `IfNode`/`UnlessNode` whose `statements` hold the pattern; Parser keeps
//!   the pattern and an `if_guard` side by side. The message uses the bare
//!   pattern's source.
//! * `match_alt` is Prism's `AlternationPatternNode`, left-nested in both
//!   ASTs. Upstream rebuilds its source by walking left children and joining
//!   the pieces with `' | '` (so `0|1` reads `0 | 1` in the message); a
//!   parenthesized side is Parser's `begin` and Prism's `ParenthesesNode`,
//!   kept as its own source. Any other pattern (array/hash/find patterns
//!   without brackets, trailing commas, `=>` captures, pins) uses its source,
//!   whose range matches Parser's (Prism's `ImplicitRestNode` covers the
//!   trailing comma as Parser's `match_with_trailing_comma` does).
//!
//! Message text copied from the source goes through
//! `SourceFile::buffer_bytes`, so non-UTF-8 files read as Parser's
//! (UTF-8) range sources do.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{InNode, Node, Visit};

pub const COP_NAME: &str = "Style/InPatternThen";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&InPatternThen),
    notes: "zero diffs (offenses + corrections): spec corpus, 5 repos default/src, \
            TargetRubyVersion 3.4 and Enabled: true variants, autocorrect -a/-A on \
            rails/mastodon/discourse and -A on rubocop specs, ISO-8859-1/Shift_JIS \
            fixtures (LF/CRLF, -A byte-identical), adversarial patterns (guards, `|` \
            chains, parens, trailing commas, `;;`, heredoc bodies)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct InPatternThen;

struct Config;

impl super::NativeCop for InPatternThen {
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
    /// `on_in_pattern`.
    fn check(&mut self, node: &InNode<'_>) {
        let Some(body) = node.statements() else {
            return;
        };
        if node.then_keyword_loc().is_some() {
            return;
        }
        let raw = &self.file.source.raw;
        let start = node.in_keyword_loc().start() as usize;
        let body_end = body.location().end() as usize;
        if raw[start..body_end].contains(&b'\n') {
            return;
        }
        let pattern = node.pattern();
        // The `;`: the first non-blank byte after the pattern (and guard).
        let mut semi = pattern.location().end() as usize;
        while semi < body_end && matches!(raw[semi], b' ' | b'\t' | b'\x0c' | b'\x0b' | b'\r') {
            semi += 1;
        }
        if raw.get(semi) != Some(&b';') {
            return;
        }
        let pattern = unguarded(pattern);
        let pattern_source = match pattern.as_alternation_pattern_node() {
            Some(alt) => {
                let mut pieces = Vec::new();
                collect_alternative_patterns(self, &alt, &mut pieces);
                pieces.join(" | ")
            }
            None => self.source(&pattern),
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Do not use `in {pattern_source};`. Use `in {pattern_source} then` instead."
            ),
            begin: semi,
            end: semi + 1,
            correctable: true,
            edits: vec![Edit {
                begin: semi,
                end: semi + 1,
                replacement: b" then".to_vec(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    /// `node.source`, as Parser's (UTF-8, CRLF-normalised) buffer gives it.
    fn source(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        let mut out = Vec::new();
        self.file
            .source
            .buffer_bytes(loc.start() as usize, loc.end() as usize, &mut out);
        String::from_utf8_lossy(&out).into_owned()
    }
}

/// The pattern without Prism's guard wrapper (`in a if b` is an `IfNode`
/// whose statements hold `a`).
fn unguarded<'pr>(pattern: Node<'pr>) -> Node<'pr> {
    let statements = if let Some(guard) = pattern.as_if_node() {
        guard.statements()
    } else if let Some(guard) = pattern.as_unless_node() {
        guard.statements()
    } else {
        return pattern;
    };
    statements
        .and_then(|s| s.body().iter().next())
        .unwrap_or(pattern)
}

/// `collect_alternative_patterns`: the sources of a left-nested `|` chain.
fn collect_alternative_patterns(
    checker: &Checker<'_, '_>,
    alt: &ruby_prism::AlternationPatternNode<'_>,
    out: &mut Vec<String>,
) {
    match alt.left().as_alternation_pattern_node() {
        Some(left) => collect_alternative_patterns(checker, &left, out),
        None => out.push(checker.source(&alt.left())),
    }
    out.push(checker.source(&alt.right()));
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        self.check(node);
        ruby_prism::visit_in_node(self, node);
    }
}
