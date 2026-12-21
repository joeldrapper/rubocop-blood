//! `Lint/DuplicateMatchPattern`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), for every `case_match` (`case ... in`), walks
//! the `in_pattern` branches in order and reports the pattern of each branch
//! whose identity it has already seen in that `case`. The identity is a
//! string built from sources, not a node comparison:
//!
//! * for a `hash_pattern` or `match_alt`, the sources of its children,
//!   sorted (bytewise), as `Array#to_s` prints them (`["a: 1", "b: 2"]`);
//! * for any other pattern, its source;
//! * followed directly (no separator) by the guard's source (`if foo`,
//!   `unless foo`) when the branch has one.
//!
//! Quirks that follow and are reproduced: `match_alt` is binary and
//! left-associative, so `in 0 | 1 | 2` and `in 2 | 1 | 0` differ
//! (`["0 | 1", "2"]` against `["1", "2 | 1"]`) while `in 0 | 1` and
//! `in 1 | 0` match; a hash pattern's identity can equal an array pattern's
//! source (`in {}` and `in []` are both `[]`; `in a: 1` and `in ["a: 1"]`
//! are both `["a: 1"]`).
//!
//! Parser-vs-Prism mapping:
//!
//! * `in_pattern` = InNode. A guard is Prism's modifier IfNode/UnlessNode as
//!   the InNode's pattern: the real pattern is its only statement, and
//!   Parser's `if_guard`/`unless_guard` source runs from the keyword to the
//!   end of the predicate.
//! * `hash_pattern` = HashPatternNode without a constant (with one it is
//!   Parser's `const_pattern`, compared by source); its children are the
//!   elements (`pair`, `match_var` for `a:`) and the rest (`match_rest`
//!   `**r`/`**`, `match_nil_pattern` `**nil`), whose Prism locations cover
//!   the same text.
//! * `match_alt` = AlternationPatternNode (left, right).
//! * Parentheses in a pattern are Parser's `begin` = Prism's
//!   ParenthesesNode, compared by source with the parentheses.
//! * `array_pattern_with_tail` (`in a,`) = ArrayPatternNode, whose location
//!   includes the trailing comma as Parser's does.
//! * Sources are `Range#source` (CRLF read as LF, re-encoded to UTF-8).
//!
//! The offense covers the pattern (without the guard). No configuration, no
//! autocorrection; `minimum_target_ruby_version 2.7` is applied by the
//! runner.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CaseMatchNode, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/DuplicateMatchPattern";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicateMatchPattern),
    notes: "zero diffs: spec corpus, 5 repos src/default, rubocop spec suite; no options, \
            no autocorrect upstream; adversarial inputs at TargetRubyVersion 2.7 and 3.4 \
            (hash/alt order and braces, 3-way alternation, {} vs [] and A | B vs [\"A\", \"B\"] \
            identity collisions, guards incl. multi-line, pins ^x/^(e)/^@iv, find/array/const \
            patterns, ranges, lambdas, `in`/`=>` one-liners, nested case, numblock/itblock, \
            &., heredocs, CRLF, Latin-1, Shift_JIS, C and UTF-8 locales)",
};

const MSG: &str = "Duplicate `in` pattern detected.";

pub struct DuplicateMatchPattern;

struct Cfg;

impl super::NativeCop for DuplicateMatchPattern {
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
        let mut w = Walker {
            file,
            offenses: vec![],
        };
        for (_, node) in file.nodes().of(Kind::CaseMatchNode) {
            w.on_case_match(&node.as_case_match_node().unwrap());
        }
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    fn src(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        self.file
            .source
            .text(loc.start() as usize, loc.end() as usize)
            .into_owned()
    }

    /// Upstream's `pattern_identity`, with the pattern node to report.
    fn identity<'pr>(&self, pattern: Node<'pr>) -> (Node<'pr>, String) {
        let (pattern, guard) = match &pattern {
            Node::IfNode { .. } | Node::UnlessNode { .. } => {
                let (keyword, predicate, statements) = match &pattern {
                    Node::IfNode { .. } => {
                        let n = pattern.as_if_node().unwrap();
                        (n.if_keyword_loc(), n.predicate(), n.statements())
                    }
                    _ => {
                        let n = pattern.as_unless_node().unwrap();
                        (Some(n.unless_keyword_loc()), n.predicate(), n.statements())
                    }
                };
                let inner = statements.and_then(|s| s.body().iter().next());
                match (keyword, inner) {
                    (Some(k), Some(inner)) => {
                        let guard = self
                            .file
                            .source
                            .text(k.start() as usize, predicate.location().end() as usize)
                            .into_owned();
                        (inner, Some(guard))
                    }
                    _ => (pattern, None),
                }
            }
            _ => (pattern, None),
        };
        let children: Option<Vec<Node<'pr>>> = match &pattern {
            Node::HashPatternNode { .. } => {
                let h = pattern.as_hash_pattern_node().unwrap();
                if h.constant().is_some() {
                    None
                } else {
                    let mut v: Vec<Node<'pr>> = h.elements().iter().collect();
                    v.extend(h.rest());
                    Some(v)
                }
            }
            Node::AlternationPatternNode { .. } => {
                let a = pattern.as_alternation_pattern_node().unwrap();
                Some(vec![a.left(), a.right()])
            }
            _ => None,
        };
        let mut id = match children {
            Some(children) => {
                let mut sources: Vec<String> = children.iter().map(|c| self.src(c)).collect();
                sources.sort();
                array_to_s(&sources)
            }
            None => self.src(&pattern),
        };
        if let Some(guard) = guard {
            id.push_str(&guard);
        }
        (pattern, id)
    }
}

impl Walker<'_, '_> {
    fn on_case_match(&mut self, node: &CaseMatchNode<'_>) {
        let mut previous: HashSet<String> = HashSet::new();
        for branch in node.conditions().iter() {
            let Some(in_node) = branch.as_in_node() else {
                continue;
            };
            let (pattern, id) = self.identity(in_node.pattern());
            if previous.insert(id) {
                continue;
            }
            let loc = pattern.location();
            let (begin, end) = (loc.start() as usize, loc.end() as usize);
            if !self
                .offenses
                .iter()
                .any(|o| o.begin == begin && o.end == end)
            {
                self.offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.to_string(),
                    begin,
                    end,
                    None,
                ));
            }
        }
    }
}

/// `Array#to_s` of strings: `["a", "b"]`.
fn array_to_s(items: &[String]) -> String {
    let utf8 = utf8_external();
    let mut out = String::from("[");
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        inspect_into(&mut out, s, utf8);
    }
    out.push(']');
    out
}

/// Whether Ruby's `Encoding.default_external` is UTF-8 (otherwise
/// US-ASCII), which decides whether `String#inspect` escapes non-ASCII.
fn utf8_external() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("external"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

/// Ruby's `String#inspect` of a UTF-8 string, appended to `out`.
fn inspect_into(out: &mut String, s: &str, utf8_external: bool) {
    out.push('"');
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0c' => out.push_str("\\f"),
            '\x0b' => out.push_str("\\v"),
            '\x08' => out.push_str("\\b"),
            '\x07' => out.push_str("\\a"),
            '\x1b' => out.push_str("\\e"),
            c if (utf8_external || c.is_ascii()) && crate::unicode::is_print(c) => out.push(c),
            c if (c as u32) > 0xffff => out.push_str(&format!("\\u{{{:X}}}", c as u32)),
            c => out.push_str(&format!("\\u{:04X}", c as u32)),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn array_to_s_like_ruby() {
        let v = vec!["a: 1".to_string(), "\"b\": #{x}".to_string()];
        assert_eq!(array_to_s(&v), r#"["a: 1", "\"b\": \#{x}"]"#);
        assert_eq!(array_to_s(&[]), "[]");
    }
}
