//! `Style/MultilineInPatternThen`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_in_pattern`: an `in`
//! branch of `case ... in` whose `loc.begin` is the `then` keyword
//! (`InPatternNode#then?`) is an offense unless `require_then?` holds:
//!
//! * the pattern spans lines (`!pattern.single_line?`);
//! * the pattern ends with an endless range: any `irange`/`erange` among it
//!   and its descendants (`each_node(:range)`) with no end, whose source
//!   ends where the pattern ends (`in 1.. then`, `in a, 1.. then`; not
//!   `in (1..)` or `in [1..]`);
//! * the branch has a body that starts on the `in` keyword's line
//!   (`same_line?(in_pattern_node, body)`).
//!
//! In Prism: an `InNode` of a `CaseMatchNode`, its `then_keyword_loc` when
//! it reads `then`, its `pattern`, and its `statements` (the first
//! statement's start is Parser's body start, a `begin` for several).
//! Parser's `(in_pattern pattern guard body)` keeps the guard apart from the
//! pattern, while Prism wraps a guarded pattern (`in a if b`) in an
//! `IfNode`/`UnlessNode` whose single statement is the pattern; that wrapper
//! is unwrapped, so the guard counts neither for the line span nor for the
//! endless-range test (`in a if 1.. then` is still an offense, as upstream).
//! The offense is the `then`; the correction removes it with the spaces and
//! tabs before it (`range_with_surrounding_space(side: :left, newlines:
//! false)`). `minimum_target_ruby_version 2.7` is applied by the runner.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, Visit};

pub const COP_NAME: &str = "Style/MultilineInPatternThen";
pub const COP: super::Cop = super::Cop {
    native: Some(&MultilineInPatternThen),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, corpus src+default (cop forced on, Enabled: true, TargetRubyVersion 3.4; no real-corpus offenses), edge fixtures (guards, endless ranges in array/hash/paren/pin/alternation patterns, heredoc bodies, ISO-8859-1/Shift_JIS LF+CRLF); autocorrect -a/-A and spec -A",
};

const MSG: &str = "Do not use `then` for multiline `in` statement.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineInPatternThen;

impl super::NativeCop for MultilineInPatternThen {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are the runner's.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            source: file.source,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'s> {
    source: &'s crate::source::SourceFile,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        super::util::line0(self.source, byte)
    }

    fn check(&mut self, node: &ruby_prism::InNode<'_>) {
        let Some(then) = node.then_keyword_loc() else {
            return;
        };
        if then.as_slice() != b"then" || self.require_then(node) {
            return;
        }
        let (begin, end) = (then.start() as usize, then.end() as usize);
        let src = &self.source.raw;
        let mut left = begin;
        while left > 0 && matches!(src[left - 1], b' ' | b'\t') {
            left -= 1;
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin: left,
                end,
                replacement: vec![],
                replacement_json: None,
            }]),
        ));
    }

    /// `require_then?`.
    fn require_then(&self, node: &ruby_prism::InNode<'_>) -> bool {
        let pattern = parser_pattern(node.pattern());
        let loc = pattern.location();
        if self.line(loc.start() as usize) != self.line(loc.end() as usize) {
            return true;
        }
        if ends_with_endless_range(&pattern) {
            return true;
        }
        let Some(body) = node.statements().and_then(|s| s.body().iter().next()) else {
            return false;
        };
        self.line(node.in_keyword_loc().start() as usize)
            == self.line(body.location().start() as usize)
    }
}

/// Parser's `pattern` child: Prism's pattern without a guard's `IfNode` /
/// `UnlessNode` wrapper.
fn parser_pattern(pattern: Node<'_>) -> Node<'_> {
    let statements = if let Some(n) = pattern.as_if_node() {
        n.statements()
    } else if let Some(n) = pattern.as_unless_node() {
        n.statements()
    } else {
        return pattern;
    };
    statements
        .and_then(|s| s.body().iter().next())
        .unwrap_or(pattern)
}

/// `ends_with_endless_range?`: `node` or a descendant is a range without an
/// end whose source ends where `node`'s does.
fn ends_with_endless_range(node: &Node<'_>) -> bool {
    struct Finder {
        end: usize,
        found: bool,
    }
    impl<'pr> Visit<'pr> for Finder {
        fn visit_range_node(&mut self, node: &ruby_prism::RangeNode<'pr>) {
            if node.right().is_none() && node.location().end() as usize == self.end {
                self.found = true;
            }
            ruby_prism::visit_range_node(self, node);
        }
    }
    let mut f = Finder {
        end: node.location().end() as usize,
        found: false,
    };
    f.visit(node);
    f.found
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        self.check(node);
        ruby_prism::visit_in_node(self, node);
    }
}
