//! `Style/MultilineWhenThen`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_when`: a `when` branch
//! whose `loc.begin` is the `then` keyword (`WhenNode#then?`; a `;` or line
//! break there is not) is an offense unless `require_then?` holds:
//!
//! * the conditions span lines (`conditions.first.first_line !=
//!   conditions.last.last_line`);
//! * the last condition ends with an endless range: any `irange`/`erange`
//!   among it and its descendants (`each_node(:range)`) with no end, whose
//!   source ends where the condition ends (`when 500.. then`, `when a = 1..`;
//!   not `when (1..)`);
//! * the branch has a body that starts on the `when` keyword's line
//!   (`same_line?(when_node, body)`).
//!
//! In Prism: a `WhenNode` of a `CaseNode` (`case ... in` has `InNode`s),
//! its `then_keyword_loc` when it reads `then`, its `conditions`, and its
//! `statements` (the first statement's start is Parser's body start, a
//! `begin` for several). A heredoc condition's location is its opening, as
//! Parser's expression is. The offense is the `then`; the correction removes
//! it with the spaces and tabs before it
//! (`range_with_surrounding_space(side: :left, newlines: false)`).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, Visit};

pub const COP_NAME: &str = "Style/MultilineWhenThen";
pub const COP: super::Cop = super::Cop {
    native: Some(&MultilineWhenThen),
    status: super::Status::Verified,
    notes: "Verified 0 diffs: spec corpus, 5 default repos, Enabled+AutoCorrect variant, -a/-A (specs, rails, mastodon, sinatra, variant), edge files (CRLF, BOM, multibyte, tabs, heredocs, comments, &., numbered/it blocks, endless ranges) at TargetRubyVersion 2.7 and 3.4",
};

const MSG: &str = "Do not use `then` for multiline `when` statement.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineWhenThen;

impl super::NativeCop for MultilineWhenThen {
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

    fn check(&mut self, node: &ruby_prism::WhenNode<'_>) {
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
    fn require_then(&self, node: &ruby_prism::WhenNode<'_>) -> bool {
        let conditions: Vec<Node<'_>> = node.conditions().iter().collect();
        let (Some(first), Some(last)) = (conditions.first(), conditions.last()) else {
            return false;
        };
        if self.line(first.location().start() as usize) != self.line(last.location().end() as usize)
        {
            return true;
        }
        if ends_with_endless_range(last) {
            return true;
        }
        let Some(body) = node.statements().and_then(|s| s.body().iter().next()) else {
            return false;
        };
        self.line(node.when_keyword_loc().start() as usize)
            == self.line(body.location().start() as usize)
    }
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
    fn visit_when_node(&mut self, node: &ruby_prism::WhenNode<'pr>) {
        self.check(node);
        ruby_prism::visit_when_node(self, node);
    }
}
