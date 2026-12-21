//! `Layout/MultilineHashKeyLineBreaks`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_line_breaks` from the
//! `MultilineElementLineBreaks` mixin ([`super::mixins::multiline_element_line_breaks`])
//! on the children of every `hash` node that has a `loc.begin` (a braced
//! literal), with `ignore_last:` set by `AllowMultilineFinalElement`.
//!
//! Parser's braced `hash` nodes are Prism's `HashNode`s; their children
//! (`pair`, `kwsplat` and the anonymous `forwarded_kwrestarg` of `{ ** }`)
//! are the `HashNode`'s elements (`AssocNode`s and `AssocSplatNode`s), with
//! the same ranges. A bare keyword-argument hash (`foo(a: 1, b: 2)`) has no
//! `loc.begin` and is skipped upstream; Prism builds it as a
//! `KeywordHashNode`, which this cop never visits.

use super::mixins::multiline_element_line_breaks::ElementLineBreaks;
use super::nodes::Kind;
use crate::offense::Offense;
use ruby_prism::{HashNode, Node};

pub const COP_NAME: &str = "Layout/MultilineHashKeyLineBreaks";

const MSG: &str = "Each key in a multi-line hash must start on a separate line.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineHashKeyLineBreaks),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (6), 5 repos (143) and AllowMultilineFinalElement true, edge cases (bare kwargs, double-splats incl. anonymous **, heredocs, nested hashes, CRLF, BOM, multibyte, tabs, directives)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineHashKeyLineBreaks;

struct Settings {
    /// `ignore_last_element?`: `!!cop_config['AllowMultilineFinalElement']`.
    ignore_last: bool,
}

impl super::NativeCop for MultilineHashKeyLineBreaks {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Settings {
            ignore_last: cop_config
                .get("AllowMultilineFinalElement")
                .is_some_and(|v| v.truthy()),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            mixin: ElementLineBreaks::new(COP_NAME, MSG, file.source),
            ignore_last: self.ignore_last,
        };
        for (_, node) in file.nodes().of(Kind::HashNode) {
            v.visit_hash_node(&node.as_hash_node().unwrap());
        }
        v.mixin.into_offenses()
    }
}

struct Checker<'a> {
    mixin: ElementLineBreaks<'a>,
    ignore_last: bool,
}

impl<'pr> Checker<'_> {
    /// `on_hash`: only braced hashes (`starts_with_curly_brace?` /
    /// `node.loc.begin`), which in Prism are exactly the `HashNode`s.
    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        let children: Vec<Node<'pr>> = node.elements().iter().collect();
        self.mixin.check_line_breaks(&children, self.ignore_last);
    }
}
