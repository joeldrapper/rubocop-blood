//! `Layout/FirstHashElementLineBreak`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_children_line_break(node,
//! node.children, ignore_last:)` from the `FirstElementLineBreak` mixin
//! ([`super::mixins::first_element_line_break`]) on every `hash` node that
//! has a `loc.begin` (a braced literal), with `ignore_last:` set by
//! `AllowMultilineFinalElement`.
//!
//! Parser's braced `hash` nodes are Prism's `HashNode`s; their children
//! (`pair`, `kwsplat` and the anonymous `forwarded_kwrestarg` of `{ ** }`)
//! are the `HashNode`'s elements (`AssocNode`s and `AssocSplatNode`s), with
//! the same ranges. A bare keyword-argument hash (`foo(a: 1, b: 2)`) has no
//! `loc.begin` and is skipped upstream (`Layout/FirstMethodArgumentLineBreak`
//! handles it); Prism builds it as a `KeywordHashNode`, which this cop never
//! visits. Hash patterns (`in {a: 1}`) are `hash_pattern`s, not `hash`es.

use super::mixins::first_element_line_break::{FirstElementLineBreak, spans};
use super::nodes::Kind;
use crate::offense::Offense;
use ruby_prism::HashNode;

pub const COP_NAME: &str = "Layout/FirstHashElementLineBreak";

const MSG: &str = "Add a line break before the first element of a multi-line hash.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FirstHashElementLineBreak),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (5), 5 repos (105; 77 with AllowMultilineFinalElement true), edge cases (braceless kwargs, double splats incl. anonymous **, heredocs, comments, nested hashes, hash patterns, CRLF, BOM, multibyte, tabs)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FirstHashElementLineBreak;

struct Settings {
    /// `ignore_last_element?`: `!!cop_config['AllowMultilineFinalElement']`.
    ignore_last: bool,
}

impl super::NativeCop for FirstHashElementLineBreak {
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
            mixin: FirstElementLineBreak::new(COP_NAME, MSG, file.source),
            ignore_last: self.ignore_last,
        };
        for (_, node) in file.nodes().of(Kind::HashNode) {
            v.visit_hash_node(&node.as_hash_node().unwrap());
        }
        v.mixin.into_offenses()
    }
}

struct Checker<'a> {
    mixin: FirstElementLineBreak<'a>,
    ignore_last: bool,
}

impl<'pr> Checker<'_> {
    /// `on_hash`: only braced hashes (`return unless node.loc.begin`), which
    /// in Prism are exactly the `HashNode`s; `start` is the hash itself.
    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        let elements = node.elements();
        let children = spans(elements.iter().collect::<Vec<_>>().iter());
        self.mixin.check_children_line_break(
            node.location().start() as usize,
            &children,
            self.ignore_last,
        );
    }
}
