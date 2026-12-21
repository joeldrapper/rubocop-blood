//! `Layout/MultilineArrayLineBreaks`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_line_breaks` from the
//! `MultilineElementLineBreaks` mixin ([`super::mixins::multiline_element_line_breaks`])
//! on every `array` node's children, with `ignore_last:` set by
//! `AllowMultilineFinalElement`.
//!
//! Parser's `array` nodes are Prism's `ArrayNode`s (literals, `%w`/`%i`
//! lists, and the bracketless arrays of `a = 1, 2`, `a, b = 1, 2`,
//! `x.y = 1, 2` and `a = *b`), plus the exception list of a `rescue A, B`
//! clause, which Parser builds as `(resbody (array A B) ...)` and Prism
//! keeps as `RescueNode#exceptions`.

use super::mixins::multiline_element_line_breaks::ElementLineBreaks;
use super::nodes::Kind;
use crate::offense::Offense;
use ruby_prism::{ArrayNode, Node, RescueNode};

pub const COP_NAME: &str = "Layout/MultilineArrayLineBreaks";

const MSG: &str = "Each item in a multi-line array must start on a separate line.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineArrayLineBreaks),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (5), 5 repos with AllowMultilineFinalElement false/true (1036/1018), edge cases (rescue lists, heredocs, %w/%i, bracketless arrays, CRLF, BOM, multibyte, directives)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineArrayLineBreaks;

struct Settings {
    /// `ignore_last_element?`: `!!cop_config['AllowMultilineFinalElement']`.
    ignore_last: bool,
}

impl super::NativeCop for MultilineArrayLineBreaks {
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
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::ArrayNode, Kind::RescueNode]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_array_node() {
                v.visit_array_node(&n);
            } else if let Some(n) = node.as_rescue_node() {
                v.visit_rescue_node(&n);
            }
        }
        v.mixin.into_offenses()
    }
}

struct Checker<'a> {
    mixin: ElementLineBreaks<'a>,
    ignore_last: bool,
}

impl<'pr> Checker<'_> {
    /// `on_array`.
    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        let children: Vec<Node<'pr>> = node.elements().iter().collect();
        self.mixin.check_line_breaks(&children, self.ignore_last);
    }

    /// `on_array` for the `array` of a `resbody`'s exception list.
    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        let children: Vec<Node<'pr>> = node.exceptions().iter().collect();
        self.mixin.check_line_breaks(&children, self.ignore_last);
    }
}
