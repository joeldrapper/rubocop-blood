//! `Layout/MultilineMethodParameterLineBreaks`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_line_breaks` from the
//! `MultilineElementLineBreaks` mixin ([`super::mixins::multiline_element_line_breaks`])
//! on the `args` children of every `def`/`defs` node that has any, with
//! `ignore_last:` set by `AllowMultilineFinalElement`.
//!
//! Parser's `def`/`defs` are both Prism's `DefNode` (with or without a
//! receiver). Parser's `args` lists every parameter in source order; Prism's
//! `ParametersNode` splits them into `requireds`, `optionals`, `rest`,
//! `posts`, `keywords`, `keyword_rest` (which also holds `...` and `**nil`)
//! and `block`, so they are gathered and put back in source order. Each
//! Prism parameter node has the range of its Parser counterpart (`arg`,
//! `optarg`, `restarg`, `kwarg`, `kwoptarg`, `kwrestarg`, `kwnilarg`,
//! `forward_arg`, `blockarg`, `mlhs`).

use super::mixins::multiline_element_line_breaks::ElementLineBreaks;
use super::nodes::Kind;
use crate::offense::Offense;
use ruby_prism::Node;

pub const COP_NAME: &str = "Layout/MultilineMethodParameterLineBreaks";

const MSG: &str = "Each parameter in a multi-line method definition must start on a separate line.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineMethodParameterLineBreaks),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (14), 5 repos with AllowMultilineFinalElement false/true (64/59), edge cases (def/defs, `...`, `**nil`, mlhs, anonymous params, endless def, heredocs, CRLF, BOM, tabs, multibyte, directives)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineMethodParameterLineBreaks;

struct Settings {
    /// `ignore_last_element?`: `!!cop_config['AllowMultilineFinalElement']`.
    ignore_last: bool,
}

impl super::NativeCop for MultilineMethodParameterLineBreaks {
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
        for (_, node) in nodes.of(Kind::DefNode) {
            v.check(&node.as_def_node().unwrap());
        }
        v.mixin.into_offenses()
    }
}

struct Checker<'a> {
    mixin: ElementLineBreaks<'a>,
    ignore_last: bool,
}

impl Checker<'_> {
    /// `on_def` / `on_defs`.
    fn check<'pr>(&mut self, node: &ruby_prism::DefNode<'pr>) {
        // `return if node.arguments.empty?`: the mixin returns early on an
        // empty list too.
        if let Some(params) = node.parameters() {
            let mut children: Vec<Node<'pr>> = Vec::new();
            children.extend(params.requireds().iter());
            children.extend(params.optionals().iter());
            children.extend(params.rest());
            children.extend(params.posts().iter());
            children.extend(params.keywords().iter());
            children.extend(params.keyword_rest());
            children.extend(params.block());
            // `node.arguments`: Parser's `args` children, in source order.
            children.sort_by_key(|c| c.location().start());
            self.mixin.check_line_breaks(&children, self.ignore_last);
        }
    }
}
