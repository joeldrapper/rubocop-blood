//! `Layout/FirstMethodParameterLineBreak`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_method_line_break` from the
//! `FirstElementLineBreak` mixin ([`super::mixins::first_element_line_break`])
//! on the `args` children of every `def`/`defs` node, with `ignore_last:`
//! set by `AllowMultilineFinalElement`.
//!
//! Parser's `def`/`defs` are both Prism's `DefNode` (with or without a
//! receiver), which starts at the `def` keyword as Parser's does. Parser's
//! `args` lists every parameter in source order; Prism's `ParametersNode`
//! splits them into `requireds`, `optionals`, `rest`, `posts`, `keywords`,
//! `keyword_rest` (which also holds `...` and `**nil`) and `block`, so they
//! are gathered and put back in source order. Each Prism parameter node has
//! the range of its Parser counterpart (`arg`, `optarg`, `restarg`, `kwarg`,
//! `kwoptarg`, `kwrestarg`, `kwnilarg`, `forward_arg`, `blockarg`, `mlhs`).

use super::mixins::first_element_line_break::{FirstElementLineBreak, spans};
use super::nodes::Kind;
use crate::offense::Offense;
use ruby_prism::{DefNode, Node};

pub const COP_NAME: &str = "Layout/FirstMethodParameterLineBreak";

const MSG: &str =
    "Add a line break before the first parameter of a multi-line method parameter list.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FirstMethodParameterLineBreak),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (5), 5 repos with AllowMultilineFinalElement false/true (6/6), edge cases (def/defs, no parens, endless def, `...`, `**nil`, mlhs, anonymous params, heredoc defaults, comments, CRLF, BOM, tabs, multibyte) false/true (22/20)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FirstMethodParameterLineBreak;

struct Settings {
    /// `ignore_last_element?`: `!!cop_config['AllowMultilineFinalElement']`.
    ignore_last: bool,
}

impl super::NativeCop for FirstMethodParameterLineBreak {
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
        for (_, node) in file.nodes().of(Kind::DefNode) {
            v.visit_def_node(&node.as_def_node().unwrap());
        }
        v.mixin.into_offenses()
    }
}

struct Checker<'a> {
    mixin: FirstElementLineBreak<'a>,
    ignore_last: bool,
}

impl<'pr> Checker<'_> {
    /// `on_def` / `on_defs`:
    /// `check_method_line_break(node, node.arguments, ignore_last: ...)`.
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        // The mixin returns early on an empty list (`children.empty?`).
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
            self.mixin.check_method_line_break(
                node.location().start() as usize,
                &spans(&children),
                self.ignore_last,
            );
        }
    }
}
