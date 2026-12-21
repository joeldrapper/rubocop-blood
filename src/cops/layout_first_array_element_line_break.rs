//! `Layout/FirstArrayElementLineBreak`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_children_line_break` from the
//! `FirstElementLineBreak` mixin ([`super::mixins::first_element_line_break`])
//! on every `array` node's children, with `ignore_last:` set by
//! `AllowMultilineFinalElement`, unless the array has no brackets and is
//! not right after an `=`, has no brackets under `AllowImplicitArrayLiterals`,
//! or is a `[[`-style nested array under a compact
//! `Layout/SpaceInsideArrayLiteralBrackets`.
//!
//! Parser's `array` nodes are Prism's `ArrayNode`s (literals, `%w`/`%i`
//! lists, and the bracketless arrays of `a = 1, 2`, `a, b = 1, 2`,
//! `x.y = 1, 2` and `a = *b`, which start at the same byte in both), plus
//! the exception list of a `rescue A, B` clause. That last one never
//! passes `on_array`'s first guard: it has no `loc.begin`, and the text
//! before its first exception on that line ends with `rescue`, not `=`.

use super::mixins::first_element_line_break::{
    FirstElementLineBreak as Mixin, line_prefix_ends_with, spans,
};
use super::nodes::Kind;
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::{ArrayNode, Node};

pub const COP_NAME: &str = "Layout/FirstArrayElementLineBreak";

const MSG: &str = "Add a line break before the first element of a multi-line array.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FirstArrayElementLineBreak),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (10), 5 repos default (629), 3 repos AllowMultilineFinalElement/AllowImplicitArrayLiterals/compact brackets (550/600/565), edge cases under Ruby 2.7 and 3.4 (implicit arrays, masgn, %w/%i, heredocs, splats, rescue lists, endless def, pin, it/_1, CRLF, BOM, multibyte, tabs)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FirstArrayElementLineBreak;

struct Settings {
    /// `ignore_last_element?`: `!!cop_config['AllowMultilineFinalElement']`.
    ignore_last: bool,
    /// `allow_implicit_array_brackets?`:
    /// `!!cop_config['AllowImplicitArrayLiterals']`.
    allow_implicit: bool,
    /// `compact_array_brackets_enforced?`.
    compact: bool,
}

impl super::NativeCop for FirstArrayElementLineBreak {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |key: &str| cop_config.get(key).is_some_and(|v| v.truthy());
        // compact_array_brackets_enforced?:
        //   config.cop_enabled?('Layout/SpaceInsideArrayLiteralBrackets') &&
        //     config.for_cop(...)['EnforcedStyle'] == 'compact'
        let brackets = "Layout/SpaceInsideArrayLiteralBrackets";
        let compact = config.cop_enabled_in_config(brackets)
            && config.for_cop_owned(brackets).str("EnforcedStyle") == Some("compact");
        Ok(Box::new(Settings {
            ignore_last: truthy("AllowMultilineFinalElement"),
            allow_implicit: truthy("AllowImplicitArrayLiterals"),
            compact,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            mixin: Mixin::new(COP_NAME, MSG, file.source),
            settings: self,
            src: file.source,
        };
        for (_, node) in file.nodes().of(Kind::ArrayNode) {
            v.visit_array_node(&node.as_array_node().unwrap());
        }
        v.mixin.into_offenses()
    }
}

struct Checker<'a> {
    mixin: Mixin<'a>,
    settings: &'a Settings,
    src: &'a SourceFile,
}

impl Checker<'_> {
    /// `on_array`.
    fn on_array(&mut self, node: &ArrayNode<'_>) {
        let start = node.location().start() as usize;
        let opening = node.opening_loc();
        // return if !node.loc.begin && !assignment_on_same_line?(node)
        if opening.is_none() && !self.assignment_on_same_line(start) {
            return;
        }
        // return if allow_implicit_array_brackets? && !node.bracketed?
        if self.settings.allow_implicit && opening.is_none() {
            return;
        }
        let elements: Vec<Node<'_>> = node.elements().iter().collect();
        if self.compact_nested_array(opening.map(|o| o.as_slice()), elements.first()) {
            return;
        }
        let children = spans(&elements);
        self.mixin
            .check_children_line_break(start, &children, self.settings.ignore_last);
    }

    /// `assignment_on_same_line?(node)`: the array's line ends with `=`
    /// (and whitespace) before the array.
    fn assignment_on_same_line(&self, start: usize) -> bool {
        line_prefix_ends_with(self.src, start, start, '=')
    }

    /// `compact_nested_array?(node)`: `node.square_brackets? &&
    /// node.children.first&.source&.start_with?('[') &&
    /// compact_array_brackets_enforced?`.
    fn compact_nested_array(&self, opening: Option<&[u8]>, first: Option<&Node<'_>>) -> bool {
        opening == Some(b"[")
            && first.is_some_and(|f| self.src.raw.get(f.location().start() as usize) == Some(&b'['))
            && self.settings.compact
    }
}

impl<'pr> Checker<'_> {
    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        self.on_array(node);
    }
}
