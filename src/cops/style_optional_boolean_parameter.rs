//! `Style/OptionalBooleanParameter`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_def` (aliased
//! `on_defs`), on the Parser gem's AST:
//!
//! * `def`/`defs` are both Prism's `DefNode` (`defs` has a receiver);
//!   `node.method_name` is `DefNode#name`, compared as a string against
//!   `AllowedMethods` (plus the deprecated `IgnoredMethods`/
//!   `ExcludedMethods`) by the `AllowedMethods` mixin
//!   ([`AllowedMethods::allowed_method`]; patterns are not consulted).
//! * `node.arguments` are the top-level children of the `args` node; the
//!   only `optarg`s among them are Prism's `ParametersNode#optionals`
//!   (`OptionalParameterNode`). Optional parameters never appear inside a
//!   destructuring `mlhs` or in a block, so no other place holds one.
//! * `default_value.boolean_type?` is a `true`/`false` literal: Prism's
//!   `TrueNode`/`FalseNode`. A parenthesized `(true)` is a Parser `begin`
//!   (Prism `ParenthesesNode`) and is not boolean.
//! * The offense covers the `optarg`'s expression (name through default
//!   value), which is the `OptionalParameterNode`'s location. The message
//!   uses `argument.name` (the name's source), the default's source and the
//!   argument's source, all as Parser's buffer holds them (UTF-8, CRLF as
//!   LF: [`crate::source::SourceFile::text`]).
//! * The cop has no corrector (no `AutoCorrector`), so offenses are never
//!   correctable.

use crate::config::{Config, CopConfig};
use crate::cops::mixins::allowed_methods::AllowedMethods;
use crate::offense::{Offense, Severity};
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Style/OptionalBooleanParameter";
pub const COP: super::Cop = super::Cop {
    native: Some(&OptionalBooleanParameter),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 repos own + default config, AllowedMethods/IgnoredMethods/ExcludedMethods variants; no autocorrect",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct OptionalBooleanParameter;

impl super::NativeCop for OptionalBooleanParameter {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            allowed: AllowedMethods::from_config(cop_config)?,
        }))
    }
}

struct Configured {
    allowed: AllowedMethods,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            source: file.source,
            allowed: &self.allowed,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    allowed: &'a AllowedMethods,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn text(&self, start: usize, end: usize) -> String {
        self.source.exact_text(start, end)
    }

    /// `on_def`/`on_defs`.
    fn on_def(&mut self, node: &DefNode<'_>) {
        let name = String::from_utf8_lossy(node.name().as_slice());
        if self.allowed.allowed_method(&name) {
            return;
        }
        let Some(params) = node.parameters() else {
            return;
        };
        for arg in params.optionals().iter() {
            let Some(arg) = arg.as_optional_parameter_node() else {
                continue;
            };
            let value = arg.value();
            if !matches!(value, Node::TrueNode { .. } | Node::FalseNode { .. }) {
                continue;
            }
            let loc = arg.location();
            let (begin, end) = (loc.start() as usize, loc.end() as usize);
            let name_loc = arg.name_loc();
            let value_loc = value.location();
            let message = format!(
                "Prefer keyword arguments for arguments with a boolean default value; \
                 use `{}: {}` instead of `{}`.",
                self.text(name_loc.start() as usize, name_loc.end() as usize),
                self.text(value_loc.start() as usize, value_loc.end() as usize),
                self.text(begin, end),
            );
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message_state: self.source.formatted_state(&message),
                message,
                begin,
                end,
                ..Default::default()
            });
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}
