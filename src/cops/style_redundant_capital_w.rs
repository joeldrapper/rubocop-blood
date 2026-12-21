//! `Style/RedundantCapitalW`, matched on Prism's AST.
//!
//! Upstream (`PercentLiteral#process`) checks every Parser `array` whose
//! `loc.begin` is `%W` plus a delimiter: in Prism an `ArrayNode` whose
//! opening starts with `%W`. Its elements map one to one: Parser's `dstr`
//! is Prism's `InterpolatedStringNode` (also for `#@ivar`), `str` is
//! `StringNode`. A static element still keeps `%W` when its source needs
//! double quotes (`Util#double_quotes_required?`: a `'`, or an odd run of
//! backslashes not followed by `"`).

use super::style_string_literals::double_quotes_required;
use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::ArrayNode;

pub const COP_NAME: &str = "Style/RedundantCapitalW";

const MSG: &str = "Do not use `%W` unless interpolation is needed. If not, use `%w`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantCapitalW),
    notes: "zero offense and autocorrect diffs: spec corpus, real-world corpus (default and own config); no options",
};

pub struct RedundantCapitalW;

struct Configured;

impl super::NativeCop for RedundantCapitalW {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.nodes())
    }
}

pub fn check(nodes: &super::nodes::NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    v.walk(nodes);
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
}

impl Checker {
    fn check(&mut self, node: &ArrayNode<'_>) {
        let Some(opening) = node.opening_loc() else {
            return;
        };
        let begin = opening.as_slice();
        // `type(node) == '%W'`: the opening minus its delimiter.
        if !(begin.starts_with(b"%W") && begin.len() == 3) {
            return;
        }
        // `requires_interpolation?`
        let requires = node.elements().iter().any(|e| {
            e.as_interpolated_string_node().is_some()
                || double_quotes_required(e.location().as_slice())
        });
        if requires {
            return;
        }
        let replacement = begin
            .iter()
            .map(|&b| if b == b'W' { b'w' } else { b })
            .collect();
        let loc = node.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            loc.start() as usize,
            loc.end() as usize,
            Some(vec![Edit {
                begin: opening.start() as usize,
                end: opening.end() as usize,
                replacement,
                replacement_json: None,
            }]),
        ));
    }
}

impl Checker {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        for (_, node) in nodes.of(super::nodes::Kind::ArrayNode) {
            self.at_array(&node.as_array_node().unwrap());
        }
    }

    fn at_array(&mut self, node: &ArrayNode<'_>) {
        self.check(node);
    }
}
