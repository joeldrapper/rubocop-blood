//! `Lint/UselessDefined`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `defined?` node whose only
//! argument is a `str`, `dstr`, `sym` or `dsym`, with the whole `defined?`
//! node as the offense. No configuration, no autocorrect. Parser-vs-Prism
//! mapping:
//!
//! * `defined?` = Prism's DefinedNode; its `value` is the argument. The
//!   parentheses of `defined?(x)` belong to the DefinedNode in both ASTs, so
//!   the offense (the DefinedNode's location) includes them. A second pair,
//!   `defined?((:foo))`, is a Parser `begin` = Prism ParenthesesNode, which
//!   does not count.
//! * `str` = StringNode (also `?a`, heredocs, `%q{}`) and SourceFileNode
//!   (`__FILE__`, which Parser emits as a `str` literal).
//! * `dstr` = InterpolatedStringNode (interpolation, adjacent-literal
//!   concatenation `"a" "b"`, interpolated heredocs). An XStringNode
//!   (`xstr`) does not count.
//! * `sym` = SymbolNode (`:a`, `:"a"`, `%s(a)`); `dsym` =
//!   InterpolatedSymbolNode.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{DefinedNode, Node};

pub const COP_NAME: &str = "Lint/UselessDefined";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessDefined),
    notes: "0 diffs: spec corpus (4), 5 repos own + default config (0 offenses), edge-case file (12; parens, heredocs, __FILE__, xstr, dsym) at TargetRubyVersion 2.7 and 3.4; no options, no autocorrect",
};

pub struct UselessDefined;

pub struct Cfg;

impl super::NativeCop for UselessDefined {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        for (_, n) in file.nodes().of(super::nodes::Kind::DefinedNode) {
            w.on_defined(&n.as_defined_node().unwrap());
        }
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// Upstream's `TYPES[node.first_argument.type]`.
fn argument_type(node: &Node<'_>) -> Option<&'static str> {
    match node {
        Node::StringNode { .. }
        | Node::SourceFileNode { .. }
        | Node::InterpolatedStringNode { .. } => Some("string"),
        Node::SymbolNode { .. } | Node::InterpolatedSymbolNode { .. } => Some("symbol"),
        _ => None,
    }
}

impl Walker {
    fn on_defined(&mut self, node: &DefinedNode<'_>) {
        if let Some(ty) = argument_type(&node.value()) {
            let loc = node.location();
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                format!(
                    "Calling `defined?` with a {ty} argument will always return a truthy value."
                ),
                loc.start() as usize,
                loc.end() as usize,
                None,
            ));
        }
    }
}
