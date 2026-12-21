//! `Lint/EmptyExpression`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `begin` node without
//! children (`on_begin` + `children.empty?`), over the whole node. There is
//! no exception for interpolations or argument parentheses: Parser's
//! interpolation `#{}` is a `begin` too, and is flagged. Parser-vs-Prism
//! mapping:
//!
//! * An empty `()` (also `(;)`, `(\n)`, a comment or a line continuation
//!   inside) = a Prism ParenthesesNode without a body, in any position:
//!   statement, assignment value, condition, argument (`foo(())`,
//!   `foo ()`), element (`[()]`), `-> { () }`, `defined?(())`.
//! * An empty interpolation `#{}` (strings, symbols, xstrings, regexps,
//!   heredocs, `%W`/`%I` words) = a Prism EmbeddedStatementsNode without
//!   statements; its location (`#{` to `}`) is Parser's `begin` range.
//! * `not()` / `not(())`: Parser gives the `!` send a single empty `begin`
//!   receiver at the innermost parens; Prism's receiver is the same empty
//!   ParenthesesNode, so it needs no special case.
//! * A non-empty Parser `begin` (several statements, or parens holding an
//!   expression) is never an offense, so other `begin` sources (bodies
//!   with several statements) need no reconstruction.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{EmbeddedStatementsNode, Location, ParenthesesNode};

pub const COP_NAME: &str = "Lint/EmptyExpression";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyExpression),
    notes: "copdiff 0 diffs: spec corpus (12), 5 repos own + default config, adversarial edges (parens/interpolation in every position, heredocs, %W/%I, &., numblock/itblock, CRLF, multibyte) at Ruby 2.7/3.3/3.4; no options, no autocorrect",
};

const MSG: &str = "Avoid empty expressions.";

pub struct EmptyExpression;

pub struct Cfg;

impl super::NativeCop for EmptyExpression {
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
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::ParenthesesNode, Kind::EmbeddedStatementsNode]) {
            let n = nodes.node(id);
            if let Some(p) = n.as_parentheses_node() {
                w.check_parentheses(&p);
            } else if let Some(e) = n.as_embedded_statements_node() {
                w.check_embedded_statements(&e);
            }
        }
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

impl Walker {
    fn add(&mut self, loc: Location<'_>) {
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if !self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
    }
}

impl Walker {
    fn check_parentheses(&mut self, node: &ParenthesesNode<'_>) {
        let empty = match node.body() {
            None => true,
            Some(body) => body
                .as_statements_node()
                .is_some_and(|s| s.body().iter().next().is_none()),
        };
        if empty {
            self.add(node.location());
        }
    }

    fn check_embedded_statements(&mut self, node: &EmbeddedStatementsNode<'_>) {
        let empty = node
            .statements()
            .is_none_or(|s| s.body().iter().next().is_none());
        if empty {
            self.add(node.location());
        }
    }
}
