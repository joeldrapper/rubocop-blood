//! `Style/OptionalArguments`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_def`/`on_defs`: walking the Parser `args`
//! in source order, every `optarg` whose index is below the last `arg`'s is
//! an offense (at the `optarg`, `name = value`). Parser's `args` children
//! are Prism's `ParametersNode` lists in source order: `requireds`,
//! `optionals`, `rest`, `posts`, keywords, `**`, `&`. A Parser `arg` is a
//! Prism `RequiredParameterNode`; a destructuring `(a, b)` is an `mlhs` in
//! Parser (a `MultiTargetNode` in Prism), not an `arg`. Required parameters
//! before the optionals never put an `arg` after them, so the offenses are
//! all the optionals exactly when some `posts` entry is a
//! `RequiredParameterNode`. No correction; the cop has no options.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{DefNode, Visit};

pub const COP_NAME: &str = "Style/OptionalArguments";
const MSG: &str = "Optional arguments should appear at the end of the argument list.";

pub const COP: super::Cop = super::Cop {
    native: Some(&OptionalArguments),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 repos own + default config, edge files + sinatra/rails at TargetRubyVersion \
            2.7/3.2/3.3/3.4 (Parser and Prism engines: rest, mlhs, kwargs, `...`, endless and singleton defs, \
            nested defs, blocks/lambdas, heredocs, CRLF, BOM, Latin-1, multibyte, tabs, __END__, directives); \
            no options; no corrector upstream",
};

pub struct OptionalArguments;

struct Cfg;

impl super::NativeCop for OptionalArguments {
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
        check(&file.parse.node())
    }
}

fn check(root: &ruby_prism::Node<'_>) -> Vec<Offense> {
    let mut v = Visitor { offenses: vec![] };
    v.visit(root);
    v.offenses
}

struct Visitor {
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Visitor {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if let Some(params) = node.parameters() {
            let arg_after = params
                .posts()
                .iter()
                .any(|p| p.as_required_parameter_node().is_some());
            if arg_after {
                for opt in params.optionals().iter() {
                    let loc = opt.location();
                    self.offenses.push(offense(
                        COP_NAME,
                        Severity::Convention,
                        MSG.to_string(),
                        loc.start() as usize,
                        loc.end() as usize,
                        None,
                    ));
                }
            }
        }
        ruby_prism::visit_def_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offsets(code: &str) -> Vec<(usize, usize)> {
        let parse = ruby_prism::parse(code.as_bytes());
        let mut v: Vec<_> = check(&parse.node())
            .iter()
            .map(|o| (o.begin, o.end))
            .collect();
        v.sort();
        v
    }

    #[test]
    fn misplaced_optionals() {
        assert_eq!(offsets("def foo(a = 1, b)\nend\n"), vec![(8, 13)]);
        assert_eq!(
            offsets("def foo(a = 1, b = 2, c)\nend\n"),
            vec![(8, 13), (15, 20)]
        );
        assert_eq!(offsets("def self.foo(a = 1, b)\nend\n"), vec![(13, 18)]);
        assert_eq!(
            offsets("def foo(x, a = 1, *r, b, k: 1)\nend\n"),
            vec![(11, 16)]
        );
        // nested defs are visited too
        assert_eq!(
            offsets("def o\n  def i(a = 1, b) = b\nend\n"),
            vec![(14, 19)]
        );
    }

    #[test]
    fn allowed() {
        assert!(offsets("def foo(a, b = 2, c = 3)\nend\n").is_empty());
        assert!(offsets("def foo(a = 1, *r)\nend\n").is_empty());
        assert!(offsets("def foo(a = 1, (b, c))\nend\n").is_empty());
        assert!(offsets("def foo(a = 1, b:, &blk)\nend\n").is_empty());
        assert!(offsets("foo { |a = 1, b| }\n").is_empty());
        assert!(offsets("->(a = 1, b) {}\n").is_empty());
    }
}
