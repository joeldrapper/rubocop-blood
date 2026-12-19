//! `Style/EmptyLambdaParameter`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_block` (not `on_numblock`/`on_itblock`)
//! on a Parser `block` whose send node is a `->` lambda literal (a `send`
//! type in rubocop-ast; `lambda { || }` and `super { || }` are not literals),
//! and, through the `EmptyParameter` mixin, reports its `args` when they are
//! empty but written with delimiters: `-> () {}`, `-> (  ) do end`,
//! `->(\n) {}`. In Prism that is a `LambdaNode` whose parameters are a
//! `BlockParametersNode` with no parameters and no block-locals (`->(;a) {}`
//! has a `shadowarg`, so its `args` are not empty). Numbered and `it`
//! parameters are other Prism nodes (Parser's `numblock`/`itblock`).
//!
//! The offense is the parentheses (the `BlockParametersNode`); the
//! correction removes everything from the end of `->` to the closing `)`.
//! Upstream quirk kept: that removal also drops any comment inside the
//! parentheses (`-> (# c\n) {}` becomes `-> {}`).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::LambdaNode;

pub const COP_NAME: &str = "Style/EmptyLambdaParameter";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyLambdaParameter),
    notes: "0 diffs: spec corpus, 5 repos (src + default), TargetRubyVersion 3.4 variant, \
            ISO-8859-1/Shift_JIS LF/CRLF fixtures (-A byte-identical), \
            difftest -a/-A on rails/mastodon/discourse and -A on specs; no config options",
};

const MSG: &str = "Omit parentheses for the empty lambda parameters.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyLambdaParameter;

impl super::NativeCop for EmptyLambdaParameter {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.nodes())
    }
}

/// Runs the cop over one parsed file.
pub fn check(nodes: &super::nodes::NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    v.walk(nodes);
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
}

impl Checker {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        for (_, node) in nodes.of(super::nodes::Kind::LambdaNode) {
            self.at_lambda(&node.as_lambda_node().unwrap());
        }
    }

    fn at_lambda(&mut self, node: &LambdaNode<'_>) {
        self.on_lambda(node);
    }
}

impl Checker {
    fn on_lambda(&mut self, node: &LambdaNode<'_>) {
        let Some(params) = node.parameters() else {
            return;
        };
        let Some(params) = params.as_block_parameters_node() else {
            return;
        };
        // `args.empty?` (no arguments, no shadow arguments) but not
        // `empty_and_without_delimiters?` (the parentheses are there).
        if params.parameters().is_some()
            || params.locals().iter().next().is_some()
            || params.opening_loc().is_none()
        {
            return;
        }
        let loc = params.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        // `range_between(send_node.source_range.end_pos, args.end_pos)`.
        let from = node.operator_loc().end() as usize;
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin: from,
                end,
                replacement: Vec::new(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, corrected source) for each offense.
    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&crate::cops::nodes::NodeIndex::build(&result.node()))
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                let mut fixed = src.as_bytes().to_vec();
                fixed.splice(e.begin..e.end, e.replacement.iter().copied());
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(fixed).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn spec_examples() {
        assert_eq!(
            run("-> () { do_something }\n"),
            vec![("()".into(), "-> { do_something }\n".into())]
        );
        assert!(run("lambda { || do_something }\n").is_empty());
        assert!(run("def foo\n  super { || do_something }\nend\n").is_empty());
    }

    #[test]
    fn shapes() {
        assert_eq!(run("->(){}"), vec![("()".into(), "->{}".into())]);
        assert_eq!(
            run("-> (  ) do end"),
            vec![("(  )".into(), "-> do end".into())]
        );
        assert_eq!(run("->(\n) {}"), vec![("(\n)".into(), "-> {}".into())]);
        assert!(run("->(;a) {}").is_empty());
        assert!(run("->(a) {}").is_empty());
        assert!(run("-> { _1 }").is_empty());
        assert!(run("-> {}").is_empty());
        assert!(run("proc { || }").is_empty());
    }
}
