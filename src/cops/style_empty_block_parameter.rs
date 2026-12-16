//! `Style/EmptyBlockParameter`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_block` (only `block`, not `numblock` or
//! `itblock`) skips a lambda literal (`-> {}`) and otherwise runs the
//! `EmptyParameter` mixin: a Parser `args` without children whose
//! expression is not `nil` (i.e. it has its `|...|` delimiters) is the
//! offense, and the correction removes from the end of the block's opener
//! (`{` / `do`) through the end of the `args`.
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser `block` whose send is not a lambda literal = a Prism
//!   BlockNode (calls, `super`, `zsuper`, safe navigation alike); a lambda
//!   literal is a LambdaNode, which this cop never visits. `lambda { || }`
//!   is a call with a BlockNode, so it is flagged, as upstream does.
//! * The Parser `args` = the BlockNode's BlockParametersNode; it has no
//!   children when it has no ParametersNode and no block locals (`|;x|`
//!   gives Parser a `shadowarg`). Numbered and `it` parameters are
//!   `numblock`/`itblock` in Parser, which the cop does not handle.
//! * `args.source_range` = the BlockParametersNode's location (`|` to `|`,
//!   also for `| |` or a `||` token); `block.loc.begin` = the BlockNode's
//!   `opening_loc`.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, Visit};

pub const COP_NAME: &str = "Style/EmptyBlockParameter";
const MSG: &str = "Omit pipes for the empty block parameters.";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyBlockParameter),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, src+default repos, edge cases (super, &., lambda, `| |`, block locals, \
            it/numbered blocks, heredocs, comments, CRLF, multibyte) at Ruby 2.7, 3.4 and parser_prism; \
            native autocorrect -a/-A on specs, full corpus and edge-case dirs",
};

/// The `EmptyParameter` mixin (shared with `Style/EmptyLambdaParameter`).
pub mod empty_parameter {
    use ruby_prism::Node;

    /// `EmptyParameter#check`'s condition on a Parser `block`'s `args`,
    /// given the Prism parameters of a BlockNode or LambdaNode: the byte
    /// range of an `args` that has no children but has delimiters (`||`,
    /// `| |`, `()`), the offense range. `None` (no delimiters), a numbered
    /// or `it` parameter node (not a Parser `block`), or a non-empty list
    /// give `None`.
    pub fn empty_args_range(parameters: Option<Node<'_>>) -> Option<(usize, usize)> {
        let params = parameters?.as_block_parameters_node()?;
        if params.parameters().is_some() || !params.locals().is_empty() {
            return None;
        }
        let loc = params.location();
        Some((loc.start() as usize, loc.end() as usize))
    }
}

pub struct EmptyBlockParameter;

struct Cfg;

impl super::NativeCop for EmptyBlockParameter {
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

    fn native_autocorrect(&self) -> bool {
        true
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
    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        if let Some((begin, end)) = empty_parameter::empty_args_range(node.parameters()) {
            // `range_between(block.loc.begin.end_pos, args.end_pos)`.
            let edit = Edit {
                begin: node.opening_loc().end() as usize,
                end,
                replacement: vec![],
                replacement_json: None,
            };
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                begin,
                end,
                Some(vec![edit]),
            ));
        }
        ruby_prism::visit_block_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize, usize)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs: Vec<_> = check(&result.node())
            .into_iter()
            .map(|o| (o.begin, o.end, o.edits[0].begin))
            .collect();
        offs.sort();
        offs
    }

    #[test]
    fn flags_empty_pipes() {
        assert_eq!(run("a { || x }"), vec![(4, 6, 3)]);
        assert_eq!(run("a do ||\nend"), vec![(5, 7, 4)]);
        assert_eq!(run("a { | | }"), vec![(4, 7, 3)]);
        assert_eq!(run("super { || }"), vec![(8, 10, 7)]);
        assert_eq!(run("def f; super() { || }; end"), vec![(17, 19, 16)]);
        assert_eq!(run("a&.b { || }"), vec![(7, 9, 6)]);
        assert_eq!(run("lambda { || }"), vec![(9, 11, 8)]);
        assert_eq!(run("a { || b { || } }"), vec![(4, 6, 3), (11, 13, 10)]);
    }

    #[test]
    fn accepts_other_blocks() {
        assert!(run("a { }").is_empty());
        assert!(run("a { |x| }").is_empty());
        assert!(run("a { |;x| }").is_empty());
        assert!(run("a { |*| }").is_empty());
        assert!(run("a { _1 }").is_empty());
        assert!(run("-> () { }").is_empty());
        assert!(run("-> { }").is_empty());
    }
}
