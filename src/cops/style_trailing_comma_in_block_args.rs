//! `Style/TrailingCommaInBlockArgs`, matched on Prism's AST and the token
//! stream.
//!
//! Upstream's `on_block` (Parser `block` only: no `numblock`/`itblock`, and
//! no `->` lambda, which Prism models as a `LambdaNode`) counts the `arg`,
//! `optarg` and `kwoptarg` descendants of the block's `args` (inside `mlhs`
//! and default values too), and when there are more than one, looks at the
//! last token between the first two `tPIPE` tokens within the whole block
//! node, the call included. When that token is a comma, it is the offense
//! and the correction removes it.
//!
//! The pipes are not necessarily the block's own: a pipe in the call's
//! receiver or arguments (`a | b`, or a nested block's `|x,|`) comes first,
//! and upstream then reports (and removes) whatever comma precedes the
//! second pipe it finds, even a nested block's one-argument trailing comma.
//! When the first two pipes are adjacent (a nested `{ | | }`) the slice is
//! empty and upstream raises `NoMethodError`, reproduced as a cop error.
//!
//! In Prism terms the block is the `block` of a `CallNode`, `SuperNode` or
//! `ForwardingSuperNode` (whose location is the Parser block's range) with
//! `BlockParametersNode` parameters; `arg` is `RequiredParameterNode`,
//! `optarg` `OptionalParameterNode` and `kwoptarg`
//! `OptionalKeywordParameterNode`. Prism's `ImplicitRestNode` (`|a,|`)
//! has no Parser counterpart and is not counted, and neither is the
//! `RequiredParameterNode` under a nested splat (`|(a, *b),|`), which
//! Parser models as a `restarg`.

use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use crate::tokens::{Kind, Tokens};
use ruby_prism::{
    CallNode, ForwardingSuperNode, Node, OptionalKeywordParameterNode, OptionalParameterNode,
    RequiredParameterNode, SplatNode, SuperNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/TrailingCommaInBlockArgs";

const MSG: &str = "Useless trailing comma present in block arguments.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TrailingCommaInBlockArgs),
    notes: "0 diffs: spec corpus, 5 repos (default + src), stress corpus with trailing commas \
            added to every block (Ruby 2.7/3.3/3.4, 3.4k-4.8k offenses), adversarial edge cases \
            (nested mlhs/splats, pipes in receivers and heredocs, comments); -a/-A autocorrect 0 \
            diffs; no options",
};

pub struct TrailingCommaInBlockArgs;

struct Configured;

impl super::NativeCop for TrailingCommaInBlockArgs {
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
        let mut v = Checker {
            file,
            seen: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    /// `on_block` for a block whose Parser node spans `begin..end`.
    fn on_block(&mut self, begin: usize, end: usize, block: Option<Node<'_>>) {
        let Some(block) = block.and_then(|b| b.as_block_node()) else {
            return;
        };
        let Some(params) = block.parameters() else {
            return;
        };
        let Some(params) = params.as_block_parameters_node() else {
            return; // numbered parameters or `it`: a `numblock`/`itblock`
        };
        let mut count = ArgCount(0);
        count.visit_block_parameters_node(&params);
        if count.0 <= 1 {
            return;
        }
        let tokens = self.file.tokens();
        let Some(last) = last_argument_token(tokens, begin, end) else {
            // `tokens[(begin_pos + 1)..(end_pos - 1)].last` is nil.
            let (line, column) = self.file.source.line_index().line_col(begin);
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `comma?' for nil".into(),
            });
            return;
        };
        if last.kind != Kind::tCOMMA || !self.seen.insert((last.begin, last.end)) {
            return;
        }
        let edits = vec![Edit {
            begin: last.begin,
            end: last.end,
            replacement: vec![],
            replacement_json: None,
        }];
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            last.begin,
            last.end,
            Some(edits),
        ));
    }
}

/// `argument_tokens(node).last`: the last token between the first two
/// `tPIPE` tokens within `begin..end`. `None` when they are adjacent.
fn last_argument_token<'t>(
    tokens: &'t Tokens<'_>,
    begin: usize,
    end: usize,
) -> Option<&'t crate::tokens::Token> {
    let mut pipes = 0;
    let mut last = None;
    for t in tokens.within(begin, end) {
        if t.kind == Kind::tPIPE {
            pipes += 1;
            if pipes == 2 {
                return last;
            }
        } else if pipes == 1 {
            last = Some(t);
        }
    }
    // Fewer than two pipes cannot happen for a block with parameters.
    None
}

/// `node.arguments.each_descendant(:arg, :optarg, :kwoptarg).to_a.size`.
struct ArgCount(usize);

impl<'pr> Visit<'pr> for ArgCount {
    fn visit_required_parameter_node(&mut self, node: &RequiredParameterNode<'pr>) {
        self.0 += 1;
        ruby_prism::visit_required_parameter_node(self, node);
    }

    fn visit_optional_parameter_node(&mut self, node: &OptionalParameterNode<'pr>) {
        self.0 += 1;
        ruby_prism::visit_optional_parameter_node(self, node);
    }

    fn visit_optional_keyword_parameter_node(&mut self, node: &OptionalKeywordParameterNode<'pr>) {
        self.0 += 1;
        ruby_prism::visit_optional_keyword_parameter_node(self, node);
    }

    /// `|(a, *b)|`: Prism wraps the splatted target in a `SplatNode` around
    /// a `RequiredParameterNode`, but Parser's is a `restarg`, not counted.
    fn visit_splat_node(&mut self, node: &SplatNode<'pr>) {
        if node
            .expression()
            .is_some_and(|e| e.as_required_parameter_node().is_some())
        {
            return;
        }
        ruby_prism::visit_splat_node(self, node);
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let loc = node.location();
        self.on_block(loc.start() as usize, loc.end() as usize, node.block());
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let loc = node.location();
        self.on_block(loc.start() as usize, loc.end() as usize, node.block());
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        let loc = node.location();
        let block = node.block().map(|b| b.as_node());
        self.on_block(loc.start() as usize, loc.end() as usize, block);
        ruby_prism::visit_forwarding_super_node(self, node);
    }
}
