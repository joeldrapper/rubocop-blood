//! `Lint/RedundantWithIndex`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `block`/`numblock`/`itblock`
//! whose send is a `call` to `each_with_index` or `with_index` (any
//! arguments) with a receiver, and whose block takes no index: `(args)`,
//! `(args (arg _))`, a numblock using only `_1`, or any itblock. A
//! `with_index` call is skipped when its receiver has no receiver itself
//! (`each.with_index`). The offense runs from the selector to the end of
//! the send; the correction replaces the selector with `each`
//! (`each_with_index`) or removes that range and the dot (`with_index`).
//! Parser-vs-Prism mapping:
//!
//! * The block = a Prism CallNode whose `block` is a BlockNode. Prism's
//!   SuperNode/ForwardingSuperNode/LambdaNode blocks are Parser blocks whose
//!   send is not a `call`, so `node.receiver` is nil: never an offense.
//! * `numblock` = a BlockNode with NumberedParametersNode (its `maximum` is
//!   Parser's count), `itblock` = ItParametersNode. Below target Ruby 2.7
//!   Parser reads `_1`/`_2` as plain names, so the block is `(args)`.
//!   Below 3.4 `it` is a plain name too, and `(args)` matches as the
//!   itblock does.
//! * `(args)` = no parameters, or `||` without block-locals.
//!   `(args (arg _))` = `|v|` or `|v,|` (RuboCop's builder does not emit
//!   `procarg0`): exactly one RequiredParameterNode, rest absent or an
//!   ImplicitRestNode, nothing else, no block-locals (`shadowarg`).
//! * `node.receiver.receiver` is rubocop-ast's `receiver` on whatever the
//!   receiver is: a CallNode's receiver (with or without a literal block,
//!   since a block's `receiver` is its call's); a `defs`' singleton (a
//!   Prism DefNode's receiver); nil for everything else (super, yield,
//!   `defined?`, lambdas, literals, variables, ...).
//! * The send's range is `util::send_range` (without the block); the dot
//!   is `call_operator_loc` (`.`, `&.` or `::`).

use super::util::{BlockKind, block_kind, literal_block, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/RedundantWithIndex";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantWithIndex),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), edge cases at TargetRubyVersion 2.6/3.3/3.4 and parser_prism, autocorrect -a/-A on rails, mastodon, discourse and specs.",
};

const MSG_EACH_WITH_INDEX: &str = "Use `each` instead of `each_with_index`.";
const MSG_WITH_INDEX: &str = "Remove redundant `with_index`.";

pub struct RedundantWithIndex;

pub struct Cfg {
    /// Target Ruby >= 2.7: `_1` blocks are `numblock`s.
    numblock: bool,
}

impl super::NativeCop for RedundantWithIndex {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            numblock: config.target_ruby_version() >= 2.7,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            numblock: self.numblock,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    numblock: bool,
    offenses: Vec<Offense>,
}

/// rubocop-ast's `receiver` on any node (`Node#receiver`, or the
/// `MethodDispatchNode`/`DefNode` overrides).
fn receiver_of<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(call) = node.as_call_node() {
        return call.receiver();
    }
    if let Some(def) = node.as_def_node() {
        return def.receiver();
    }
    None
}

impl Walker {
    /// The block's parameters as the pattern's
    /// `{(args (arg _)) (args)}` / `(numblock _ 1 ...)` / `(itblock ...)`.
    fn no_index_param(&self, block: &BlockNode<'_>) -> bool {
        let Some(params) = block.parameters() else {
            return true;
        };
        match block_kind(block) {
            BlockKind::Itblock => return true,
            BlockKind::Numblock => {
                return !self.numblock
                    || params
                        .as_numbered_parameters_node()
                        .is_some_and(|n| n.maximum() == 1);
            }
            BlockKind::Block => {}
        }
        let Some(bp) = params.as_block_parameters_node() else {
            return false;
        };
        if bp.locals().iter().next().is_some() {
            return false;
        }
        let Some(p) = bp.parameters() else {
            return true;
        };
        let requireds: Vec<Node<'_>> = p.requireds().iter().collect();
        requireds.len() == 1
            && requireds[0].as_required_parameter_node().is_some()
            && p.optionals().iter().next().is_none()
            && p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some())
            && p.posts().iter().next().is_none()
            && p.keywords().iter().next().is_none()
            && p.keyword_rest().is_none()
            && p.block().is_none()
    }

    fn on_block(&mut self, call: &CallNode<'_>, block: &BlockNode<'_>) {
        let Some(receiver) = call.receiver() else {
            return;
        };
        let name = call.name();
        let name = name.as_slice();
        let with_index = name == b"with_index";
        if with_index && receiver_of(&receiver).is_none() {
            return;
        }
        if !(with_index || name == b"each_with_index") || !self.no_index_param(block) {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        let begin = selector.start() as usize;
        let (_, end) = send_range(call);
        let (message, edits) = if with_index {
            // Upstream removes the range, then the dot; its corrector lists
            // the edits in source order, the dot first.
            let mut edits = vec![];
            if let Some(dot) = call.call_operator_loc() {
                edits.push(remove(dot.start() as usize, dot.end() as usize));
            }
            edits.push(remove(begin, end));
            (MSG_WITH_INDEX, edits)
        } else {
            let edit = Edit {
                begin,
                end: selector.end() as usize,
                replacement: b"each".to_vec(),
                replacement_json: None,
            };
            (MSG_EACH_WITH_INDEX, vec![edit])
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message.to_string(),
            begin,
            end,
            Some(edits),
        ));
    }
}

fn remove(begin: usize, end: usize) -> Edit {
    Edit {
        begin,
        end,
        replacement: vec![],
        replacement_json: None,
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(block) = literal_block(node) {
            self.on_block(node, &block);
        }
        ruby_prism::visit_call_node(self, node);
    }
}
