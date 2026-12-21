//! `Lint/EmptyBlock`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_block` for every Parser `block` node
//! (not `numblock`/`itblock`, which always have a body) and flags one
//! without a body, unless:
//!
//! * `AllowEmptyLambdas` and `lambda_or_proc?`: `BlockNode#lambda?` is
//!   `send_node.method?(:lambda)` (a stabby lambda, or a call named `lambda`
//!   with any receiver, arguments or `&.`); `proc?` is a receiverless,
//!   argumentless `proc` or `Proc.new`/`::Proc.new` without arguments (not
//!   `&.`);
//! * `AllowComments` and `processed_source.contains_comment?` finds a comment
//!   starting on one of the block's lines, unless the comment starting on its
//!   first line is a `disable`/`todo`(-`next`) directive whose `cop_names`
//!   include the cop (`all`, `Lint` or `Lint/EmptyBlock`).
//!
//! Parser `block` nodes are Prism's `CallNode`, `SuperNode` and
//! `ForwardingSuperNode` carrying a `BlockNode` without numbered or `it`
//! parameters, and `LambdaNode`s without them; the offense is the whole
//! node (receiver through the closing `}`/`end`), as Prism's location is.

use super::nodes::Kind;
use super::util::{line0, offense};
use crate::config::value::Value;
use crate::directives::{Comment, CopIndex, DirectiveComment, comments};
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Location, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/EmptyBlock";

const MSG: &str = "Empty block detected.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyBlock),
    notes: "zero diffs: spec corpus, 5 repos src/default, rubocop spec suite, \
            AllowComments/AllowEmptyLambdas true/false/non-boolean on the default repos \
            and on adversarial inputs under Ruby 2.7 and 3.4 (disable/todo/enable \
            directives on the first/last line, with Lint/RedundantCopDisableDirective, \
            =begin comments, heredocs, &., super, stabby/lambda/proc/Proc.new shapes, \
            numblock/itblock, CRLF, Latin-1, Shift_JIS); no autocorrect upstream \
            (-A leaves files unchanged on both sides)",
};

pub struct EmptyBlock;

struct Settings {
    allow_comments: bool,
    allow_empty_lambdas: bool,
    /// `Cop::Registry.global`, for a directive's `cop_names`.
    registry: CopIndex,
}

impl super::NativeCop for EmptyBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Settings {
            allow_comments: cop_config.get("AllowComments").is_some_and(Value::truthy),
            allow_empty_lambdas: cop_config
                .get("AllowEmptyLambdas")
                .is_some_and(Value::truthy),
            registry: CopIndex::new(config.registry_names()),
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            settings: self,
            comment_index: None,
            out: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::SuperNode,
            Kind::ForwardingSuperNode,
            Kind::LambdaNode,
        ]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                if let Some(block) = node.block().and_then(|b| b.as_block_node())
                    && let Some(body) = Walker::block_body(&block)
                {
                    let lp = node.name().as_slice() == b"lambda" || proc_call(&node);
                    w.on_block(&node.location(), body, lp);
                }
            } else if let Some(node) = node.as_super_node() {
                if let Some(block) = node.block().and_then(|b| b.as_block_node())
                    && let Some(body) = Walker::block_body(&block)
                {
                    w.on_block(&node.location(), body, false);
                }
            } else if let Some(node) = node.as_forwarding_super_node() {
                if let Some(block) = node.block()
                    && let Some(body) = Walker::block_body(&block)
                {
                    w.on_block(&node.location(), body, false);
                }
            } else if let Some(node) = node.as_lambda_node()
                && plain_block(node.parameters())
            {
                w.on_block(&node.location(), node.body(), true);
            }
        }
        w.out
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    settings: &'a Settings,
    /// `processed_source.comment_index`: 0-based start line to the last
    /// comment starting there, built on first use.
    comment_index: Option<HashMap<usize, Comment>>,
    out: Vec<Offense>,
}

/// Whether the block is a Parser `block` (not `numblock`/`itblock`).
fn plain_block(params: Option<Node<'_>>) -> bool {
    !matches!(
        params,
        Some(Node::NumberedParametersNode { .. } | Node::ItParametersNode { .. })
    )
}

/// `proc?` for a block's send node.
fn proc_call(call: &CallNode<'_>) -> bool {
    if call.arguments().is_some() {
        return false;
    }
    let name = call.name().as_slice();
    match call.receiver() {
        None => name == b"proc",
        Some(recv) => {
            name == b"new"
                && !call.is_safe_navigation()
                && match &recv {
                    Node::ConstantReadNode { .. } => {
                        recv.as_constant_read_node().unwrap().name().as_slice() == b"Proc"
                    }
                    Node::ConstantPathNode { .. } => {
                        let p = recv.as_constant_path_node().unwrap();
                        p.parent().is_none() && p.name().is_some_and(|n| n.as_slice() == b"Proc")
                    }
                    _ => false,
                }
        }
    }
}

impl Walker<'_, '_> {
    /// `on_block` for a block node spanning `loc`; `lambda_or_proc` is
    /// `lambda_or_proc?`.
    fn on_block(&mut self, loc: &Location<'_>, body: Option<Node<'_>>, lambda_or_proc: bool) {
        if body.is_some() {
            return;
        }
        if self.settings.allow_empty_lambdas && lambda_or_proc {
            return;
        }
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if self.settings.allow_comments && self.allow_comment(begin, end) {
            return;
        }
        self.out.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            None,
        ));
    }

    /// `allow_comment?(node)`.
    fn allow_comment(&mut self, begin: usize, end: usize) -> bool {
        let src = self.file.source;
        let (first, last) = (line0(src, begin), line0(src, end));
        let parse = self.file.parse;
        let index = self.comment_index.get_or_insert_with(|| {
            comments(parse)
                .into_iter()
                .map(|c| (line0(src, c.begin), c))
                .collect()
        });
        if !(first..=last).any(|l| index.contains_key(&l)) {
            return false;
        }
        let Some(c) = index.get(&first).copied() else {
            return true;
        };
        let d = DirectiveComment::new(Some(c), c.text(&src.raw).to_vec(), first as i64 + 1);
        !(d.disabled()
            && d.cop_names(&self.settings.registry)
                .iter()
                .any(|n| n == COP_NAME))
    }

    fn block_body<'pr>(block: &BlockNode<'pr>) -> Option<Option<Node<'pr>>> {
        plain_block(block.parameters()).then(|| block.body())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ruby_prism::Visit;

    /// `proc?` of the outermost call carrying a block in `code`.
    fn is_proc(code: &str) -> bool {
        struct Find(Option<bool>);
        impl<'pr> Visit<'pr> for Find {
            fn visit_call_node(&mut self, node: &CallNode<'pr>) {
                if self.0.is_none() && node.block().is_some() {
                    self.0 = Some(proc_call(node));
                }
                ruby_prism::visit_call_node(self, node);
            }
        }
        let parse = ruby_prism::parse(code.as_bytes());
        let mut f = Find(None);
        f.visit(&parse.node());
        f.0.expect("a call with a block")
    }

    #[test]
    fn proc_shapes() {
        assert!(is_proc("proc {}"));
        assert!(is_proc("proc() {}"));
        assert!(is_proc("Proc.new {}"));
        assert!(is_proc("::Proc.new {}"));
        assert!(!is_proc("proc(1) {}"));
        assert!(!is_proc("foo.proc {}"));
        assert!(!is_proc("Proc&.new {}"));
        assert!(!is_proc("Foo::Proc.new {}"));
        assert!(!is_proc("Proc.new(1) {}"));
        assert!(!is_proc("lambda {}"));
    }
}
