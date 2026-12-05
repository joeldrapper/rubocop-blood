//! `Layout/MultilineMethodArgumentLineBreaks`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_line_breaks` from the
//! `MultilineElementLineBreaks` mixin ([`super::mixins::multiline_element_line_breaks`])
//! on the arguments of every `send`/`csend` but `[]=`, with `ignore_last:`
//! set by `AllowMultilineFinalElement`. A last argument that is a hash
//! without braces (keyword arguments) is replaced by its pairs.
//!
//! Parser's `send`/`csend` nodes with arguments are Prism's `CallNode`s and
//! the `(send recv :[] args...)` inside an index operator-assignment
//! (`a[i] += 1`, `a[i] ||= 1`, `a[i] &&= 1`: Prism's `Index*WriteNode`s).
//! Parser's argument list ends with the `block_pass` (`&blk`), which Prism
//! keeps as the call's `block` when it is a `BlockArgumentNode`. A braceless
//! hash is Prism's `KeywordHashNode`; its Parser children (`pair`,
//! `kwsplat`, `forwarded_kwrestarg`) are its elements. `[]=` calls (index
//! assignments and `IndexTargetNode`s in `masgn`/`rescue`/`for`) are
//! skipped, as upstream does; `super`, `yield` and `match_with_lvasgn` are
//! not `send`s in Parser.

use super::mixins::multiline_element_line_breaks::ElementLineBreaks;
use crate::offense::Offense;
use ruby_prism::{
    ArgumentsNode, CallNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, Node,
    Visit,
};

pub const COP_NAME: &str = "Layout/MultilineMethodArgumentLineBreaks";

const MSG: &str = "Each argument in a multi-line method call must start on a separate line.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineMethodArgumentLineBreaks),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (23), 5 repos with AllowMultilineFinalElement false/true (2962/2456), edge cases (keyword hash, block-pass, &., index op-assign, []=, heredocs, anonymous/forwarded args, CRLF, BOM, multibyte, tabs, directives)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineMethodArgumentLineBreaks;

struct Settings {
    /// `ignore_last_element?`: `!!cop_config['AllowMultilineFinalElement']`.
    ignore_last: bool,
}

impl super::NativeCop for MultilineMethodArgumentLineBreaks {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Settings {
            ignore_last: cop_config
                .get("AllowMultilineFinalElement")
                .is_some_and(|v| v.truthy()),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            mixin: ElementLineBreaks::new(COP_NAME, MSG, file.source),
            ignore_last: self.ignore_last,
        };
        v.visit(&file.parse.node());
        v.mixin.into_offenses()
    }
}

struct Checker<'a> {
    mixin: ElementLineBreaks<'a>,
    ignore_last: bool,
}

impl Checker<'_> {
    /// `on_send` once `node.arguments` is known: the trailing braceless
    /// hash's pairs replace it, then `check_line_breaks`.
    fn check<'pr>(&mut self, arguments: Option<ArgumentsNode<'pr>>, block_pass: Option<Node<'pr>>) {
        // node.arguments (the block_pass, when there is one, comes last)
        let mut args: Vec<Node<'pr>> = arguments
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = block_pass {
            args.push(b);
        }

        // args = args[0...-1] + last_arg.children if last_arg&.hash_type? && !last_arg&.braces?
        if let Some(hash) = args.last().and_then(|a| a.as_keyword_hash_node()) {
            args.pop();
            args.extend(hash.elements().iter());
        }

        self.mixin.check_line_breaks(&args, self.ignore_last);
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    /// `on_send` / `on_csend`.
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // return if node.method?(:[]=)
        if node.name().as_slice() != b"[]=" {
            let block_pass = node
                .block()
                .filter(|b| b.as_block_argument_node().is_some());
            self.check(node.arguments(), block_pass);
        }
        ruby_prism::visit_call_node(self, node);
    }

    /// `on_send` for the `(send recv :[] ...)` of `recv[...] op= value`.
    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        self.check(node.arguments(), node.block().map(|b| b.as_node()));
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    /// `on_send` for the `(send recv :[] ...)` of `recv[...] ||= value`.
    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        self.check(node.arguments(), node.block().map(|b| b.as_node()));
        ruby_prism::visit_index_or_write_node(self, node);
    }

    /// `on_send` for the `(send recv :[] ...)` of `recv[...] &&= value`.
    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        self.check(node.arguments(), node.block().map(|b| b.as_node()));
        ruby_prism::visit_index_and_write_node(self, node);
    }
}
