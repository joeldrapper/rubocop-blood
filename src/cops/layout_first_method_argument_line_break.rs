//! `Layout/FirstMethodArgumentLineBreak`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `check_method_line_break` from the
//! `FirstElementLineBreak` mixin ([`super::mixins::first_element_line_break`])
//! on the arguments of every `send`/`csend`/`super` whose method name is not
//! in `AllowedMethods`, with `ignore_last:` set by
//! `AllowMultilineFinalElement`. A last argument that is a hash without
//! braces (keyword arguments) is replaced by its pairs.
//!
//! Parser's `send`/`csend` nodes are Prism's `CallNode`s (but the `=~` of a
//! `match_with_lvasgn`, Prism's `MatchWriteNode`), the `(send recv :[]
//! args...)` inside an index operator-assignment (`a[i] += 1`, `||=`, `&&=`:
//! Prism's `Index*WriteNode`s) and the `(send recv :[]= args...)` of an
//! index target in `masgn`/`rescue`/`for` (Prism's `IndexTargetNode`).
//! Parser's `super` is Prism's `SuperNode` (`zsuper`, Prism's
//! `ForwardingSuperNode`, is not hooked). Parser's argument list ends with
//! the `block_pass` (`&blk`), which Prism keeps as the node's `block` when it
//! is a `BlockArgumentNode`; so a braceless hash followed by `&blk` is not
//! the last argument and is not split. A braceless hash is Prism's
//! `KeywordHashNode`; its Parser children (`pair`, `kwsplat`,
//! `forwarded_kwrestarg`) are its elements.

use super::mixins::allowed_methods::AllowedMethods;
use super::mixins::first_element_line_break::{FirstElementLineBreak, spans};
use super::nodes::Kind;
use crate::offense::Offense;
use ruby_prism::{
    ArgumentsNode, CallNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode,
    IndexTargetNode, Node, SuperNode,
};

pub const COP_NAME: &str = "Layout/FirstMethodArgumentLineBreak";

const MSG: &str =
    "Add a line break before the first argument of a multi-line method argument list.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FirstMethodArgumentLineBreak),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (7), 5 repos with AllowMultilineFinalElement false/true and AllowedMethods/IgnoredMethods (970/469/925), edge cases (&., super/super(...), kwargs, kwsplat, &blk, anonymous/forwarded args, heredocs, no parens, comments, index op-assign/targets, match_with_lvasgn, CRLF, BOM, multibyte, tabs)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FirstMethodArgumentLineBreak;

struct Settings {
    /// `ignore_last_element?`: `!!cop_config['AllowMultilineFinalElement']`.
    ignore_last: bool,
    /// `AllowedMethods` (with the deprecated `IgnoredMethods`/`ExcludedMethods`).
    allowed: AllowedMethods,
}

impl super::NativeCop for FirstMethodArgumentLineBreak {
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
            allowed: AllowedMethods::from_config(cop_config)?,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            mixin: FirstElementLineBreak::new(COP_NAME, MSG, file.source),
            cfg: self,
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::SuperNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            let node = nodes.node(id);
            // `match_with_lvasgn` is not a `send`: only its children are
            // visited.
            if let Some(n) = node.as_call_node() {
                if nodes
                    .parent(id)
                    .is_some_and(|p| nodes.kind(p) == Kind::MatchWriteNode)
                {
                    continue;
                }
                v.visit_call_node(&n);
            } else if let Some(n) = node.as_super_node() {
                v.visit_super_node(&n);
            } else if let Some(n) = node.as_index_operator_write_node() {
                v.visit_index_operator_write_node(&n);
            } else if let Some(n) = node.as_index_or_write_node() {
                v.visit_index_or_write_node(&n);
            } else if let Some(n) = node.as_index_and_write_node() {
                v.visit_index_and_write_node(&n);
            } else if let Some(n) = node.as_index_target_node() {
                v.visit_index_target_node(&n);
            }
        }
        v.mixin.into_offenses()
    }
}

struct Checker<'a> {
    mixin: FirstElementLineBreak<'a>,
    cfg: &'a Settings,
}

impl Checker<'_> {
    /// `on_send` for the call starting at byte `start` named `name`, once
    /// `node.arguments` is known.
    fn on_send<'pr>(
        &mut self,
        start: usize,
        name: &[u8],
        arguments: Option<ArgumentsNode<'pr>>,
        block_pass: Option<Node<'pr>>,
    ) {
        // return if allowed_method?(node.method_name)
        if self
            .cfg
            .allowed
            .allowed_method(&String::from_utf8_lossy(name))
        {
            return;
        }

        // args = node.arguments.dup (the block_pass, when there is one, comes last)
        let mut args: Vec<Node<'pr>> = arguments
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        args.extend(block_pass);

        // args.concat(args.pop.children) if last_arg&.hash_type? && !last_arg&.braces?
        if let Some(hash) = args.last().and_then(|a| a.as_keyword_hash_node()) {
            args.pop();
            args.extend(hash.elements().iter());
        }

        // check_method_line_break(node, args, ignore_last: ignore_last_element?)
        self.mixin
            .check_method_line_break(start, &spans(&args), self.cfg.ignore_last);
    }
}

impl<'pr> Checker<'_> {
    /// `on_send` / `on_csend`.
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let block_pass = node
            .block()
            .filter(|b| b.as_block_argument_node().is_some());
        self.on_send(
            node.location().start() as usize,
            node.name().as_slice(),
            node.arguments(),
            block_pass,
        );
    }

    /// `on_super`.
    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let block_pass = node
            .block()
            .filter(|b| b.as_block_argument_node().is_some());
        self.on_send(
            node.location().start() as usize,
            b"super",
            node.arguments(),
            block_pass,
        );
    }

    /// `on_send` for the `(send recv :[] ...)` of `recv[...] op= value`.
    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        self.on_send(
            node.location().start() as usize,
            b"[]",
            node.arguments(),
            node.block().map(|b| b.as_node()),
        );
    }

    /// `on_send` for the `(send recv :[] ...)` of `recv[...] ||= value`.
    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        self.on_send(
            node.location().start() as usize,
            b"[]",
            node.arguments(),
            node.block().map(|b| b.as_node()),
        );
    }

    /// `on_send` for the `(send recv :[] ...)` of `recv[...] &&= value`.
    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        self.on_send(
            node.location().start() as usize,
            b"[]",
            node.arguments(),
            node.block().map(|b| b.as_node()),
        );
    }

    /// `on_send` for the `(send recv :[]= ...)` of an index target.
    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        self.on_send(
            node.location().start() as usize,
            b"[]=",
            node.arguments(),
            node.block().map(|b| b.as_node()),
        );
    }
}
