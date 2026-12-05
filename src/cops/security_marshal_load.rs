//! `Security/MarshalLoad`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (no `csend` alias):
//!
//! ```text
//! (send (const {nil? cbase} :Marshal) ${:load :restore}
//!   !(send (const {nil? cbase} :Marshal) :dump ...) _?)
//! ```
//!
//! and reports the selector with `Avoid using `Marshal.<method>`.`. There is
//! no configuration and no autocorrect.
//!
//! Parser shapes over Prism:
//!
//! * The only Parser `send` that can have the name `load`/`restore` and a
//!   `Marshal` receiver is a non-safe-navigation `CallNode` (`.` or `::`); a
//!   literal block does not matter (Parser's `block` wraps the `send`, and
//!   `on_send` still sees it). Op-assigns and multiple-assignment targets
//!   give argument-less or `=`-suffixed sends, which never match.
//! * The receiver is a `ConstantReadNode` or a parentless `ConstantPathNode`.
//! * Arguments are Parser's: Prism's arguments plus a `&blk` block argument.
//!   The `!(...)` consumes exactly one child and `_?` at most one more, so
//!   the send needs one or two arguments.
//! * The negated first argument is a Parser `send`: a non-safe-navigation
//!   `CallNode` named `dump` on a global `Marshal`, without a literal block
//!   (with one it is a Parser `block`, so the negation holds). A
//!   parenthesized `(Marshal.dump(x))` is a `begin`, so it is reported too.

use super::util::{is_global_const, literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Security/MarshalLoad";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MarshalLoad),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest --only; no config/autocorrect; fixtures (TargetRubyVersion 2.6/3.4) for ::Marshal, Marshal::load, csend, 0/1/2/3 args, splat/kwsplat/kwargs, &blk, anonymous/... forwarding, literal/_1/it blocks, Marshal.dump guard incl. ::/csend/parenthesized/block/numblock/itblock/extra args, Foo::Marshal, op-assign/masgn targets, heredoc/xstr/dstr/%w, disable directive, CRLF, iso-8859-1",
};

pub struct MarshalLoad;

struct Cfg;

impl super::NativeCop for MarshalLoad {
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
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// `(send (const {nil? cbase} :Marshal) :name ...)` as a Parser `send`.
fn marshal_send(call: &CallNode<'_>, names: &[&[u8]]) -> bool {
    !call.is_safe_navigation()
        && names.contains(&call.name().as_slice())
        && call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"Marshal"]))
}

/// Parser's arguments of the `send`: Prism's plus a `&blk`.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut out: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    out.extend(
        call.block()
            .filter(|b| b.as_block_argument_node().is_some()),
    );
    out
}

/// The first argument is the Parser `send` `Marshal.dump(...)`.
fn is_marshal_dump(node: &Node<'_>) -> bool {
    node.as_call_node()
        .is_some_and(|c| literal_block(&c).is_none() && marshal_send(&c, &[b"dump"]))
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if marshal_send(node, &[b"load", b"restore"]) {
            let args = parser_args(node);
            if matches!(args.len(), 1 | 2)
                && !is_marshal_dump(&args[0])
                && let Some(sel) = node.message_loc()
            {
                let msg = format!(
                    "Avoid using `Marshal.{}`.",
                    String::from_utf8_lossy(node.name().as_slice())
                );
                self.offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    msg,
                    sel.start() as usize,
                    sel.end() as usize,
                    None,
                ));
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}
