//! `Lint/LambdaWithoutLiteralBlock`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send` (not `csend`)
//! named `lambda`, with any receiver. It skips the send when its parent is a
//! `block` node, when it has no arguments, and when it is
//! `(send nil? :lambda (block_pass (sym _)))`; otherwise it flags the whole
//! send and replaces it with the first argument's source minus a leading
//! `&`. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode named `lambda` without `&.`. Its range is
//!   Parser's (no literal block, `&blk` included): `util::send_range`.
//! * Parser's arguments are Prism's arguments, then a block-pass (a
//!   BlockArgumentNode in `block`), so `lambda(&pr)` has a first argument.
//!   An argument's source is its Prism location (`&pr`, `*a`, a bare
//!   `a: 1` KeywordHashNode as Parser's `hash`, `(x)` as `begin`).
//! * `node.parent&.block_type?` holds in two places, both only for a plain
//!   `block` (`numblock`/`itblock` are other types, `util::block_kind`):
//!   - the send is the block's call: the CallNode's own BlockNode
//!     (`lambda { }`);
//!   - the send is the block's whole body: a BlockNode (of any call,
//!     `super` or `yield` included) or a LambdaNode (`-> { }`, Parser's
//!     `(block (lambda) ...)`) whose body is a StatementsNode of exactly
//!     this one CallNode (`foo { lambda(&pr) }`, upstream's quirk). Several
//!     statements are a `begin`, a `rescue`/`ensure` body (BeginNode) a
//!     `rescue`/`ensure` node, and parentheses a `begin`: none is a `block`.
//!
//!   Prism always finds `_1`/`it` parameters; Parser only emits
//!   `numblock` from target Ruby 2.7 and `itblock` from 3.4.
//!   So `lambda(x) { _1 }` (a `numblock` parent) is flagged and corrected
//!   to `x { _1 }`, as upstream does.
//! * `(block_pass (sym _))` = no receiver, no arguments and a
//!   BlockArgumentNode whose expression is a SymbolNode (`:"a#{b}"` is an
//!   InterpolatedSymbolNode, Parser's `dsym`).

use super::nodes::Kind;
use super::util::{BlockKind, block_kind, literal_block, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, LambdaNode, Node};

pub const COP_NAME: &str = "Lint/LambdaWithoutLiteralBlock";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&LambdaWithoutLiteralBlock),
    notes: "Verified: spec corpus, 5 real repos (own and default config), \
            -a/-A autocorrect on rails/mastodon/discourse and the spec corpus. \
            No options.",
};

const MSG: &str =
    "lambda without a literal block is deprecated; use the proc without lambda instead.";

pub struct LambdaWithoutLiteralBlock;

pub struct Cfg {
    /// Parser emits `numblock` from target Ruby 2.7 and `itblock` from 3.4;
    /// below that, `_1`/`it` blocks are plain `block`s.
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for LambdaWithoutLiteralBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            src: &file.source.raw,
            source: file.source,
            block_bodies: vec![],
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::BlockNode, Kind::LambdaNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                w.on_send(&node);
            } else if let Some(node) = node.as_block_node() {
                w.on_block(&node);
            } else if let Some(node) = node.as_lambda_node() {
                w.on_lambda(&node);
            }
        }
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    src: &'a [u8],
    source: &'a crate::source::SourceFile,
    /// Locations of calls that are a plain block's whole body.
    block_bodies: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn loc(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

impl Walker<'_> {
    /// Whether Parser builds a plain `block` for this flavour of Prism block.
    fn plain(&self, kind: BlockKind) -> bool {
        match kind {
            BlockKind::Block => true,
            BlockKind::Numblock => !self.cfg.numblock,
            BlockKind::Itblock => !self.cfg.itblock,
        }
    }

    /// Records the body of a plain `block` when it is a single call.
    fn note_body(&mut self, kind: BlockKind, body: Option<Node<'_>>) {
        if !self.plain(kind) {
            return;
        }
        let Some(stmts) = body.as_ref().and_then(|b| b.as_statements_node()) else {
            return;
        };
        let body = stmts.body();
        if body.len() != 1 {
            return;
        }
        if let Some(only) = body.iter().next().filter(|n| n.as_call_node().is_some()) {
            self.block_bodies.push(loc(&only));
        }
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"lambda" || call.is_safe_navigation() {
            return;
        }
        if literal_block(call).is_some_and(|b| self.plain(block_kind(&b))) {
            return;
        }
        let l = call.location();
        let here = (l.start() as usize, l.end() as usize);
        if self.block_bodies.contains(&here) {
            return;
        }
        let block_arg = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some());
        let first = call
            .arguments()
            .and_then(|a| a.arguments().iter().next())
            .or_else(|| {
                call.block()
                    .filter(|b| b.as_block_argument_node().is_some())
            });
        let Some(first) = first else {
            return;
        };
        let symbol_proc = call.receiver().is_none()
            && call.arguments().is_none()
            && block_arg
                .as_ref()
                .and_then(|b| b.as_block_argument_node())
                .and_then(|b| b.expression())
                .is_some_and(|e| e.as_symbol_node().is_some());
        if symbol_proc {
            return;
        }
        let (b, e) = send_range(call);
        let (fb, fe) = loc(&first);
        // The argument's text as Parser's buffer holds it (UTF-8, LF), like
        // the unchanged parts of the corrected file.
        let fb = if self.src.get(fb) == Some(&b'&') {
            fb + 1
        } else {
            fb
        };
        let mut replacement = Vec::new();
        self.source.buffer_bytes(fb, fe.max(fb), &mut replacement);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            b,
            e,
            Some(vec![Edit {
                begin: b,
                end: e,
                replacement,
                replacement_json: None,
            }]),
        ));
    }
}

impl Walker<'_> {
    fn on_block(&mut self, node: &BlockNode<'_>) {
        self.note_body(block_kind(node), node.body());
    }

    fn on_lambda(&mut self, node: &LambdaNode<'_>) {
        let kind = match node.parameters() {
            Some(p) if p.as_numbered_parameters_node().is_some() => BlockKind::Numblock,
            Some(p) if p.as_it_parameters_node().is_some() => BlockKind::Itblock,
            _ => BlockKind::Block,
        };
        self.note_body(kind, node.body());
    }
}
