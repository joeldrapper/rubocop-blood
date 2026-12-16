//! `Style/SelectByKind`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), in `on_send`/`on_csend` for
//! `select`/`filter`/`find_all`/`reject` with a literal block:
//!
//! * the block body is a single `lvar.is_a?(x)` / `lvar.kind_of?(x)` (a
//!   `send`, exactly one Parser argument, which may be a splat, keyword hash
//!   or block pass), or its negation with `!`/`not`/`.!`;
//! * the block is a `block` with exactly one plain argument (`|x|`, also
//!   `|x,|`), a `numblock` using only `_1` (Ruby >= 2.7), or an `itblock`
//!   (Ruby >= 3.4), and the lvar is that argument;
//! * the receiver is not a hash literal, `Hash.new(...)`/`Hash[...]` (on any
//!   `Hash` constant), `Hash.new { ... }` (a plain `block` only), any
//!   `to_h`/`to_hash` call without a literal block, or `ENV`/`::ENV`.
//!
//! The offense covers the whole block; the correction replaces the selector
//! through the block's end with `grep(arg)`/`grep_v(arg)`.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

use super::util::{BlockKind, block_kind, is_global_const};

pub const COP_NAME: &str = "Style/SelectByKind";

pub const COP: super::Cop = super::Cop {
    native: Some(&SelectByKind),
    status: super::Status::Verified,
    notes: "0 diffs: copdiff specs+default+src (118), difftest repos and rubocop specs (84), -a/-A repos and mini spec corpus; edge file (|x,|, shadow/rest args, `!`/`not`/`.!`, `&.`, numblock/itblock, Hash/ENV receivers, heredoc, CRLF, multibyte, iso-8859-1) at Ruby 2.6/2.7/3.3/3.4, parser_prism, parser_whitequark, AutoCorrect false; correction text via buffer_bytes",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SelectByKind;

struct Configured {
    ruby: f64,
    /// `Config#it_block`: `it` blocks are `itblock`s.
    itblock: bool,
}

impl super::NativeCop for SelectByKind {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            ruby: config.target_ruby_version(),
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            ruby: self.ruby,
            itblock: self.itblock,
            source: file.source,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    ruby: f64,
    itblock: bool,
    source: &'a crate::source::SourceFile,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

const SELECT_METHODS: &[&[u8]] = &[b"select", b"filter", b"find_all"];

/// Parser's flavour of a Prism block for the target Ruby: `_1` and `it`
/// are plain identifiers to older parsers (`it` also to parser_whitequark;
/// `itblock` is `Config#it_block`).
fn parser_block_kind(block: &BlockNode<'_>, ruby: f64, itblock: bool) -> BlockKind {
    match block_kind(block) {
        BlockKind::Numblock if ruby >= 2.7 => BlockKind::Numblock,
        BlockKind::Itblock if itblock => BlockKind::Itblock,
        _ => BlockKind::Block,
    }
}

/// A Parser `send` (not `csend`) without a literal block, named `name`,
/// whose Parser argument count is `nargs`.
fn plain_send<'pr>(node: &Node<'pr>, name: &[u8], nargs: usize) -> Option<CallNode<'pr>> {
    let c = node.as_call_node()?;
    if c.is_safe_navigation() || c.name().as_slice() != name || c.message_loc().is_none() {
        return None;
    }
    let block_pass = match c.block() {
        None => 0,
        Some(b) if b.as_block_argument_node().is_some() => 1,
        Some(_) => return None,
    };
    let args = c.arguments().map_or(0, |a| a.arguments().iter().count());
    (args + block_pass == nargs).then_some(c)
}

/// `(send (lvar _) {:is_a? :kind_of?} _)`: the receiver and the argument's
/// source range.
fn class_check<'pr>(node: &Node<'pr>) -> Option<(Node<'pr>, (usize, usize))> {
    let c = plain_send(node, b"is_a?", 1).or_else(|| plain_send(node, b"kind_of?", 1))?;
    let recv = c.receiver()?;
    let arg = match c.arguments().and_then(|a| a.arguments().iter().next()) {
        Some(a) => a,
        None => c.block()?,
    };
    let l = arg.location();
    Some((recv, (l.start() as usize, l.end() as usize)))
}

impl Checker<'_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name().as_slice();
        let select = SELECT_METHODS.contains(&name);
        if !select && name != b"reject" {
            return;
        }
        let Some(sel) = node.message_loc() else {
            return;
        };
        let Some(block) = node.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        if node.receiver().is_some_and(|r| self.receiver_allowed(&r)) {
            return;
        }
        let Some((negated, arg)) = self.extract(&block) else {
            return;
        };
        let replacement = if select == negated { "grep_v" } else { "grep" };
        let begin = node.location().start() as usize;
        let end = node.location().end() as usize;
        let message = format!(
            "Prefer `{replacement}` to `{}` with a kind check.",
            String::from_utf8_lossy(name)
        );
        let mut text = format!("{replacement}(").into_bytes();
        self.source.buffer_bytes(arg.0, arg.1, &mut text);
        text.push(b')');
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin: sel.start() as usize,
                end,
                replacement: text,
                replacement_json: None,
            }]),
        ));
    }

    /// `receiver_allowed?`: `hash_type? || creates_hash? || env_const?`.
    fn receiver_allowed(&self, node: &Node<'_>) -> bool {
        if node.as_hash_node().is_some() || is_global_const(node, &[b"ENV"]) {
            return true;
        }
        let Some(c) = node.as_call_node() else {
            return false;
        };
        let name = c.name().as_slice();
        let hash_recv = || c.receiver().is_some_and(|r| is_hash_const(&r));
        match c.block().and_then(|b| b.as_block_node()) {
            // `(block (call (const _ :Hash) :new ...) ...)`
            Some(b) => {
                parser_block_kind(&b, self.ruby, self.itblock) == BlockKind::Block
                    && name == b"new"
                    && hash_recv()
            }
            // `(call (const _ :Hash) {:new :[]} ...)`, `(call _ {:to_h :to_hash} ...)`
            None => {
                ((name == b"new" || name == b"[]") && hash_recv())
                    || name == b"to_h"
                    || name == b"to_hash"
            }
        }
    }

    /// `extract_send_node`: whether the check is negated, and the class
    /// argument's range.
    fn extract(&self, block: &BlockNode<'_>) -> Option<(bool, (usize, usize))> {
        let stmts = block.body()?.as_statements_node()?;
        let mut list = stmts.body().iter();
        let body = list.next()?;
        if list.next().is_some() {
            return None;
        }
        let (negated, (recv, arg)) = match class_check(&body) {
            Some(x) => (false, x),
            None => {
                let not = plain_send(&body, b"!", 0)?;
                (true, class_check(&not.receiver()?)?)
            }
        };
        let ok = match parser_block_kind(block, self.ruby, self.itblock) {
            BlockKind::Numblock => {
                let max = block.parameters()?.as_numbered_parameters_node()?.maximum();
                max == 1
                    && recv
                        .as_local_variable_read_node()
                        .is_some_and(|l| l.name().as_slice() == b"_1")
            }
            BlockKind::Itblock => recv.as_it_local_variable_read_node().is_some(),
            BlockKind::Block => {
                let arg_name = single_arg(block)?;
                recv.as_local_variable_read_node()
                    .is_some_and(|l| l.name().as_slice() == arg_name)
            }
        };
        ok.then_some((negated, arg))
    }
}

/// `(const _ :Hash)`.
fn is_hash_const(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return c.name().as_slice() == b"Hash";
    }
    if let Some(p) = node.as_constant_path_node() {
        return p.name().is_some_and(|n| n.as_slice() == b"Hash");
    }
    false
}

/// `(args (arg $_))`: the block's only argument, a plain required one
/// (`|x|` or `|x,|`).
fn single_arg<'pr>(block: &BlockNode<'pr>) -> Option<&'pr [u8]> {
    let bp = block.parameters()?.as_block_parameters_node()?;
    if bp.locals().iter().next().is_some() {
        return None;
    }
    let p = bp.parameters()?;
    if p.optionals().iter().next().is_some()
        || p.posts().iter().next().is_some()
        || p.keywords().iter().next().is_some()
        || p.keyword_rest().is_some()
        || p.block().is_some()
        || p.rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
    {
        return None;
    }
    let mut req = p.requireds().iter();
    let first = req.next()?;
    if req.next().is_some() {
        return None;
    }
    Some(first.as_required_parameter_node()?.name().as_slice())
}
