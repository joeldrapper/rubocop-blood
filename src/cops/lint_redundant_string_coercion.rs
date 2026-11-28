//! `Lint/RedundantStringCoercion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two entry points:
//!
//! * `on_interpolation` (the `Interpolation` mixin: every `begin` child of a
//!   `dstr`/`dsym`/`regexp`/`xstr`): when the interpolation's last child is
//!   `(call _ :to_s)`, it flags the `to_s` selector.
//! * `on_send` for receiverless `print`/`puts`/`warn` (no `on_csend`, which
//!   always has a receiver anyway): every argument that is a `send`/`csend`
//!   of `to_s` without arguments is flagged.
//!
//! The message says `self` for a receiverless `to_s`; the correction replaces
//! the whole `to_s` call with its receiver's source (or `self`).
//!
//! Parser-vs-Prism mapping:
//!
//! * An interpolation's `begin` = Prism's EmbeddedStatementsNode (only found
//!   inside the Interpolated{String,Symbol,RegularExpression,MatchLastLine,
//!   XString}Node parts that are Parser's `dstr`/`dsym`/`regexp`/`xstr`);
//!   its children are the StatementsNode body, `#{}` has none. `#@ivar`
//!   (EmbeddedVariableNode) is no `begin`. A parenthesized last statement is
//!   a ParenthesesNode (Parser `begin`), which never matches.
//! * `send`/`csend` = CallNode (safe navigation included). `(call _ :to_s)`
//!   and `arguments.none?` = no ArgumentsNode and no BlockArgumentNode (a
//!   block-pass is an argument in Parser); a literal block makes Parser's
//!   node a `block`, which is not a `call`, so a CallNode with a BlockNode
//!   never matches either.
//! * `node.loc.selector` = `message_loc`; the replaced node is the CallNode's
//!   location (no literal block there by the above). A heredoc receiver's
//!   location is its opening, as Parser's `expression` is.
//! * `each_child_node(:call)` of a receiverless send = the CallNodes among
//!   Prism's `arguments` (keyword arguments are a `hash`, splats a `splat`,
//!   `&blk` a `block_pass`: none of them a call).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, EmbeddedStatementsNode, Visit};

pub const COP_NAME: &str = "Lint/RedundantStringCoercion";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantStringCoercion),
    notes: "0 diffs: spec corpus; rails, mastodon, discourse, sinatra, rubocop-rspec (own and default config); autocorrect -a/-A on rails, mastodon, discourse and the spec suite (no options)",
};

const MSG_DEFAULT: &str = "Redundant use of `Object#to_s` in ";
const MSG_SELF: &str = "Use `self` instead of `Object#to_s` in ";

pub struct RedundantStringCoercion;

pub struct Cfg;

impl super::NativeCop for RedundantStringCoercion {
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
        let mut w = Walker {
            source: file.source,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    source: &'a crate::source::SourceFile,
    offenses: Vec<Offense>,
}

/// `(call _ :to_s)`: a `to_s` call with no Parser arguments and no literal
/// block.
fn to_s_without_args(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"to_s" && call.arguments().is_none() && call.block().is_none()
}

impl Walker<'_> {
    fn register_offense(&mut self, call: &CallNode<'_>, context: &str) {
        let Some(selector) = call.message_loc() else {
            return;
        };
        let (begin, end) = (selector.start() as usize, selector.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let receiver = call.receiver();
        let template = if receiver.is_some() {
            MSG_DEFAULT
        } else {
            MSG_SELF
        };
        let replacement = match &receiver {
            // `receiver.source`: Parser's buffer (transcoded to UTF-8 except
            // for binary sources, CRLF as LF).
            Some(r) => {
                let l = r.location();
                let mut out = Vec::new();
                self.source
                    .buffer_bytes(l.start() as usize, l.end() as usize, &mut out);
                out
            }
            None => b"self".to_vec(),
        };
        let loc = call.location();
        let edit = Edit {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            replacement,
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("{template}{context}."),
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    fn on_interpolation(&mut self, node: &EmbeddedStatementsNode<'_>) {
        let Some(last) = node.statements().and_then(|s| s.body().iter().last()) else {
            return;
        };
        if let Some(call) = last.as_call_node().filter(to_s_without_args) {
            self.register_offense(&call, "interpolation");
        }
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        if node.receiver().is_some() {
            return;
        }
        let name = node.name();
        let name = name.as_slice();
        if !matches!(name, b"print" | b"puts" | b"warn") {
            return;
        }
        let Some(args) = node.arguments() else {
            return;
        };
        let context = format!("`{}`", String::from_utf8_lossy(name));
        for arg in args.arguments().iter() {
            if let Some(child) = arg.as_call_node().filter(to_s_without_args) {
                self.register_offense(&child, &context);
            }
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_embedded_statements_node(&mut self, node: &EmbeddedStatementsNode<'pr>) {
        self.on_interpolation(node);
        ruby_prism::visit_embedded_statements_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
