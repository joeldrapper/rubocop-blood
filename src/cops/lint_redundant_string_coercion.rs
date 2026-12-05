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
//! * Under parser_whitequark a spaced sign folds into the numeric literal
//!   below any postfix calls (`- 1.to_s` is `(send (int -1) :to_s)`), where
//!   Prism has a `-@`/`+@` call around `1.to_s`
//!   (`util::signed_numeric_operand`): that operand is the `to_s` call, and
//!   it and its receiver start at the sign.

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

pub struct Cfg {
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for RedundantStringCoercion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            source: file.source,
            whitequark: self.whitequark,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    source: &'a crate::source::SourceFile,
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// `(call _ :to_s)`: a `to_s` call with no Parser arguments and no literal
/// block.
fn to_s_without_args(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"to_s" && call.arguments().is_none() && call.block().is_none()
}

impl Walker<'_> {
    /// `(call _ :to_s)` for the Parser node of `node`, and the start of a
    /// spaced sign folded into its leftmost literal (whitequark).
    fn to_s_call<'pr>(
        &self,
        node: &ruby_prism::Node<'pr>,
    ) -> Option<(CallNode<'pr>, Option<usize>)> {
        let call = node.as_call_node()?;
        if self.whitequark
            && let Some((operand, _)) = super::util::signed_numeric_operand(&call)
        {
            let start = call.location().start() as usize;
            return operand
                .as_call_node()
                .filter(to_s_without_args)
                .map(|c| (c, Some(start)));
        }
        to_s_without_args(&call).then_some((call, None))
    }

    fn register_offense(&mut self, call: &CallNode<'_>, sign: Option<usize>, context: &str) {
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
                let start = sign.unwrap_or(l.start() as usize);
                self.source.buffer_bytes(start, l.end() as usize, &mut out);
                out
            }
            None => b"self".to_vec(),
        };
        let loc = call.location();
        let edit = Edit {
            begin: sign.unwrap_or(loc.start() as usize),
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
        if let Some((call, sign)) = self.to_s_call(&last) {
            self.register_offense(&call, sign, "interpolation");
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
            if let Some((child, sign)) = self.to_s_call(&arg) {
                self.register_offense(&child, sign, &context);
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
