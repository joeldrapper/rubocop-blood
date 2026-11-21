//! `Lint/IdentityComparison`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a Parser `send` of `==`/`!=` whose
//! receiver and only argument are both `(send _ :object_id)`, and replaces
//! the send with `<bang><lhs receiver>.equal?(<rhs receiver>)`. Its corrector
//! block does `return unless receiver && argument`, a non-local return out of
//! `on_send` from inside `add_offense`, so when either `object_id` has no
//! receiver no offense is recorded at all, unless a directive disables the
//! range (`add_offense` then never runs the block and records the offense
//! as disabled). Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode without `&.` (`csend` is not handled: there is
//!   no `on_csend`). A call with a literal block is a Parser `block`, so an
//!   `object_id` call with one never matches; the outer `==` send's range
//!   leaves a literal block out (`util::send_range`).
//! * Exactly one Parser argument: Prism's `arguments` holds one node and
//!   there is no `&blk` (a BlockArgumentNode in `block` is a Parser
//!   argument).
//! * `(send _lhs_receiver :object_id)`: a CallNode named `object_id` with no
//!   arguments, no block of either kind and no `&.`; the receiver may be
//!   absent (`_` matches `nil`). A parenthesized operand is a `begin`
//!   (ParenthesesNode) and never matches.
//! * `node.source` of the receivers = their Prism location's bytes.

use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/IdentityComparison";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IdentityComparison),
    notes: "0 diffs: spec corpus, 5 repos own + default config, edge-case stress file \
            (receiverless object_id with and without disable directives, &., blocks, \
            nested, heredocs); difftest -a/-A on rails/mastodon/discourse and -A on specs",
};

pub struct IdentityComparison;

pub struct Cfg;

impl super::NativeCop for IdentityComparison {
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
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'f, 'a> {
    file: &'f super::FileContext<'a>,
    offenses: Vec<Offense>,
}

/// `(send _ :object_id)`: the receiver (`Some(None)` when there is none).
fn object_id_send<'pr>(node: &Node<'pr>) -> Option<Option<Node<'pr>>> {
    let call = node.as_call_node()?;
    if call.name().as_slice() != b"object_id"
        || call.is_safe_navigation()
        || call.arguments().is_some()
        || call.block().is_some()
    {
        return None;
    }
    Some(call.receiver())
}

impl Walker<'_, '_> {
    fn on_send(&mut self, call: &CallNode<'_>) {
        let name = call.name();
        let name = name.as_slice();
        if (name != b"==" && name != b"!=") || call.is_safe_navigation() {
            return;
        }
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(recv) = call.receiver() else {
            return;
        };
        let Some(args) = call.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let Some(arg) = args.iter().next() else {
            return;
        };
        let Some(lhs) = object_id_send(&recv) else {
            return;
        };
        let Some(rhs) = object_id_send(&arg) else {
            return;
        };
        let (begin, end) = send_range(call);
        let (comparison, bang) = if name == b"==" {
            ("==", "")
        } else {
            ("!=", "!")
        };
        let message =
            format!("Use `{bang}equal?` instead of `{comparison}` when comparing `object_id`.");
        let edits = match (lhs, rhs) {
            (Some(l), Some(r)) => {
                // Receiver text as Parser's buffer holds it (UTF-8, LF),
                // like the unchanged parts of the corrected file.
                let src = &self.file.source;
                let l = l.location();
                let r = r.location();
                let mut replacement = bang.as_bytes().to_vec();
                src.buffer_bytes(l.start() as usize, l.end() as usize, &mut replacement);
                replacement.extend_from_slice(b".equal?(");
                src.buffer_bytes(r.start() as usize, r.end() as usize, &mut replacement);
                replacement.push(b')');
                Some(vec![Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                }])
            }
            // The corrector block returns out of `on_send` before the
            // offense is recorded; only a disabled offense (block not run)
            // stays.
            _ if self.file.enabled_lines(COP_NAME, begin, end) => return,
            _ => None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            end,
            edits,
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
