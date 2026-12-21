//! `Lint/UriRegexp`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has only `on_send` (no `on_csend`), restricted
//! to `regexp`: when the receiver is `(const {cbase nil?} :URI)` it flags the
//! selector and replaces the whole `send` with
//! `<receiver source>::<PARSER>.make_regexp(<first argument source>)`, where
//! `PARSER` is `RFC2396_PARSER` from target Ruby 3.4 and `DEFAULT_PARSER`
//! below. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode named `regexp` that is not `&.`
//!   (`URI.regexp` and `URI::regexp` alike). Its source is
//!   `util::send_range` (no literal block, a block-pass included).
//! * Parser also has a `send` inside operator assignments: `URI.regexp += 1`,
//!   `||=`, `&&=` are `(op-asgn (send (const nil :URI) :regexp) ...)`, so
//!   upstream's `on_send` sees `URI.regexp` there. In Prism these are
//!   CallOperatorWriteNode / CallOrWriteNode / CallAndWriteNode with
//!   `read_name` `regexp`; the send spans the receiver through the message,
//!   with no arguments. Multiple-assignment targets are `regexp=` sends and
//!   never match.
//! * `uri_constant?` = `util::is_global_const(recv, [URI])` (a
//!   ConstantReadNode, or a ConstantPathNode without a parent).
//! * `first_argument` = the first Prism argument, or else the block-pass
//!   (BlockArgumentNode in `block`), which Parser counts as an argument.

use super::util::{is_global_const, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node};

pub const COP_NAME: &str = "Lint/UriRegexp";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UriRegexp),
    notes: "spec corpus, 5 repos (own and default config), TargetRubyVersion 3.3/3.4, -a/-A autocorrect",
};

pub struct UriRegexp;

pub struct Cfg {
    parser: &'static str,
}

impl super::NativeCop for UriRegexp {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let parser = if config.target_ruby_version() >= 3.4 {
            "RFC2396_PARSER"
        } else {
            "DEFAULT_PARSER"
        };
        Ok(Box::new(Cfg { parser }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            parser: self.parser,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::CallNode,
            super::nodes::Kind::CallOperatorWriteNode,
            super::nodes::Kind::CallOrWriteNode,
            super::nodes::Kind::CallAndWriteNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    parser: &'static str,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    /// `on_send` for a send `begin..end` with receiver `recv`, selector
    /// `selector` and first argument `arg`.
    fn on_send(
        &mut self,
        recv: Option<Node<'_>>,
        selector: Location<'_>,
        arg: Option<Node<'_>>,
        (begin, end): (usize, usize),
    ) {
        let Some(recv) = recv else { return };
        if !is_global_const(&recv, &[b"URI"]) {
            return;
        }
        let src = self.file.source;
        let text = |l: Location<'_>| src.text(l.start() as usize, l.end() as usize).into_owned();
        let argument = arg.map_or(String::new(), |a| format!("({})", text(a.location())));
        let preferred = format!(
            "{}::{}.make_regexp{}",
            text(recv.location()),
            self.parser,
            argument
        );
        let current = src.text(begin, end);
        let message =
            format!("`{current}` is obsolete and should not be used. Instead, use `{preferred}`.");
        let (sb, se) = (selector.start() as usize, selector.end() as usize);
        if self.offenses.iter().any(|o| o.begin == sb && o.end == se) {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            sb,
            se,
            Some(vec![Edit {
                begin,
                end,
                replacement: preferred.into_bytes(),
                replacement_json: None,
            }]),
        ));
    }

    /// The Parser `send` of an operator assignment's target.
    fn on_write_target(
        &mut self,
        recv: Option<Node<'_>>,
        safe_nav: bool,
        read_name: &[u8],
        message: Option<Location<'_>>,
    ) {
        if safe_nav || read_name != b"regexp" {
            return;
        }
        let (Some(r), Some(m)) = (recv.as_ref(), message) else {
            return;
        };
        let range = (r.location().start() as usize, m.end() as usize);
        self.on_send(recv, m, None, range);
    }
}

fn first_argument<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    call.arguments()
        .and_then(|a| a.arguments().iter().next())
        .or_else(|| {
            call.block()
                .filter(|b| b.as_block_argument_node().is_some())
        })
}

impl Walker<'_, '_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            let node = &node;
            if node.name().as_slice() == b"regexp"
                && !node.is_safe_navigation()
                && let Some(selector) = node.message_loc()
            {
                self.on_send(
                    node.receiver(),
                    selector,
                    first_argument(node),
                    send_range(node),
                );
            }
        } else if let Some(node) = node.as_call_operator_write_node() {
            let node = &node;
            self.on_write_target(
                node.receiver(),
                node.is_safe_navigation(),
                node.read_name().as_slice(),
                node.message_loc(),
            );
        } else if let Some(node) = node.as_call_or_write_node() {
            let node = &node;
            self.on_write_target(
                node.receiver(),
                node.is_safe_navigation(),
                node.read_name().as_slice(),
                node.message_loc(),
            );
        } else if let Some(node) = node.as_call_and_write_node() {
            let node = &node;
            self.on_write_target(
                node.receiver(),
                node.is_safe_navigation(),
                node.read_name().as_slice(),
                node.message_loc(),
            );
        }
    }
}
