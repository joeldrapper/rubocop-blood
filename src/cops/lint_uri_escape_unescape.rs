//! `Lint/UriEscapeUnescape`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(send (const ${nil? cbase} :URI)
//! ${:escape :encode :unescape :decode} ...)` in `on_send` only (no `&.`),
//! and flags the whole `send` with a message naming the method (prefixed
//! with `::` when the receiver is `::URI`) and its three replacements. No
//! autocorrect. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode without `&.`; the dot may be `::`
//!   (`URI::escape(x)`). The offense is the Parser `send`, so a literal
//!   block is left out (`util::send_range`) and a `&blk` is kept.
//! * The `send` Parser builds as the target of `op_asgn`/`or_asgn`/
//!   `and_asgn` (`URI.encode ||= x`) is Prism's CallOperatorWriteNode/
//!   CallOrWriteNode/CallAndWriteNode with that read name; its range runs
//!   from the receiver to the selector. Multiple-assignment targets are
//!   `encode=` in both ASTs, so they never match.
//! * `(const nil? :URI)` = a ConstantReadNode `URI`; `(const cbase :URI)` =
//!   a ConstantPathNode `::URI` without a parent (`Foo::URI` does not match).

use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Lint/UriEscapeUnescape";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UriEscapeUnescape),
    notes: "0 diffs: spec corpus (9), edge cases (op-asgn targets, ::URI, URI::, &., blocks, Foo::URI), \
            10 real-repo dirs own/default config (0 offenses); no config options, no autocorrect",
};

const ESCAPE_REPLACEMENTS: &str =
    "`CGI.escape`, `URI.encode_www_form` or `URI.encode_www_form_component`";
const UNESCAPE_REPLACEMENTS: &str =
    "`CGI.unescape`, `URI.decode_www_form` or `URI.decode_www_form_component`";

pub struct UriEscapeUnescape;

impl super::NativeCop for UriEscapeUnescape {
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

pub struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        use super::nodes::Kind;
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// `(const ${nil? cbase} :URI)`: `Some(top_level)` when it matches.
fn uri_receiver(receiver: &Node<'_>) -> Option<bool> {
    if let Some(c) = receiver.as_constant_read_node() {
        return (c.name().as_slice() == b"URI").then_some(false);
    }
    let p = receiver.as_constant_path_node()?;
    (p.parent().is_none() && p.name().is_some_and(|n| n.as_slice() == b"URI")).then_some(true)
}

impl Walker {
    /// One Parser `send` spanning `begin..end`.
    fn check(
        &mut self,
        receiver: Option<Node<'_>>,
        name: &[u8],
        safe_navigation: bool,
        begin: usize,
        end: usize,
    ) {
        if safe_navigation {
            return;
        }
        let replacements = match name {
            b"escape" | b"encode" => ESCAPE_REPLACEMENTS,
            b"unescape" | b"decode" => UNESCAPE_REPLACEMENTS,
            _ => return,
        };
        let Some(top_level) = receiver.as_ref().and_then(uri_receiver) else {
            return;
        };
        let double_colon = if top_level { "::" } else { "" };
        let message = format!(
            "`{double_colon}URI.{}` method is obsolete and should not be used. \
             Instead, use {replacements} depending on your specific use case.",
            String::from_utf8_lossy(name)
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            end,
            None,
        ));
    }

    /// The `send` target of an operator/`||=`/`&&=` assignment.
    fn check_write(
        &mut self,
        receiver: Option<Node<'_>>,
        selector: Option<Location<'_>>,
        name: &[u8],
        safe_navigation: bool,
    ) {
        let (Some(r), Some(sel)) = (&receiver, &selector) else {
            return;
        };
        let begin = r.location().start() as usize;
        let end = sel.end() as usize;
        self.check(receiver, name, safe_navigation, begin, end);
    }
}

impl Walker {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            let (begin, end) = send_range(&node);
            self.check(
                node.receiver(),
                node.name().as_slice(),
                node.is_safe_navigation(),
                begin,
                end,
            );
        } else if let Some(node) = node.as_call_operator_write_node() {
            self.check_write(
                node.receiver(),
                node.message_loc(),
                node.read_name().as_slice(),
                node.is_safe_navigation(),
            );
        } else if let Some(node) = node.as_call_or_write_node() {
            self.check_write(
                node.receiver(),
                node.message_loc(),
                node.read_name().as_slice(),
                node.is_safe_navigation(),
            );
        } else if let Some(node) = node.as_call_and_write_node() {
            self.check_write(
                node.receiver(),
                node.message_loc(),
                node.read_name().as_slice(),
                node.is_safe_navigation(),
            );
        }
    }
}
