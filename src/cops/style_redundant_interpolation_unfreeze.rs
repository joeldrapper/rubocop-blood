//! `Style/RedundantInterpolationUnfreeze`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) visits every `dstr` that has a `begin`,
//! `ivar`, `cvar` or `gvar` descendant and whose parent is
//! `(send dstr {:+@ :dup})` or `(send (const nil? :String) :new dstr)`,
//! unless a comment lies inside the call but outside the string. The
//! offense is the selector (`String.new` for `new`); the correction removes
//! the call around the string.
//!
//! Parser-vs-Prism mapping:
//!
//! - A `dstr` with interpolation is an InterpolatedStringNode with an
//!   EmbeddedStatementsNode part, or an EmbeddedVariableNode of an
//!   instance, class or global variable (nested InterpolatedStringNodes of
//!   a concatenation searched too). `"#$1"` is an `nth_ref`; `"#$&"` is a
//!   `back_ref` with the Prism engine but a `gvar` with the Parser gem.
//! - The `send`s are CallNodes without `&.`, with no Parser arguments (a
//!   `&blk` counts) for `+@`/`dup` and exactly one for `new`. A literal
//!   block is outside the `send`, so it neither prevents the offense nor is
//!   removed. The `send` Parser builds inside `op_asgn`/`or_asgn`/`and_asgn`
//!   (`"#{a}".dup ||= b`) matches too: Prism's Call*WriteNode with read name
//!   `dup`.
//! - A heredoc's `dstr` range is its opening, in both ASTs.

use super::nodes::Kind;
use super::util::{has_parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Location, Node};

pub const COP_NAME: &str = "Style/RedundantInterpolationUnfreeze";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantInterpolationUnfreeze),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff 304 offenses (spec dirs + default/src repos), difftest 10 repo configs and the 31k-file spec suite (14), autocorrect -a/-A on repos and minicorpus (28); edge file (heredocs, CRLF, multibyte, &., numblock/itblock, op-asgn dup, comments) at TRV 2.7/3.0/3.3/3.4 with parser_whitequark and parser_prism, plus enabled-without---only; `#$&` counts only under whitequark.",
};

const MSG: &str = "Don't unfreeze interpolated strings as they are already unfrozen.";

pub struct RedundantInterpolationUnfreeze;

impl super::NativeCop for RedundantInterpolationUnfreeze {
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

pub struct Cfg {
    /// The AST comes from the Parser gem rather than Prism's translation.
    whitequark: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments: Vec<(usize, usize)> = file
            .parse
            .comments()
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        let mut w = Walker {
            whitequark: self.whitequark,
            len: file.source.raw.len(),
            comments,
            offenses: vec![],
        };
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
    whitequark: bool,
    len: usize,
    comments: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// The byte range of a node.
fn span(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

impl Walker {
    /// A Parser `dstr` that `uninterpolated_string?` and
    /// `uninterpolated_heredoc?` reject.
    fn interpolated_dstr(&self, node: &Node<'_>) -> bool {
        node.as_interpolated_string_node()
            .is_some_and(|d| self.has_interpolation(&d.parts()))
    }

    /// Whether a `dstr`'s parts have a `begin`, `ivar`, `cvar` or `gvar`
    /// descendant.
    fn has_interpolation(&self, parts: &ruby_prism::NodeList<'_>) -> bool {
        parts.iter().any(|part| {
            if part.as_embedded_statements_node().is_some() {
                return true;
            }
            if let Some(v) = part.as_embedded_variable_node() {
                let v = v.variable();
                return v.as_instance_variable_read_node().is_some()
                    || v.as_class_variable_read_node().is_some()
                    || v.as_global_variable_read_node().is_some()
                    || (self.whitequark && v.as_back_reference_read_node().is_some());
            }
            if let Some(d) = part.as_interpolated_string_node() {
                return self.has_interpolation(&d.parts());
            }
            false
        })
    }

    fn check_call(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() {
            return;
        }
        let name = call.name();
        match name.as_slice() {
            b"+@" | b"dup" => {
                let Some(recv) = call.receiver() else {
                    return;
                };
                if has_parser_args(call) || !self.interpolated_dstr(&recv) {
                    return;
                }
                let Some(sel) = call.message_loc() else {
                    return;
                };
                self.report(
                    send_range(call),
                    span(&recv),
                    (sel.start() as usize, sel.end() as usize),
                );
            }
            b"new" => {
                let Some(recv) = call.receiver() else {
                    return;
                };
                if !recv
                    .as_constant_read_node()
                    .is_some_and(|c| c.name().as_slice() == b"String")
                {
                    return;
                }
                if call
                    .block()
                    .is_some_and(|b| b.as_block_argument_node().is_some())
                {
                    return;
                }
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
                if !self.interpolated_dstr(&arg) {
                    return;
                }
                let Some(sel) = call.message_loc() else {
                    return;
                };
                let range = send_range(call);
                self.report(range, span(&arg), (range.0, sel.end() as usize));
            }
            _ => {}
        }
    }

    /// The `send` of `dup` inside an `op_asgn`/`or_asgn`/`and_asgn`: from
    /// the receiver through the selector.
    fn check_write(
        &mut self,
        safe_nav: bool,
        read_name: &[u8],
        receiver: Option<Node<'_>>,
        selector: Option<Location<'_>>,
    ) {
        if safe_nav || read_name != b"dup" {
            return;
        }
        let (Some(recv), Some(sel)) = (receiver, selector) else {
            return;
        };
        if !self.interpolated_dstr(&recv) {
            return;
        }
        let (sb, se) = (sel.start() as usize, sel.end() as usize);
        let string = span(&recv);
        self.report((string.0, se), string, (sb, se));
    }

    /// `comment_outside_string?`, then the offense with its correction.
    fn report(&mut self, call: (usize, usize), string: (usize, usize), range: (usize, usize)) {
        let contains =
            |outer: (usize, usize), inner: (usize, usize)| inner.0 >= outer.0 && inner.1 <= outer.1;
        if self
            .comments
            .iter()
            .any(|&c| contains(call, c) && !contains(string, c))
        {
            return;
        }
        let mut corrector = Corrector::new(self.len);
        if corrector.remove(call.0, string.0).is_err()
            || corrector.remove(string.1, call.1).is_err()
        {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: range.0,
            end: range.1,
            correctable: true,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }
}

impl Walker {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'_>) {
        if let Some(node) = n.as_call_node() {
            self.check_call(&node);
        } else if let Some(node) = n.as_call_operator_write_node() {
            self.check_write(
                node.is_safe_navigation(),
                node.read_name().as_slice(),
                node.receiver(),
                node.message_loc(),
            );
        } else if let Some(node) = n.as_call_or_write_node() {
            self.check_write(
                node.is_safe_navigation(),
                node.read_name().as_slice(),
                node.receiver(),
                node.message_loc(),
            );
        } else if let Some(node) = n.as_call_and_write_node() {
            self.check_write(
                node.is_safe_navigation(),
                node.read_name().as_slice(),
                node.receiver(),
                node.message_loc(),
            );
        }
    }
}
