//! `Lint/DeprecatedClassMethods`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send` (not `csend`)
//! against
//! `(send (const {cbase nil?} :ENV) {:clone :dup :freeze})`,
//! `(send (const {cbase nil?} {:File :Dir}) :exists? _)`,
//! `(send (const {cbase nil?} :Socket) {:gethostbyaddr :gethostbyname} ...)`,
//! `(send nil? :attr _ boolean)` and `(send nil? :iterator?)`.
//! The offense range is `receiver.begin..selector.end` for the constant
//! receivers, the whole `send` for `attr`, the selector for `iterator?`.
//! The message is `` `<range source>` is deprecated in favor of `<prefer>`. ``.
//! The correction replaces the `send` with `ENV` for `freeze`, the selector
//! with `attr_accessor`/`attr_reader` plus removing `first_arg.end..
//! second_arg.end` for `attr`, the offense range with `prefer` otherwise,
//! and makes no edit for `Socket` (upstream then reports the offense as
//! not correctable: its corrector stays empty).
//! Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode without safe navigation. Its range is
//!   [`send_range`] (Parser keeps a literal block outside the `send`), and
//!   its arguments are [`parser_args`] (a `&blk` is an argument).
//! * The `send` of `recv.meth ||= v` / `&&=` / `op=` (Parser `or_asgn`,
//!   `and_asgn`, `op_asgn` around a zero-argument `send`) = Prism's
//!   CallOrWriteNode, CallAndWriteNode and CallOperatorWriteNode, whose
//!   `read_name` is the method; its range ends at the selector.
//! * `(const {cbase nil?} :X)` = [`is_global_const`]; `boolean` = TrueNode
//!   or FalseNode.

use super::util::{is_global_const, offense, parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Lint/DeprecatedClassMethods";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DeprecatedClassMethods),
    notes: "0 diffs: spec corpus, 10 corpus runs (own/default config), \
            edge cases (::const, &., block-pass, splat, ::-call, Kernel/self \
            receivers, attr booleans, Socket, op-assign, CRLF), \
            difftest -a/-A (rails, mastodon, discourse) and -A specs; \
            no options",
};

pub struct DeprecatedClassMethods;

pub struct Cfg;

impl super::NativeCop for DeprecatedClassMethods {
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
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::CallNode,
            super::nodes::Kind::CallOrWriteNode,
            super::nodes::Kind::CallAndWriteNode,
            super::nodes::Kind::CallOperatorWriteNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker<'f, 'a> {
    file: &'f super::FileContext<'a>,
    offenses: Vec<Offense>,
}

/// A Parser `send`, as the matcher needs it.
struct Send<'pr> {
    receiver: Option<Node<'pr>>,
    name: &'pr [u8],
    selector: Option<Location<'pr>>,
    args: Vec<Node<'pr>>,
    range: (usize, usize),
}

fn edit(begin: usize, end: usize, replacement: &str) -> Edit {
    Edit {
        begin,
        end,
        replacement: replacement.as_bytes().to_vec(),
        replacement_json: None,
    }
}

fn start(n: &Node<'_>) -> usize {
    n.location().start() as usize
}

fn end(n: &Node<'_>) -> usize {
    n.location().end() as usize
}

impl Walker<'_, '_> {
    fn text(&self, begin: usize, end: usize) -> String {
        self.file.source.text(begin, end).into_owned()
    }

    fn on_send(&mut self, send: Send<'_>) {
        let Some(selector) = send.selector else {
            return;
        };
        let (sel_begin, sel_end) = (selector.start() as usize, selector.end() as usize);
        let recv = send.receiver.as_ref();
        let global = |names: &[&[u8]]| recv.is_some_and(|r| is_global_const(r, names));
        let nargs = send.args.len();
        let (prefer_method, socket) = match send.name {
            b"clone" | b"dup" | b"freeze" if nargs == 0 && global(&[b"ENV"]) => (
                if send.name == b"freeze" {
                    None
                } else {
                    Some("to_h")
                },
                false,
            ),
            b"exists?" if nargs == 1 && global(&[b"File", b"Dir"]) => (Some("exist?"), false),
            b"gethostbyaddr" if global(&[b"Socket"]) => (Some("Addrinfo#getnameinfo"), true),
            b"gethostbyname" if global(&[b"Socket"]) => (Some("Addrinfo.getaddrinfo"), true),
            b"attr"
                if recv.is_none()
                    && nargs == 2
                    && (send.args[1].as_true_node().is_some()
                        || send.args[1].as_false_node().is_some()) =>
            {
                (None, false)
            }
            b"iterator?" if recv.is_none() && nargs == 0 => (Some("block_given?"), false),
            _ => return,
        };
        let (begin, stop) = match recv {
            Some(_) => (send.range.0, sel_end),
            None if send.name == b"attr" => send.range,
            None => (sel_begin, sel_end),
        };
        let mut edits = vec![];
        let prefer = if send.name == b"attr" {
            let attr = if send.args[1].as_true_node().is_some() {
                "attr_accessor"
            } else {
                "attr_reader"
            };
            let first = &send.args[0];
            edits.push(edit(sel_begin, sel_end, attr));
            edits.push(edit(end(first), end(&send.args[1]), ""));
            format!("{attr} {}", self.text(start(first), end(first)))
        } else if socket {
            prefer_method.unwrap().to_string()
        } else {
            let prefer = match prefer_method {
                Some(m) => {
                    let r = recv.map(|r| self.text(start(r), end(r)));
                    r.map_or(m.to_string(), |r| format!("{r}.{m}"))
                }
                None => "ENV".to_string(),
            };
            if send.name == b"freeze" {
                edits.push(edit(send.range.0, send.range.1, "ENV"));
            } else {
                edits.push(edit(begin, stop, &prefer));
            }
            prefer
        };
        let message = format!(
            "`{}` is deprecated in favor of `{prefer}`.",
            self.text(begin, stop)
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            stop,
            (!socket).then_some(edits),
        ));
    }
}

impl Walker<'_, '_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            let node = &node;
            if !node.is_safe_navigation() {
                self.on_send(Send {
                    receiver: node.receiver(),
                    name: node.name().as_slice(),
                    selector: node.message_loc(),
                    args: parser_args(node.arguments(), node.block()),
                    range: send_range(node),
                });
            }
        } else if let Some(node) = node.as_call_or_write_node() {
            let node = &node;
            if !node.is_safe_navigation() {
                self.on_send(op_send(
                    node.receiver(),
                    node.read_name().as_slice(),
                    node.message_loc(),
                    node.location().start(),
                ));
            }
        } else if let Some(node) = node.as_call_and_write_node() {
            let node = &node;
            if !node.is_safe_navigation() {
                self.on_send(op_send(
                    node.receiver(),
                    node.read_name().as_slice(),
                    node.message_loc(),
                    node.location().start(),
                ));
            }
        } else if let Some(node) = node.as_call_operator_write_node() {
            let node = &node;
            if !node.is_safe_navigation() {
                self.on_send(op_send(
                    node.receiver(),
                    node.read_name().as_slice(),
                    node.message_loc(),
                    node.location().start(),
                ));
            }
        }
    }
}

/// The zero-argument `send` an attribute op-assignment reads.
fn op_send<'pr>(
    receiver: Option<Node<'pr>>,
    name: &'pr [u8],
    selector: Option<Location<'pr>>,
    begin: u32,
) -> Send<'pr> {
    let stop = selector.as_ref().map_or(begin, |s| s.end());
    Send {
        receiver,
        name,
        selector,
        args: vec![],
        range: (begin as usize, stop as usize),
    }
}
