//! `Lint/UselessDefaultValueArgument`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend` for every `fetch`
//! and `new` call with a receiver and matches the call's *parent* against
//! `(any_block {(call !nil? :fetch $key $default) (send (const _ :Array)
//! :new $size $default)} _ _)`. It flags `default` (unless it is a hash
//! without braces, or `allowed_receiver?` holds for the visited call's
//! receiver) and removes from the end of `key`/`size` to its end.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `block`/`numblock`/`itblock` around a send = a Prism CallNode
//!   whose `block` is a BlockNode. The call is the block's send; with a
//!   literal block Parser can have no block-pass, so the send's arguments
//!   are exactly Prism's `arguments` (a hash without braces is a
//!   KeywordHashNode; `**kw` is one too).
//! * The visited send's parent is that block in two cases: the send is the
//!   block's own call, or it is the block's whole body (a BlockNode body that
//!   is a StatementsNode of one CallNode without a literal block; with a
//!   literal block that call's parent would be its own block). The second
//!   case flags the *outer* call's default value, but checks
//!   `allowed_receiver?` on the *inner* call's receiver (an upstream quirk,
//!   reproduced). Both cases give the same offense, so each block is checked
//!   once per case and a repeated range is dropped.
//! * `(const _ :Array)` = a ConstantReadNode or ConstantPathNode named
//!   `Array` (any namespace); `send` there excludes `&.`.
//! * `AllowedReceivers#receiver_name`: `receiver` is Node's generic matcher
//!   `{(send $_ ...) (any_block (call $_ ...) ...)}` or a dispatch node's
//!   first part: a CallNode's `receiver()` (with or without a literal block),
//!   a `defs`' receiver, nil for everything else (`super`, `yield`,
//!   `defined?` and lambdas have none). `send_type?` is a CallNode without a
//!   literal block and without `&.`. `source` is the Parser node's source
//!   (a send ends before its literal block), CRLF folded.
//! * `cop_config.fetch('AllowedReceivers', [])`: an array matches equal
//!   strings; a string value matches as `String#include?`; anything else
//!   goes to the bridge.

use super::util::{literal_block, offense, send_range};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/UselessDefaultValueArgument";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessDefaultValueArgument),
    notes: "0 diffs: spec corpus, 5 repos own + default config, AllowedReceivers as array \
            and as string, edge cases (nested body sends, receiver names, CRLF), \
            autocorrect -a/-A",
};

const MSG: &str = "Block supersedes default value argument.";

pub struct UselessDefaultValueArgument;

enum Allowed {
    List(Vec<Vec<u8>>),
    Substring(Vec<u8>),
}

pub struct Cfg {
    allowed: Allowed,
}

impl super::NativeCop for UselessDefaultValueArgument {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allowed = match cop_config.get("AllowedReceivers") {
            None => Allowed::List(vec![]),
            Some(Value::Array(a)) => Allowed::List(
                a.iter()
                    .filter_map(|v| match v {
                        Value::Str(s) => Some(s.as_bytes().to_vec()),
                        _ => None,
                    })
                    .collect(),
            ),
            Some(Value::Str(s)) => Allowed::Substring(s.as_bytes().to_vec()),
            Some(_) => return Err("unsupported AllowedReceivers".to_string()),
        };
        Ok(Box::new(Cfg { allowed }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            src: &file.source.raw,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    src: &'a [u8],
    offenses: Vec<Offense>,
}

/// `(const _ :Array)`.
fn is_array_const(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return c.name().as_slice() == b"Array";
    }
    if let Some(p) = node.as_constant_path_node() {
        return p.name().is_some_and(|n| n.as_slice() == b"Array");
    }
    false
}

fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some() || node.as_constant_path_node().is_some()
}

/// Whether a call is one `on_send` runs for: `fetch`/`new` with a receiver.
fn visited_send(call: &CallNode<'_>) -> bool {
    call.receiver().is_some() && matches!(call.name().as_slice(), b"fetch" | b"new")
}

/// Parser's generic `receiver` of a node (see the module docs).
fn parser_receiver<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(c) = node.as_call_node() {
        return c.receiver();
    }
    if let Some(d) = node.as_def_node() {
        return d.receiver();
    }
    None
}

impl Walker<'_> {
    /// Parser's `source` of a node, CRLF folded.
    fn source(&self, node: &Node<'_>) -> Vec<u8> {
        let (b, e) = match node.as_call_node() {
            Some(c) if literal_block(&c).is_none() => send_range(&c),
            _ => {
                let l = node.location();
                (l.start() as usize, l.end() as usize)
            }
        };
        let text = &self.src[b..e];
        let mut out = Vec::with_capacity(text.len());
        for (i, &c) in text.iter().enumerate() {
            if !(c == b'\r' && text.get(i + 1) == Some(&b'\n')) {
                out.push(c);
            }
        }
        out
    }

    /// `AllowedReceivers#receiver_name`.
    fn receiver_name(&self, receiver: &Node<'_>) -> Vec<u8> {
        if let Some(rr) = parser_receiver(receiver)
            && !is_const(&rr)
        {
            return self.receiver_name(&rr);
        }
        if let Some(c) = receiver.as_call_node()
            && literal_block(&c).is_none()
            && !c.is_safe_navigation()
        {
            let name = c.name().as_slice().to_vec();
            return match c.receiver() {
                Some(r) => {
                    let mut out = self.receiver_name(&r);
                    out.push(b'.');
                    out.extend_from_slice(&name);
                    out
                }
                None => name,
            };
        }
        self.source(receiver)
    }

    fn allowed_receiver(&self, receiver: &Node<'_>) -> bool {
        let name = self.receiver_name(receiver);
        match &self.cfg.allowed {
            Allowed::List(l) => l.contains(&name),
            Allowed::Substring(s) => {
                name.is_empty() || s.windows(name.len()).any(|w| w == name.as_slice())
            }
        }
    }

    /// `default_value_argument_and_block` on the block of `call`: the
    /// `key`/`size` and default value nodes.
    fn matched<'pr>(call: &CallNode<'pr>) -> Option<(Node<'pr>, Node<'pr>)> {
        let receiver = call.receiver()?;
        let args: Vec<Node<'pr>> = call.arguments()?.arguments().iter().collect();
        if args.len() != 2 {
            return None;
        }
        let name = call.name();
        let ok = match name.as_slice() {
            b"fetch" => true,
            b"new" => !call.is_safe_navigation() && is_array_const(&receiver),
            _ => false,
        };
        if !ok {
            return None;
        }
        let mut it = args.into_iter();
        Some((it.next()?, it.next()?))
    }

    /// `on_send` for a visited send whose receiver is `receiver` and whose
    /// parent is the block of `outer`.
    fn check(&mut self, outer: &CallNode<'_>, receiver: &Node<'_>) {
        let Some((prev, default)) = Self::matched(outer) else {
            return;
        };
        if self.allowed_receiver(receiver) {
            return;
        }
        if default.as_keyword_hash_node().is_some() {
            return;
        }
        let dl = default.location();
        let (begin, end) = (dl.start() as usize, dl.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let edit = Edit {
            begin: prev.location().end() as usize,
            end,
            replacement: vec![],
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    fn on_block_call(&mut self, call: &CallNode<'_>) {
        let Some(block) = literal_block(call) else {
            return;
        };
        // The block's own send.
        if visited_send(call)
            && let Some(r) = call.receiver()
        {
            self.check(call, &r);
        }
        // The block's whole body.
        let Some(body) = block.body() else {
            return;
        };
        let Some(stmts) = body.as_statements_node() else {
            return;
        };
        let list = stmts.body();
        if list.len() != 1 {
            return;
        }
        let Some(inner) = list.iter().next().and_then(|n| n.as_call_node()) else {
            return;
        };
        if literal_block(&inner).is_some() || !visited_send(&inner) {
            return;
        }
        if let Some(r) = inner.receiver() {
            self.check(call, &r);
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_block_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}
