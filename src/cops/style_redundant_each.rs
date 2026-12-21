//! `Style/RedundantEach`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send`/`csend` named
//! `each`, `each_with_index` or `each_with_object` without a block-pass last
//! argument, and finds its "redundant node":
//!
//! 1. For `each` whose Parser parent is not a block: the nearest `send`/
//!    `csend` ancestor (any depth) named `each`, `each_with_index`,
//!    `each_with_object` or `reverse_each` whose receiver is Parser-`==` to
//!    the node. That is usually the direct parent, but an argument that
//!    equals the ancestor's receiver also matches (`a.each.each(a.each)`, a
//!    quirk reproduced).
//! 2. Otherwise the receiver, when it is a `send`/`csend` (not a block)
//!    without a block-pass, named `reverse_each`, or (for the two `each_with_*`
//!    nodes) starting with `each_`.
//!
//! The offense is the selector for `each_with_*`. For `each` it is the
//! selector joined to the parent's dot when the node is its Parser parent's
//! receiver and that parent has a dot, else the node's dot joined to its
//! selector (a dot-less `each` raises `NoMethodError` there, reproduced as a
//! cop error). The correction removes that range (and renames a redundant
//! `each_with_index`/`each_with_object` to `each.with_index`/
//! `each.with_object`), or renames the `each_with_*` selector.
//!
//! Parser-vs-Prism mapping: a call with a literal block is the send child of
//! a `block`; the single statement of a block or lambda body has the block as
//! its parent; the block body is not under the call's send; the send inside
//! `recv.meth += v` / `||=` / `&&=` (`Call*WriteNode`) is visited too and has
//! the `op_asgn` as its parent.

use super::nodes::{Id, Kind, NodeIndex};
use super::util::{ParserEq, column, line0, literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Style/RedundantEach";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantEach),
    notes: "0 diffs: copdiff/difftest spec suite + real repos, -a/-A (repos + minicorpus); no options; edge file (&., numblock/itblock, heredoc, CRLF, multibyte, op-asgn/masgn, dot-less each NoMethodError) at 2.7/3.3/3.4, prism vs whitequark, Enabled-only config.",
};

pub struct RedundantEach;

pub struct Cfg;

impl super::NativeCop for RedundantEach {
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
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut w = Walker {
            file,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                stale_heredoc_hash: false,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            stack: vec![],
            offenses: vec![],
        };
        w.run(file.nodes());
        w.offenses
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Meth {
    Each,
    EachWithIndex,
    EachWithObject,
    ReverseEach,
}

fn meth(name: &[u8]) -> Option<Meth> {
    match name {
        b"each" => Some(Meth::Each),
        b"each_with_index" => Some(Meth::EachWithIndex),
        b"each_with_object" => Some(Meth::EachWithObject),
        b"reverse_each" => Some(Meth::ReverseEach),
        _ => None,
    }
}

/// A Parser `send`/`csend` ancestor named like `meth` (the only ones step 1
/// can pick).
struct Frame<'pr> {
    meth: Meth,
    receiver: Option<Node<'pr>>,
    selector: (usize, usize),
}

/// What the Parser parent of the node at `loc` is.
#[derive(Clone, Copy)]
enum Parent {
    Block,
    /// A send/csend with the node as its receiver; the end of its dot.
    Recv(Option<usize>),
}

struct Walker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    eq: ParserEq<'a>,
    /// The Parser `send` ancestors that can matter (`frames`).
    stack: Vec<Frame<'pr>>,
    offenses: Vec<Offense>,
}

/// One Parser send, as `on_send` sees it.
struct Send<'pr> {
    start: usize,
    name: &'pr [u8],
    receiver: Option<Node<'pr>>,
    block_pass: bool,
    selector: Location<'pr>,
    dot: Option<Location<'pr>>,
    parent_is_block: bool,
    /// The parent's dot end when the node is the receiver of a dotted call.
    parent_dot_end: Option<usize>,
}

fn range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start() && la.end() == lb.end()
}

/// Whether `name` is one `on_send` can flag, as a cheap filter before
/// looking at ancestors.
fn flaggable(name: &[u8]) -> bool {
    meth(name).is_some_and(|m| m != Meth::ReverseEach)
}

/// The Parser parent of the `CallNode` `id`, as far as this cop looks at it:
/// a `send`/`csend` (or op-assign or target send) whose receiver it is, or
/// the block or lambda whose lone body statement it is.
fn parent_of(nodes: &NodeIndex<'_>, id: Id) -> Option<Parent> {
    let me = nodes.node(id);
    let p = nodes.parent(id)?;
    let pn = nodes.node(p);
    let recv = |r: Option<Node<'_>>, dot: Option<Location<'_>>| {
        r.is_some_and(|r| same(&r, me))
            .then(|| Parent::Recv(dot.map(|d| d.end() as usize)))
    };
    if let Some(c) = pn.as_call_node() {
        return recv(c.receiver(), c.call_operator_loc());
    }
    if let Some(c) = pn.as_call_target_node() {
        return recv(Some(c.receiver()), Some(c.call_operator_loc()));
    }
    if let Some(c) = pn.as_call_operator_write_node() {
        return recv(c.receiver(), c.call_operator_loc());
    }
    if let Some(c) = pn.as_call_or_write_node() {
        return recv(c.receiver(), c.call_operator_loc());
    }
    if let Some(c) = pn.as_call_and_write_node() {
        return recv(c.receiver(), c.call_operator_loc());
    }
    let stmts = pn.as_statements_node()?;
    if stmts.body().len() != 1 {
        return None;
    }
    let g = nodes.parent_node(p)?;
    (g.as_block_node().is_some() || g.as_lambda_node().is_some()).then_some(Parent::Block)
}

/// The old walk's ancestor stack at `id`, outermost first: the calls named
/// like a `Meth` (with a selector) when `id` is not in their literal block,
/// target sends, and op-assign sends when `id` is in their receiver.
fn frames<'pr>(nodes: &NodeIndex<'pr>, id: Id) -> Vec<Frame<'pr>> {
    let mut out = vec![];
    let mut child = id;
    for a in nodes.ancestors(id) {
        let n = nodes.node(a);
        let c = nodes.node(child);
        let frame = |name: &[u8], receiver: Option<Node<'pr>>, sel: Option<Location<'pr>>| {
            Some(Frame {
                meth: meth(name)?,
                receiver,
                selector: range(&sel?),
            })
        };
        let f = if let Some(n) = n.as_call_node() {
            if literal_block(&n).is_some_and(|b| same(&b.as_node(), c)) {
                None
            } else {
                frame(n.name().as_slice(), n.receiver(), n.message_loc())
            }
        } else if let Some(n) = n.as_call_target_node() {
            frame(
                n.name().as_slice(),
                Some(n.receiver()),
                Some(n.message_loc()),
            )
        } else if let Some(n) = n.as_call_operator_write_node() {
            let r = n.receiver();
            if r.as_ref().is_some_and(|r| same(r, c)) {
                frame(n.read_name().as_slice(), r, n.message_loc())
            } else {
                None
            }
        } else if let Some(n) = n.as_call_or_write_node() {
            let r = n.receiver();
            if r.as_ref().is_some_and(|r| same(r, c)) {
                frame(n.read_name().as_slice(), r, n.message_loc())
            } else {
                None
            }
        } else if let Some(n) = n.as_call_and_write_node() {
            let r = n.receiver();
            if r.as_ref().is_some_and(|r| same(r, c)) {
                frame(n.read_name().as_slice(), r, n.message_loc())
            } else {
                None
            }
        } else {
            None
        };
        out.extend(f);
        child = a;
    }
    out.reverse();
    out
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn run(&mut self, nodes: &NodeIndex<'pr>) {
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            let n = nodes.node(id);
            if let Some(node) = n.as_call_node() {
                let Some(sel) = node.message_loc() else {
                    continue;
                };
                if !flaggable(node.name().as_slice()) {
                    continue;
                }
                self.stack = frames(nodes, id);
                let loc = range(&node.location());
                let block = literal_block(&node);
                let parent = parent_of(nodes, id);
                let parent_dot_end = match parent {
                    Some(Parent::Recv(d)) if block.is_none() => d,
                    _ => None,
                };
                self.on_send(
                    Send {
                        start: loc.0,
                        name: node.name().as_slice(),
                        receiver: node.receiver(),
                        block_pass: node
                            .block()
                            .is_some_and(|b| b.as_block_argument_node().is_some()),
                        selector: sel,
                        dot: node.call_operator_loc(),
                        parent_is_block: block.is_some() || matches!(parent, Some(Parent::Block)),
                        parent_dot_end,
                    },
                    |eq| eq.sexp(&node.as_node()),
                );
            } else if let Some(node) = n.as_call_operator_write_node() {
                if !flaggable(node.read_name().as_slice()) {
                    continue;
                }
                self.stack = frames(nodes, id);
                self.op_asgn(
                    node.location().start() as usize,
                    node.read_name().as_slice(),
                    || node.receiver(),
                    node.message_loc(),
                    node.call_operator_loc(),
                    node.is_safe_navigation(),
                );
            } else if let Some(node) = n.as_call_or_write_node() {
                if !flaggable(node.read_name().as_slice()) {
                    continue;
                }
                self.stack = frames(nodes, id);
                self.op_asgn(
                    node.location().start() as usize,
                    node.read_name().as_slice(),
                    || node.receiver(),
                    node.message_loc(),
                    node.call_operator_loc(),
                    node.is_safe_navigation(),
                );
            } else if let Some(node) = n.as_call_and_write_node() {
                if !flaggable(node.read_name().as_slice()) {
                    continue;
                }
                self.stack = frames(nodes, id);
                self.op_asgn(
                    node.location().start() as usize,
                    node.read_name().as_slice(),
                    || node.receiver(),
                    node.message_loc(),
                    node.call_operator_loc(),
                    node.is_safe_navigation(),
                );
            }
        }
    }

    fn on_send(&mut self, s: Send<'pr>, sexp: impl FnOnce(&ParserEq<'_>) -> Vec<u8>) {
        let Some(m) = meth(s.name).filter(|m| *m != Meth::ReverseEach) else {
            return;
        };
        if s.block_pass {
            return;
        }
        let Some(redundant) = self.redundant(&s, m, sexp) else {
            return;
        };
        let sel = range(&s.selector);
        let (begin, end) = if m != Meth::Each {
            sel
        } else if let Some(dot_end) = s.parent_dot_end {
            (sel.0, dot_end)
        } else if let Some(dot) = &s.dot {
            (dot.start() as usize, sel.1)
        } else {
            // `nil.join(node.selector)`
            let src = self.file.source;
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line0(src, s.start) as u64 + 1),
                column: Some(column(src, s.start) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `join' for nil".into(),
            });
            return;
        };
        let message = match m {
            Meth::EachWithIndex => "Use `with_index` to remove redundant `each`.",
            Meth::EachWithObject => "Use `with_object` to remove redundant `each`.",
            _ => "Remove redundant `each`.",
        };
        let edit = |b: usize, e: usize, r: &[u8]| Edit {
            begin: b,
            end: e,
            replacement: r.to_vec(),
            replacement_json: None,
        };
        let edits = match m {
            Meth::Each => {
                let mut v = vec![edit(begin, end, b"")];
                let (rm, (rb, re)) = redundant;
                match rm {
                    Some(Meth::EachWithIndex) => v.push(edit(rb, re, b"each.with_index")),
                    Some(Meth::EachWithObject) => v.push(edit(rb, re, b"each.with_object")),
                    _ => {}
                }
                v
            }
            Meth::EachWithIndex => vec![edit(begin, end, b"with_index")],
            _ => vec![edit(begin, end, b"with_object")],
        };
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message.to_string(),
            begin,
            end,
            Some(edits),
        ));
    }

    /// `redundant_each_method`: the redundant node's method and selector.
    fn redundant(
        &self,
        s: &Send<'pr>,
        m: Meth,
        sexp: impl FnOnce(&ParserEq<'_>) -> Vec<u8>,
    ) -> Option<(Option<Meth>, (usize, usize))> {
        if m == Meth::Each && !s.parent_is_block && !self.stack.is_empty() {
            let me = sexp(&self.eq);
            for f in self.stack.iter().rev() {
                let Some(r) = &f.receiver else { continue };
                if self.eq.sexp(r) == me {
                    return Some((Some(f.meth), f.selector));
                }
            }
        }
        let prev = s.receiver.as_ref()?.as_call_node()?;
        if literal_block(&prev).is_some()
            || prev
                .block()
                .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return None;
        }
        let name = prev.name().as_slice();
        let detected = m != Meth::Each && name.starts_with(b"each_");
        if detected || name == b"reverse_each" {
            return Some((meth(name), range(&prev.message_loc()?)));
        }
        None
    }

    fn op_asgn(
        &mut self,
        start: usize,
        name: &'pr [u8],
        receiver: impl Fn() -> Option<Node<'pr>>,
        selector: Option<Location<'pr>>,
        dot: Option<Location<'pr>>,
        safe: bool,
    ) {
        if let Some(sel) = selector {
            self.on_send(
                Send {
                    start,
                    name,
                    receiver: receiver(),
                    block_pass: false,
                    selector: sel,
                    dot,
                    parent_is_block: false,
                    parent_dot_end: None,
                },
                |eq| {
                    let mut out = if safe {
                        b"(csend".to_vec()
                    } else {
                        b"(send".to_vec()
                    };
                    match &receiver() {
                        Some(r) => {
                            out.push(b' ');
                            out.extend(eq.sexp(r));
                        }
                        None => out.extend_from_slice(b" nil"),
                    }
                    out.extend_from_slice(format!(" {}:", name.len()).as_bytes());
                    out.extend_from_slice(name);
                    out.push(b')');
                    out
                },
            );
        }
    }
}
