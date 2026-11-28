//! `Lint/HeredocMethodCallPosition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), on every `send`/`csend`, walks the receiver
//! chain (`node.receiver` while it is a `send`/`csend`) to a heredoc
//! receiver (`str`/`dstr`/`xstr` with a `Heredoc` map). When the call ends
//! at or after the heredoc's terminator (`heredoc_end.end_pos >
//! call.end_pos` is false), it flags the one character after the newline
//! that follows the terminator. The correction (only when every call of the
//! chain ends on the outer call's last line, each with its arguments on one
//! line, and the call text after the terminator is the whole of its line,
//! optionally followed by a `,`) removes that text and inserts it after the
//! heredoc's opening line. Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode; its Parser range (`source_range`)
//!   leaves out a literal block (`util::send_range`). The `send`s Parser
//!   nests in other nodes are reconstructed too: the targets of `op_asgn`/
//!   `or_asgn`/`and_asgn` (Call/Index `OperatorWrite`/`OrWrite`/`AndWrite`
//!   nodes, `recv.foo` / `recv[args]`) and of `masgn` (Call/Index
//!   `TargetNode`s).
//! * A call with a literal block is a `block` node in Parser, so a receiver
//!   CallNode with a BlockNode ends the walk (it is not `call_type?`).
//! * Parser's arguments include a block-pass (`&blk`, Prism's
//!   BlockArgumentNode in `block`).
//! * `heredoc?` = a String/InterpolatedString/XString/InterpolatedXString
//!   node whose opening starts with `<<`. A heredoc concatenated with a
//!   literal (`<<~A "b"`) is a `dstr` without a heredoc map in Parser and an
//!   InterpolatedStringNode without an opening in Prism.
//! * `heredoc_end` (the terminator line with its indentation, without the
//!   line break) = Prism's `closing_loc` minus its trailing `\n`/`\r\n`.
//! * Parser counts characters over a CRLF-normalised buffer; the one-char
//!   offense range steps over `\r\n` as one character.
//!
//! Each offense goes at the heredoc's range, so only the outermost call of a
//! chain (visited first, as in Parser's pre-order walk) reports; the others
//! are dropped as `add_offense` drops a repeated range, corrector unrun.

use super::util::{line_end_of, line_start_of, line0, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Location, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/HeredocMethodCallPosition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HeredocMethodCallPosition),
    notes: "0 diffs (offenses and -a/-A corrections) on the rubocop spec corpus, \
            the src/default repos and an edge-case set (block-wrapped chains, xstr, \
            trailing comma, op-assign/masgn targets, CRLF); no options.",
};

const MSG: &str =
    "Put a method call with a HEREDOC receiver on the same line as the HEREDOC opening.";

pub struct HeredocMethodCallPosition;

pub struct Cfg;

impl super::NativeCop for HeredocMethodCallPosition {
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
            src: file.source,
            offenses: vec![],
            seen: HashSet::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// A Parser `send`/`csend`: its range, receiver and argument ranges.
struct Send<'pr> {
    begin: usize,
    end: usize,
    receiver: Option<Node<'pr>>,
    args: Vec<(usize, usize)>,
}

fn range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn arg_ranges(
    args: Option<ruby_prism::ArgumentsNode<'_>>,
    block_arg: Option<Node<'_>>,
) -> Vec<(usize, usize)> {
    let mut v: Vec<(usize, usize)> = args
        .map(|a| a.arguments().iter().map(|n| range(&n.location())).collect())
        .unwrap_or_default();
    if let Some(b) = block_arg {
        v.push(range(&b.location()));
    }
    v
}

fn from_call<'pr>(call: &CallNode<'pr>) -> Send<'pr> {
    let (begin, end) = send_range(call);
    let block_arg = call
        .block()
        .filter(|b| b.as_block_argument_node().is_some());
    Send {
        begin,
        end,
        receiver: call.receiver(),
        args: arg_ranges(call.arguments(), block_arg),
    }
}

/// The `send` a receiver is in Parser (`call_type?`), if it is one.
fn receiver_send<'pr>(node: &Node<'pr>) -> Option<Send<'pr>> {
    let call = node.as_call_node()?;
    if call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    Some(from_call(&call))
}

/// The `Send` of an attribute op-assign / multiple-assignment target
/// (`recv.foo`).
fn attr_send<'pr>(
    loc: Location<'pr>,
    receiver: Option<Node<'pr>>,
    call_op: Option<Location<'pr>>,
    message: Option<Location<'pr>>,
) -> Send<'pr> {
    let begin = receiver
        .as_ref()
        .map_or(loc.start() as usize, |r| r.location().start() as usize);
    let end = message
        .or(call_op)
        .map(|m| m.end() as usize)
        .or_else(|| receiver.as_ref().map(|r| r.location().end() as usize))
        .unwrap_or(loc.end() as usize);
    Send {
        begin,
        end,
        receiver,
        args: vec![],
    }
}

/// The `Send` of an index op-assign / multiple-assignment target
/// (`recv[args]`).
fn index_send<'pr>(
    loc: Location<'pr>,
    receiver: Option<Node<'pr>>,
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<ruby_prism::BlockArgumentNode<'pr>>,
    closing: Location<'pr>,
) -> Send<'pr> {
    let begin = receiver
        .as_ref()
        .map_or(loc.start() as usize, |r| r.location().start() as usize);
    Send {
        begin,
        end: closing.end() as usize,
        receiver,
        args: arg_ranges(args, block.map(|b| b.as_node())),
    }
}

/// `heredoc_end.end_pos` when `node` is a heredoc (`heredoc?`).
fn heredoc_end(node: &Node<'_>, src: &[u8]) -> Option<usize> {
    let (open, close) = if let Some(s) = node.as_string_node() {
        (s.opening_loc()?, s.closing_loc()?)
    } else if let Some(s) = node.as_interpolated_string_node() {
        (s.opening_loc()?, s.closing_loc()?)
    } else if let Some(s) = node.as_x_string_node() {
        (s.opening_loc(), s.closing_loc())
    } else {
        let s = node.as_interpolated_x_string_node()?;
        (s.opening_loc(), s.closing_loc())
    };
    if !open.as_slice().starts_with(b"<<") {
        return None;
    }
    let mut end = close.end() as usize;
    if end > 0 && src[end - 1] == b'\n' {
        end -= 1;
        if end > 0 && src[end - 1] == b'\r' {
            end -= 1;
        }
    }
    Some(end)
}

/// `heredoc_node_descendent_receiver`: the `heredoc_end` of the heredoc
/// the receiver chain starting at `recv` reaches through `send`s.
fn descendent_heredoc_end(recv: Option<&Node<'_>>, src: &[u8]) -> Option<usize> {
    let recv = recv?;
    if let Some(e) = heredoc_end(recv, src) {
        return Some(e);
    }
    let send = receiver_send(recv)?;
    descendent_heredoc_end(send.receiver.as_ref(), src)
}

/// Bytes of the buffer character at `i` (`\r\n` is one character there).
fn char_len_at(src: &[u8], i: usize) -> usize {
    match src.get(i) {
        None => 0,
        Some(b'\r') if src.get(i + 1) == Some(&b'\n') => 2,
        Some(&b) => {
            let n = match b {
                0xf0..=0xff => 4,
                0xe0..=0xef => 3,
                0xc0..=0xdf => 2,
                _ => 1,
            };
            n.min(src.len() - i)
        }
    }
}

/// Ruby's `String#strip` (whitespace and NUL).
fn strip(s: &[u8]) -> &[u8] {
    let ws = |b: &u8| matches!(b, 0 | b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r');
    let start = s.iter().position(|b| !ws(b)).unwrap_or(s.len());
    let end = s.iter().rposition(|b| !ws(b)).map_or(start, |i| i + 1);
    &s[start..end]
}

struct Walker<'a> {
    src: &'a SourceFile,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl Walker<'_> {
    fn on_send(&mut self, node: Send<'_>) {
        let raw = &self.src.raw[..];
        let Some(he) = descendent_heredoc_end(node.receiver.as_ref(), raw) else {
            return;
        };
        if he > node.end {
            return;
        }
        let begin = he + char_len_at(raw, he);
        let end = begin + char_len_at(raw, begin);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let mut o = offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            None,
        );
        if let Some(c) = self.autocorrect(&node, he) {
            o.correctable = true;
            o.corrector = Some(c);
        }
        self.offenses.push(o);
    }

    fn autocorrect(&self, node: &Send<'_>, he: usize) -> Option<Corrector> {
        let raw = &self.src.raw[..];
        let (b, e) = self.call_range_to_safely_reposition(node, he)?;
        let call_source = strip(&raw[b..e]).to_vec();
        let mut c = Corrector::new(raw.len());
        c.remove(b, e).ok()?;
        let line_b = line_start_of(self.src, node.begin);
        let line_e = line_end_of(raw, node.begin);
        c.insert_after(line_b, line_e, call_source).ok()?;
        Some(c)
    }

    fn call_range_to_safely_reposition(
        &self,
        node: &Send<'_>,
        he: usize,
    ) -> Option<(usize, usize)> {
        if self.calls_on_multiple_lines(node) {
            return None;
        }
        let raw = &self.src.raw[..];
        let call_source = strip(&raw[he..node.end]);
        let line_source =
            strip(&raw[line_start_of(self.src, node.end)..line_end_of(raw, node.end)]);
        if call_source == line_source {
            return Some((he, node.end));
        }
        if line_source.len() == call_source.len() + 1
            && line_source.starts_with(call_source)
            && line_source.ends_with(b",")
        {
            return Some((he, node.end + 1));
        }
        None
    }

    fn calls_on_multiple_lines(&self, node: &Send<'_>) -> bool {
        let line = |b: usize| line0(self.src, b);
        let last_line = line(node.end);
        let check = |s: &Send<'_>| {
            if line(s.end) != last_line {
                return true;
            }
            match (s.args.first(), s.args.last()) {
                (Some(f), Some(l)) => line(f.0) != line(l.1),
                _ => false,
            }
        };
        if check(node) {
            return true;
        }
        let mut cur = node.receiver.as_ref().and_then(receiver_send);
        while let Some(s) = cur {
            if check(&s) {
                return true;
            }
            cur = s.receiver.as_ref().and_then(receiver_send);
        }
        false
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(from_call(node));
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.on_send(attr_send(
            node.location(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        ));
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.on_send(attr_send(
            node.location(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        ));
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.on_send(attr_send(
            node.location(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        ));
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.on_send(attr_send(
            node.location(),
            Some(node.receiver()),
            Some(node.call_operator_loc()),
            Some(node.message_loc()),
        ));
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.on_send(index_send(
            node.location(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.closing_loc(),
        ));
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.on_send(index_send(
            node.location(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.closing_loc(),
        ));
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.on_send(index_send(
            node.location(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.closing_loc(),
        ));
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        self.on_send(index_send(
            node.location(),
            Some(node.receiver()),
            node.arguments(),
            node.block(),
            node.closing_loc(),
        ));
        ruby_prism::visit_index_target_node(self, node);
    }
}
