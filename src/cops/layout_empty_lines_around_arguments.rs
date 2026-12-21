//! `Layout/EmptyLinesAroundArguments`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every multi-line `send`/`csend` with
//! arguments whose receiver ends on the selector's line: for each argument's
//! start, and the closing parenthesis (`loc.end`), it walks left over
//! whitespace (`range_with_surrounding_space(side: :left, whitespace:
//! true)`) and, when that crosses more than one line break, reports and
//! removes the whole line just above the starting point.
//!
//! Parser's sends, in Prism: `CallNode` (except the one inside a
//! `MatchWriteNode`, which Parser builds as `match_with_lvasgn`), plus the
//! `a[i]` send Parser builds inside `a[i] op= v` (`Index*WriteNode`) and the
//! `a[i]=` send of `a[i], b = ...` targets (`IndexTargetNode`). A Prism block
//! argument is Parser's last argument (`block_pass`); a literal block is not
//! part of Parser's send, so the send's range stops before it. Index sends
//! have no `loc.end` in Parser (the brackets are the selector), and `l.()`
//! has no selector, so upstream always skips it when there is a receiver.
//!
//! No tokens: `RangeHelp#range_with_surrounding_space` reads the buffer's
//! source only.

use super::nodes::Kind;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    ArgumentsNode, CallNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode,
    IndexTargetNode, Location, Node,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/EmptyLinesAroundArguments";
const MSG: &str = "Empty line detected around arguments.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyLinesAroundArguments),
    notes: "Verified, 0 diffs: spec corpus (13 offenses, also at 3.4/Prism), corpus src+default with own configs (8), src under stress (Severity: warning), Ruby 2.7 and 3.4/Prism configs (4 each), adversarial set (62: CRLF, multibyte, binary encoding, heredocs, comments, &., numbered/it blocks, index writes, directives, odd whitespace) at default/2.7/3.0/3.3/3.4-Prism; -a/-A identical on specs, adversarial and two repos. No options; nothing goes to the bridge.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyLinesAroundArguments;

struct Settings;

impl super::NativeCop for EmptyLinesAroundArguments {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: file.source,
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                // Parser's `match_with_lvasgn`, not a send.
                Kind::CallNode => v.on_call(
                    &node.as_call_node().unwrap(),
                    nodes
                        .parent_node(id)
                        .is_some_and(|p| p.as_match_write_node().is_some()),
                ),
                Kind::IndexOperatorWriteNode => {
                    v.on_index_operator_write(&node.as_index_operator_write_node().unwrap())
                }
                Kind::IndexOrWriteNode => {
                    v.on_index_or_write(&node.as_index_or_write_node().unwrap())
                }
                Kind::IndexAndWriteNode => {
                    v.on_index_and_write(&node.as_index_and_write_node().unwrap())
                }
                _ => v.on_index_target(&node.as_index_target_node().unwrap()),
            }
        }
        v.offenses
    }
}

/// One Parser send, as the cop looks at it.
struct Send {
    /// `node.source_range` (begin, end).
    expr: (usize, usize),
    /// `node.receiver`'s end offset.
    receiver_end: Option<usize>,
    /// `node.loc.selector`'s begin offset.
    selector: Option<usize>,
    /// Each argument's begin offset, in Parser's order.
    args: Vec<usize>,
    /// `node.loc.end`'s begin offset.
    end: Option<usize>,
}

struct Checker<'a> {
    src: &'a SourceFile,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn arg_starts(args: Option<ArgumentsNode<'_>>, block_arg: Option<Location<'_>>) -> Vec<usize> {
    let mut out: Vec<usize> = args
        .map(|a| {
            a.arguments()
                .iter()
                .map(|n| n.location().start() as usize)
                .collect()
        })
        .unwrap_or_default();
    if let Some(b) = block_arg {
        out.push(b.start() as usize);
    }
    out
}

/// Ruby's `/\s/`.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r')
}

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        self.src.line_index().line_of(byte)
    }

    /// `on_send`.
    fn check(&mut self, send: Send) {
        if self.line(send.expr.0) == self.line(send.expr.1) || send.args.is_empty() {
            return;
        }
        // `receiver_and_method_call_on_different_lines?`
        if let Some(recv_end) = send.receiver_end
            && send.selector.map(|s| self.line(s)) != Some(self.line(recv_end))
        {
            return;
        }
        for &start in &send.args {
            self.empty_range_for_starting_point(start);
        }
        if let Some(end) = send.end {
            self.empty_range_for_starting_point(end);
        }
    }

    fn empty_range_for_starting_point(&mut self, start: usize) {
        // `range_with_surrounding_space(start, whitespace: true, side:
        // :left)`: spaces/tabs, then newlines, then any `\s`, which together
        // is any `\s` (a CRLF's CR is one too, so raw bytes give the same
        // begin as the LF-normalised buffer).
        let raw = &self.src.raw;
        let mut begin = start;
        while begin > 0 && is_space(raw[begin - 1]) {
            begin -= 1;
        }
        let first = self.line(begin);
        let last = self.line(start);
        if last - first <= 1 {
            return;
        }
        // `line_range(last_line - 1).adjust(end_pos: 1)`: that whole line
        // with its line break (the CRLF in the raw source).
        let idx = self.src.line_index();
        let r = (idx.line_start(last - 1), idx.line_start(last));
        if !self.seen.insert(r) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: r.0,
            end: r.1,
            correctable: true,
            edits: vec![Edit {
                begin: r.0,
                end: r.1,
                replacement: vec![],
                replacement_json: None,
            }],
            ..Offense::default()
        });
    }

    /// An `a[i]` send of an index write or target: receiver to `]`, the
    /// brackets as selector, no `loc.end`.
    fn check_index(
        &mut self,
        receiver: Option<Node<'_>>,
        opening: Location<'_>,
        closing: Location<'_>,
        args: Option<ArgumentsNode<'_>>,
        block: Option<Location<'_>>,
    ) {
        let receiver_end = receiver.as_ref().map(|r| r.location().end() as usize);
        let begin = receiver
            .as_ref()
            .map_or(opening.start() as usize, |r| r.location().start() as usize);
        self.check(Send {
            expr: (begin, closing.end() as usize),
            receiver_end,
            selector: Some(opening.start() as usize),
            args: arg_starts(args, block),
            end: None,
        });
    }
}

impl Checker<'_> {
    fn on_call(&mut self, node: &CallNode<'_>, in_match_write: bool) {
        let loc = range(&node.location());
        if !in_match_write {
            let block = node.block();
            let block_arg = block
                .as_ref()
                .and_then(|b| b.as_block_argument_node())
                .map(|b| b.location());
            let literal_block = block.as_ref().is_some_and(|b| b.as_block_node().is_some());
            let receiver = node.receiver();
            let receiver_end = receiver.as_ref().map(|r| r.location().end() as usize);
            let opening = node.opening_loc();
            let paren = opening.as_ref().is_some_and(|o| o.as_slice() == b"(");
            let end = if literal_block {
                // Parser's send stops before the block.
                [
                    receiver_end,
                    node.message_loc().map(|l| l.end() as usize),
                    node.arguments().map(|a| a.location().end() as usize),
                    block_arg.as_ref().map(|b| b.end() as usize),
                    node.closing_loc().map(|l| l.end() as usize),
                ]
                .into_iter()
                .flatten()
                .max()
                .unwrap_or(loc.0)
            } else {
                loc.1
            };
            self.check(Send {
                expr: (loc.0, end),
                receiver_end,
                selector: node.message_loc().map(|l| l.start() as usize),
                args: arg_starts(node.arguments(), block_arg),
                end: if paren {
                    node.closing_loc().map(|l| l.start() as usize)
                } else {
                    None
                },
            });
        }
    }

    fn on_index_operator_write(&mut self, node: &IndexOperatorWriteNode<'_>) {
        self.check_index(
            node.receiver(),
            node.opening_loc(),
            node.closing_loc(),
            node.arguments(),
            node.block().map(|b| b.location()),
        );
    }

    fn on_index_or_write(&mut self, node: &IndexOrWriteNode<'_>) {
        self.check_index(
            node.receiver(),
            node.opening_loc(),
            node.closing_loc(),
            node.arguments(),
            node.block().map(|b| b.location()),
        );
    }

    fn on_index_and_write(&mut self, node: &IndexAndWriteNode<'_>) {
        self.check_index(
            node.receiver(),
            node.opening_loc(),
            node.closing_loc(),
            node.arguments(),
            node.block().map(|b| b.location()),
        );
    }

    fn on_index_target(&mut self, node: &IndexTargetNode<'_>) {
        self.check_index(
            Some(node.receiver()),
            node.opening_loc(),
            node.closing_loc(),
            node.arguments(),
            node.block().map(|b| b.location()),
        );
    }
}
