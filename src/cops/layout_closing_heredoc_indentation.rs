//! `Layout/ClosingHeredocIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), on every heredoc (`str`/`dstr`/`xstr` with a
//! `Heredoc` map, via the `Heredoc` mixin), skips plain `<<` heredocs and
//! compares the leading spaces of the opening's line with those of the
//! terminator's line. When they differ and the heredoc is neither an
//! argument (of a `send`) nor a receiver (of a `send`/`csend`) whose
//! outermost enclosing `send` chain starts on a line indented like the
//! terminator, it flags `heredoc_end` and replaces it with the terminator
//! line re-indented to the opening's indentation. No tokens are used.
//!
//! Parser-vs-Prism mapping:
//!
//! * `heredoc?` = a String/InterpolatedString/XString/InterpolatedXString
//!   node whose opening starts with `<<`; the heredoc type is the opening's
//!   `<<`, `<<-` or `<<~`.
//! * `heredoc_end` (the terminator line with its indentation, without the
//!   line break) = Prism's `closing_loc` minus its trailing `\n`/`\r\n`.
//! * Parser parents: a CallNode is a `send` (`csend` with `&.`) whose
//!   children are its receiver and the nodes of its ArgumentsNode (which
//!   has no Parser node); with a literal block its parent is the `block`.
//!   The receiver and index arguments of Call/Index `OperatorWrite`/
//!   `OrWrite`/`AndWrite` and `TargetNode`s sit in a reconstructed `send`
//!   whose parent is the `op_asgn`/`mlhs`. The CallNode of a MatchWriteNode
//!   is not a `send` (`match_with_lvasgn`). Every other node is some other
//!   Parser node.
//! * `source_line` / `indent_level`: the line's text (as Parser's buffer
//!   holds it) and its count of leading spaces.

use super::nodes::{Id, Kind, NodeIndex};
use super::util::line0;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Layout/ClosingHeredocIndentation";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ClosingHeredocIndentation),
    notes: "0 diffs incl. edits: spec corpus (11 files, 2 offenses), 4 edge files (43 offenses incl. CRLF, Latin-1, op-assign/csend/match_with_lvasgn parents) and all 10 corpus variants (858 offenses); -a/-A native autocorrect 0 diffs (edge and corpus)",
};

pub struct ClosingHeredocIndentation;

pub struct Cfg;

impl super::NativeCop for ClosingHeredocIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let mut w = Walker {
            src: file.source,
            legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
            stack: vec![],
            offenses: vec![],
        };
        let nodes = file.nodes();
        let ids = nodes.ids_of_any(&[
            Kind::StringNode,
            Kind::InterpolatedStringNode,
            Kind::XStringNode,
            Kind::InterpolatedXStringNode,
        ]);
        for id in ids {
            // The old walk checked heredocs in the enter hooks.
            if nodes.entered(id) {
                w.on_heredoc(nodes, id);
            }
        }
        w.offenses
    }
}

type Range = (usize, usize);

fn range(l: &Location<'_>) -> Range {
    (l.start() as usize, l.end() as usize)
}

/// What a Prism branch node on the walk's stack is in Parser's AST.
enum Frame {
    /// Not a node in Parser's AST (its children belong to the enclosing node).
    Transparent,
    /// A Parser node other than a `send`/`csend`.
    Other,
    /// A CallNode: a `send`/`csend`.
    Call(Send),
    /// An op-assign or assignment target holding a reconstructed `send`
    /// (`recv.meth`, `recv[args]`) whose parent is the assignment.
    Write(Send),
}

struct Send {
    /// The Prism node's range.
    range: Range,
    /// Start of the Parser `send`.
    start: usize,
    csend: bool,
    /// The call has a literal block: Parser's parent of the `send` is the
    /// `block`.
    literal_block: bool,
    receiver: Option<Range>,
    args: Vec<Range>,
}

impl Send {
    fn has_child(&self, r: Range) -> bool {
        self.receiver == Some(r) || self.args.contains(&r)
    }
}

/// A child's Parser parent.
enum Parent<'s> {
    Other,
    Send {
        send: &'s Send,
        /// Stack index of the CallNode frame; `None` for a reconstructed
        /// `send` (whose parent is an assignment).
        frame: Option<usize>,
        receiver: bool,
    },
}

fn args_of(args: Option<ruby_prism::ArgumentsNode<'_>>) -> Vec<Range> {
    args.map(|a| a.arguments().iter().map(|n| range(&n.location())).collect())
        .unwrap_or_default()
}

fn write_send(
    loc: Location<'_>,
    receiver: Option<Node<'_>>,
    csend: bool,
    args: Vec<Range>,
) -> Frame {
    let receiver = receiver.map(|r| range(&r.location()));
    Frame::Write(Send {
        range: range(&loc),
        start: receiver.map_or(loc.start() as usize, |r| r.0),
        csend,
        literal_block: false,
        receiver,
        args,
    })
}

/// `regexp =~ arg` with a static regexp literal on the left: Parser's
/// `match_op` builds a `match_with_lvasgn`, not a `send` (with or without
/// named captures; Prism only makes a MatchWriteNode with them). Parser
/// before Ruby 3.3 also treats a regexp interpolating only string literals
/// (`/#{"a"}/`) as static.
fn match_with_lvasgn(c: &ruby_prism::CallNode<'_>, legacy_static_regexp: bool) -> bool {
    if c.name().as_slice() != b"=~" || c.call_operator_loc().is_some() {
        return false;
    }
    match c.receiver() {
        Some(r) if r.as_regular_expression_node().is_some() => true,
        Some(r) => {
            legacy_static_regexp
                && r.as_interpolated_regular_expression_node()
                    .is_some_and(|re| {
                        re.parts().iter().all(|p| {
                            p.as_string_node().is_some()
                                || p.as_embedded_statements_node().is_some_and(|e| {
                                    e.statements().is_none_or(|s| {
                                        s.body().iter().all(|b| b.as_string_node().is_some())
                                    })
                                })
                        })
                    })
        }
        None => false,
    }
}

fn frame_of(node: &Node<'_>, legacy_static_regexp: bool) -> Frame {
    if let Some(c) = node.as_call_node() {
        if match_with_lvasgn(&c, legacy_static_regexp) {
            return Frame::Other;
        }
        return Frame::Call(Send {
            range: range(&c.location()),
            start: c.location().start() as usize,
            csend: c.is_safe_navigation(),
            literal_block: c.block().is_some_and(|b| b.as_block_node().is_some()),
            receiver: c.receiver().map(|r| range(&r.location())),
            args: args_of(c.arguments()),
        });
    }
    if let Some(n) = node.as_call_operator_write_node() {
        return write_send(n.location(), n.receiver(), n.is_safe_navigation(), vec![]);
    }
    if let Some(n) = node.as_call_or_write_node() {
        return write_send(n.location(), n.receiver(), n.is_safe_navigation(), vec![]);
    }
    if let Some(n) = node.as_call_and_write_node() {
        return write_send(n.location(), n.receiver(), n.is_safe_navigation(), vec![]);
    }
    if let Some(n) = node.as_call_target_node() {
        return write_send(
            n.location(),
            Some(n.receiver()),
            n.is_safe_navigation(),
            vec![],
        );
    }
    if let Some(n) = node.as_index_operator_write_node() {
        let args = args_of(n.arguments());
        return write_send(n.location(), n.receiver(), n.is_safe_navigation(), args);
    }
    if let Some(n) = node.as_index_or_write_node() {
        let args = args_of(n.arguments());
        return write_send(n.location(), n.receiver(), n.is_safe_navigation(), args);
    }
    if let Some(n) = node.as_index_and_write_node() {
        let args = args_of(n.arguments());
        return write_send(n.location(), n.receiver(), n.is_safe_navigation(), args);
    }
    if let Some(n) = node.as_index_target_node() {
        let args = args_of(n.arguments());
        return write_send(
            n.location(),
            Some(n.receiver()),
            n.is_safe_navigation(),
            args,
        );
    }
    if node.as_arguments_node().is_some() {
        return Frame::Transparent;
    }
    Frame::Other
}

/// The heredoc's opening and `heredoc_end`, when `node` is a heredoc.
fn heredoc(node: &Node<'_>, src: &[u8]) -> Option<(Range, Range)> {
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
    if heredoc_type(open.as_slice()) == Some(b"<<") {
        return None;
    }
    let (begin, mut end) = range(&close);
    if end > begin && src[end - 1] == b'\n' {
        end -= 1;
        if end > begin && src[end - 1] == b'\r' {
            end -= 1;
        }
    }
    Some((range(&open), (begin, end)))
}

/// `heredoc_type`: the first capture of `/(<<[~-]?)['"`]?([^'"`]+)['"`]?/`
/// matched against the opening (so `<<~''` reads as `<<`, and `<<""` as no
/// match, which upstream does not treat as a simple heredoc).
fn heredoc_type(s: &[u8]) -> Option<&[u8]> {
    let quote = |b: u8| matches!(b, b'\'' | b'"' | b'`');
    // `['"`]?([^'"`]+)` matching at `i`.
    let rest = |i: usize| match s.get(i) {
        Some(&b) if !quote(b) => true,
        Some(_) => s.get(i + 1).is_some_and(|&b| !quote(b)),
        None => false,
    };
    (0..s.len().saturating_sub(1)).find_map(|p| {
        if &s[p..p + 2] != b"<<" {
            return None;
        }
        if matches!(s.get(p + 2), Some(b'~' | b'-')) && rest(p + 3) {
            return Some(&s[p..p + 3]);
        }
        rest(p + 2).then(|| &s[p..p + 2])
    })
}

/// `indent_level`: the line's leading spaces.
fn indent_level(line: &str) -> usize {
    line.bytes().take_while(|&b| b == b' ').count()
}

/// Ruby's `String#strip` (whitespace and NUL).
fn strip(s: &str) -> &str {
    s.trim_matches(|c: char| matches!(c, '\0' | ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
}

struct Walker<'a> {
    src: &'a SourceFile,
    legacy_static_regexp: bool,
    stack: Vec<Frame>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// The Parser parent of the child at `r` of the stack frames up to
    /// (excluding) `top`.
    fn parent(&self, top: usize, r: Range) -> Parent<'_> {
        let mut i = top;
        while i > 0 {
            i -= 1;
            match &self.stack[i] {
                Frame::Transparent => continue,
                Frame::Other => return Parent::Other,
                Frame::Call(s) => {
                    return Parent::Send {
                        send: s,
                        frame: Some(i),
                        receiver: s.receiver == Some(r),
                    };
                }
                Frame::Write(s) => {
                    if s.has_child(r) {
                        return Parent::Send {
                            send: s,
                            frame: None,
                            receiver: s.receiver == Some(r),
                        };
                    }
                    return Parent::Other;
                }
            }
        }
        Parent::Other
    }

    /// `find_node_used_heredoc_argument`: from a `send`, up through `send`
    /// parents; returns the start of the last one.
    fn outermost_send_start<'s>(&'s self, mut send: &'s Send, mut frame: Option<usize>) -> usize {
        loop {
            // A reconstructed `send`'s parent is an assignment, a call with
            // a literal block's is the `block`.
            let Some(i) = frame.filter(|_| !send.literal_block) else {
                return send.start;
            };
            match self.parent(i, send.range) {
                Parent::Send {
                    send: p, frame: pf, ..
                } if !p.csend => {
                    send = p;
                    frame = pf;
                }
                _ => return send.start,
            }
        }
    }

    fn line_text(&self, byte: usize) -> String {
        self.src.line_text(line0(self.src, byte)).into_owned()
    }

    fn on_heredoc(&mut self, nodes: &NodeIndex<'_>, id: Id) {
        let node = nodes.node(id);
        let raw = &self.src.raw[..];
        let Some((open, end)) = heredoc(node, raw) else {
            return;
        };
        let opening = self.line_text(open.0);
        let closing = self.line_text(end.0);
        let opening_indent = indent_level(&opening);
        let closing_indent = indent_level(&closing);
        if opening_indent == closing_indent {
            return;
        }
        // The old walk's stack: a frame for each branch node the enter
        // hooks saw, outermost first.
        let mut chain: Vec<Id> = nodes.ancestors(id).filter(|&a| nodes.entered(a)).collect();
        chain.reverse();
        self.stack = chain
            .into_iter()
            .map(|a| frame_of(nodes.node(a), self.legacy_static_regexp))
            .collect();
        let top = self.stack.len();
        let (argument, correct) = match self.parent(top, range(&node.location())) {
            Parent::Send {
                send,
                frame,
                receiver,
            } => {
                let argument = !send.csend && !receiver;
                // `argument? || chained?`: an argument of a `send`, or the
                // receiver of a `send`/`csend`.
                let start = if argument || receiver {
                    Some(self.outermost_send_start(send, frame))
                } else {
                    None
                };
                (argument, start)
            }
            Parent::Other => (false, None),
        };
        if let Some(start) = correct
            && indent_level(&self.line_text(start)) == closing_indent
        {
            return;
        }
        let (closing_s, opening_s) = (strip(&closing), strip(&opening));
        let message = if argument {
            format!(
                "`{closing_s}` is not aligned with `{opening_s}` or beginning of method definition."
            )
        } else {
            format!("`{closing_s}` is not aligned with `{opening_s}`.")
        };
        // `closing_text.gsub(/^\s{closing_indent}/, ...)` on the terminator
        // line, which `heredoc_end` spans from its first byte.
        let mut replacement = vec![b' '; opening_indent];
        self.src
            .buffer_bytes(end.0 + closing_indent, end.1, &mut replacement);
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            end.0,
            end.1,
            Some(vec![Edit {
                begin: end.0,
                end: end.1,
                replacement,
                replacement_json: None,
            }]),
        );
        o.correctable = true;
        self.offenses.push(o);
    }
}
