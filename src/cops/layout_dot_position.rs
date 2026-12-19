//! `Layout/DotPosition`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send`/`csend` whose `loc.dot` is
//! `.` or `&.` (not `::`). In Prism those are the `CallNode`s with a call
//! operator, plus the sends Parser builds inside `a.b += 1` / `||=` / `&&=`
//! (`Call{Operator,Or,And}WriteNode`) and `a.b, c = ...` / `rescue => a.b` /
//! `for a.b in` targets (`CallTargetNode`).
//!
//! The receiver is looked at the Parser way: a Prism `CallNode` with a
//! literal block is a `block` node in Parser (not `call_type?`, so its
//! heredoc arguments are not consulted), any other `CallNode` is a send,
//! and a heredoc is a string/xstring node whose opening starts with `<<`
//! (Parser's `loc.heredoc_end` is Prism's `closing_loc`).
//!
//! No tokens: `processed_source[line]` only consults tokens for a file with
//! an `__END__` line, and the dot's line is always before the data section.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, CallTargetNode, Location,
    Node,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/DotPosition";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Leading,
    Trailing,
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DotPosition),
    notes: "Verified, 0 diffs: spec corpus (37 offenses), corpus own config (158), stress \
            EnforcedStyle leading (85) and trailing (20071), Prism 3.4 (85); adversarial \
            (CRLF, binary encoding, heredoc receivers, comments, &., op-assign/multi-assign/ \
            rescue/for targets, l.(), lone-dot lines, directives; Ruby 2.0-3.4, both parsers). \
            -a/-A identical on spec corpus, adversarial, sinatra and rubocop-rspec under both \
            styles. Bridge: EnforcedStyle missing/unknown or not in SupportedStyles.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct DotPosition;

struct Settings {
    style: Style,
}

impl super::NativeCop for DotPosition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let name = match cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) {
            Some(s) => s,
            None => return Err("unsupported EnforcedStyle".into()),
        };
        let style = match name {
            "leading" => Style::Leading,
            "trailing" => Style::Trailing,
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStyles`; let the bridge reproduce that.
        if cop_config.get("SupportedStyles").is_some()
            && !cop_config
                .strings("SupportedStyles")
                .iter()
                .any(|s| s == name)
        {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: file.source,
            style: self.style,
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.walk(file.nodes());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a SourceFile,
    style: Style,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// `heredoc?`: an `any_str_type?` node with a heredoc map; returns the
/// line (0-based) of its `heredoc_end`.
fn heredoc_end_line(src: &SourceFile, node: &Node<'_>) -> Option<usize> {
    let (opening, closing) = match node {
        Node::StringNode { .. } => {
            let n = node.as_string_node().unwrap();
            (n.opening_loc(), n.closing_loc())
        }
        Node::InterpolatedStringNode { .. } => {
            let n = node.as_interpolated_string_node().unwrap();
            (n.opening_loc(), n.closing_loc())
        }
        Node::XStringNode { .. } => {
            let n = node.as_x_string_node().unwrap();
            (Some(n.opening_loc()), Some(n.closing_loc()))
        }
        Node::InterpolatedXStringNode { .. } => {
            let n = node.as_interpolated_x_string_node().unwrap();
            (Some(n.opening_loc()), Some(n.closing_loc()))
        }
        _ => return None,
    };
    let opening = opening?;
    if !opening.as_slice().starts_with(b"<<") {
        return None;
    }
    let closing = closing?;
    Some(src.line_index().line_of(closing.start() as usize))
}

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        self.src.line_index().line_of(byte)
    }

    /// `receiver_end_line` (0-based).
    fn receiver_end_line(&self, receiver: &Node<'_>) -> usize {
        let fallback = self.line(receiver.location().end() as usize);
        if let Some(call) = receiver.as_call_node() {
            // A call with a literal block is a `block` node in Parser.
            if call.block().is_some_and(|b| b.as_block_node().is_some()) {
                return fallback;
            }
            let max = call.arguments().and_then(|args| {
                args.arguments()
                    .iter()
                    .filter_map(|a| heredoc_end_line(self.src, &a))
                    .max()
            });
            return max.unwrap_or(fallback);
        }
        heredoc_end_line(self.src, receiver).unwrap_or(fallback)
    }

    /// `Range#source` as upstream's buffer has it (CRLF as LF).
    fn source(&self, begin: usize, end: usize) -> Vec<u8> {
        if self.src.encoding().is_binary() {
            let raw = &self.src.raw[begin..end];
            let mut out = Vec::with_capacity(raw.len());
            let mut i = 0;
            while i < raw.len() {
                if raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n') {
                    i += 1;
                    continue;
                }
                out.push(raw[i]);
                i += 1;
            }
            out
        } else {
            self.src.text(begin, end).into_owned().into_bytes()
        }
    }

    /// `removed_dot_range`: the dot, or its whole line (with the final
    /// newline) when the line is just the dot.
    fn removed_dot_range(&self, dot: (usize, usize)) -> (usize, usize) {
        let line0 = self.line(dot.0);
        let text = self.src.line_text(line0);
        // Ruby's `String#strip` also strips NUL.
        let stripped = text
            .trim_matches(|c: char| matches!(c, '\0' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' '));
        if stripped != "." {
            return dot;
        }
        // `range_by_whole_lines(dot, include_final_newline: true)`: the
        // line is ASCII, so its buffer length is its byte length; one more
        // buffer character (the LF, a CRLF in the raw source, or a CR the
        // line's `chomp` dropped) clamped to the end of the buffer.
        let raw = &self.src.raw;
        let start = self.src.line_index().line_start(line0);
        let p = start + text.len();
        let end = if raw[p..].starts_with(b"\r\n") {
            p + 2
        } else {
            (p + 1).min(raw.len())
        };
        (start, end)
    }

    fn check(
        &mut self,
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
    ) {
        let (Some(receiver), Some(dot), Some(selector)) = (receiver, dot, selector) else {
            return;
        };
        let dot_text = dot.as_slice();
        if dot_text != b"." && dot_text != b"&." {
            return;
        }
        let dot = range(&dot);
        let selector = range(&selector);
        let receiver_end = receiver.location().end() as usize;

        // `proper_dot_position?`
        let selector_line = self.line(selector.0);
        if selector_line == self.line(receiver_end) {
            return;
        }
        let receiver_line = self.receiver_end_line(&receiver);
        let dot_line = self.line(dot.0);
        if selector_line as isize - receiver_line.max(dot_line) as isize > 1 {
            return;
        }
        let proper = match self.style {
            Style::Leading => dot_line == selector_line,
            Style::Trailing => dot_line != selector_line,
        };
        if proper {
            return;
        }

        if !self.seen.insert(dot) {
            return;
        }
        let dot_src = self.source(dot.0, dot.1);
        let dot_str = String::from_utf8_lossy(&dot_src);
        let message = match self.style {
            Style::Leading => {
                format!("Place the {dot_str} on the next line, together with the method name.")
            }
            Style::Trailing => format!(
                "Place the {dot_str} on the previous line, together with the method call receiver."
            ),
        };

        let dot_range = self.removed_dot_range(dot);
        let edit = match self.style {
            Style::Leading => {
                // gap = dot_range.end..selector.begin; replace their join.
                let gap = (dot_range.1, selector.0);
                let mut replacement = self.source(gap.0, gap.1);
                replacement.extend_from_slice(&dot_src);
                Edit {
                    begin: dot_range.0.min(gap.0),
                    end: dot_range.1.max(gap.1),
                    replacement,
                    replacement_json: None,
                }
            }
            Style::Trailing => {
                let gap = (receiver_end, dot_range.0);
                let mut replacement = dot_src.clone();
                replacement.extend_from_slice(&self.source(gap.0, gap.1));
                Edit {
                    begin: gap.0.min(dot_range.0),
                    end: gap.1.max(dot_range.1),
                    replacement,
                    replacement_json: None,
                }
            }
        };

        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: dot.0,
            end: dot.1,
            correctable: true,
            edits: vec![edit],
            ..Offense::default()
        });
    }
}

impl Checker<'_> {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        use super::nodes::Kind;
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::CallNode => self.at_call(&node.as_call_node().unwrap()),
                Kind::CallOperatorWriteNode => {
                    self.at_call_operator_write(&node.as_call_operator_write_node().unwrap())
                }
                Kind::CallOrWriteNode => {
                    self.at_call_or_write(&node.as_call_or_write_node().unwrap())
                }
                Kind::CallAndWriteNode => {
                    self.at_call_and_write(&node.as_call_and_write_node().unwrap())
                }
                Kind::CallTargetNode => self.at_call_target(&node.as_call_target_node().unwrap()),
                _ => unreachable!(),
            }
        }
    }

    fn at_call(&mut self, node: &CallNode<'_>) {
        // `l.(1)` has no selector: the opening parenthesis stands in.
        let selector = node.message_loc().or_else(|| node.opening_loc());
        self.check(node.receiver(), node.call_operator_loc(), selector);
    }

    fn at_call_operator_write(&mut self, node: &CallOperatorWriteNode<'_>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }

    fn at_call_or_write(&mut self, node: &CallOrWriteNode<'_>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }

    fn at_call_and_write(&mut self, node: &CallAndWriteNode<'_>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }

    fn at_call_target(&mut self, node: &CallTargetNode<'_>) {
        self.check(
            Some(node.receiver()),
            Some(node.call_operator_loc()),
            Some(node.message_loc()),
        );
    }
}
