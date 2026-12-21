//! `Layout/MultilineMethodCallBraceLayout` (rubocop 1.92.3), on Prism's AST.
//!
//! Upstream's `on_send`/`on_csend` call `MultilineLiteralBraceLayout#
//! check_brace_layout`, ported in [`super::mixins::multiline_literal_brace_layout`],
//! after the cop's own `single_line_ignoring_receiver?` skip.
//!
//! Parser's `send`/`csend` nodes with a `loc.begin` (the only ones the cop
//! can report) are Prism's `CallNode`s with a `(` opening: `foo(...)`,
//! `a.b(...)`, `a&.b(...)`, `a.(...)`, `a.[](...)`. An index call
//! `a[...]` has no `loc.begin`/`loc.end` in Parser (no `emit_index`), and
//! the sends inside `a.b += 1`, `a[i] ||= 1` and multiple-assignment
//! targets have no parentheses, so all of those are ignored. `super(...)`
//! and `yield(...)` are not sends, and `->(x) {}` is a `send` without
//! `loc.begin`. The call's Parser range excludes its literal block (the
//! `block` node is the parent), and its arguments (`node.arguments`)
//! include a block-pass `&blk`.
//!
//! The corrector needs each call's Parser parent relation: `chained?` (the
//! receiver of a `send`/`csend`: a `CallNode`, the send inside
//! `a.b += 1`/`a[i] += 1` and their `||=`/`&&=`, or a call target of a
//! multiple assignment), `argument?` (an argument of a `send`, not a
//! `csend`), and for `correct_heredoc_argument_method_chain` the parent
//! send's `loc.dot` and range. It also needs the parenthesised calls in the
//! call's receiver and arguments (`nested_closing_bracket_moved_before_
//! comment?`), collected in pre-order so a call's descendants follow it
//! (its literal block, not a Parser descendant, is visited after them).

use super::mixins::multiline_literal_brace_layout::{
    BraceLayout, Element, Literal, Messages, Style,
};
use super::nodes::{Id, Kind, NodeIndex};
use crate::cops::util;
use crate::offense::Offense;
use ruby_prism::{CallNode, Location, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Layout/MultilineMethodCallBraceLayout";

/// The cop's `*_MESSAGE` constants.
const MESSAGES: Messages = Messages {
    same_line: "Closing method call brace must be on the same line as the last argument when opening brace is on the same line as the first argument.",
    new_line: "Closing method call brace must be on the line after the last argument when opening brace is on a separate line from the first argument.",
    always_new_line: "Closing method call brace must be on the line after the last argument.",
    always_same_line: "Closing method call brace must be on the same line as the last argument.",
};

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineMethodCallBraceLayout),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (26 offenses), 5 repos default (210), new_line/same_line/HeredocMethodCallPosition on 3 repos (up to 47,196), edge cases (CRLF, BOM, tabs, heredocs incl. upstream's heredoc-chain errors, comments, &., blocks, numbered/it, block-pass, forwarding)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineMethodCallBraceLayout;

struct Settings {
    style: Style,
    /// `config.cop_enabled?('Lint/HeredocMethodCallPosition')`.
    heredoc_method_call_position: bool,
}

impl super::NativeCop for MultilineMethodCallBraceLayout {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Settings {
            style: Style::from_config(cop_config)?,
            heredoc_method_call_position: config
                .cop_enabled_in_config("Lint/HeredocMethodCallPosition"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Collector {
            src: &file.source.raw,
            calls: vec![],
            extra: vec![],
            relations: HashMap::new(),
        };
        c.collect(file.nodes());
        let layout = BraceLayout::new(
            file,
            COP_NAME,
            self.style,
            &MESSAGES,
            self.heredoc_method_call_position,
        );
        let mut offenses = vec![];
        // on_send / on_csend
        for (i, (call, extra)) in c.calls.iter().zip(&c.extra).enumerate() {
            // ignored_literal?: single_line_ignoring_receiver? || super
            // (the mixin checks the rest).
            if extra.single_line_ignoring_receiver {
                continue;
            }
            let nested = &c.calls[i + 1..extra.subtree_end];
            let Some(offense) = layout.check_brace_layout(call, nested) else {
                continue;
            };
            // correct_heredoc_argument_method_chain raises for a parent
            // without `loc.dot` (NoMethodError) or one whose chained range
            // holds the node (ClobberingError); the corrector block runs,
            // and the offense is lost, only on a line no directive disables.
            if let Some(error) = extra.chain_error
                && file.enabled_lines(COP_NAME, offense.begin, offense.end)
                && layout.reaches_heredoc_argument_method_chain(call, nested)
            {
                let (line, column) = file.source.line_index().line_col(call.begin);
                let (class, message) = match error {
                    ChainError::NoDot => ("NoMethodError", "undefined method `begin_pos' for nil"),
                    ChainError::Clobbering => (
                        "Parser::ClobberingError",
                        "Parser::Source::TreeRewriter detected clobbering",
                    ),
                };
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: class.into(),
                    message: message.into(),
                });
                continue;
            }
            offenses.push(offense);
        }
        offenses
    }
}

/// How upstream's `correct_heredoc_argument_method_chain` fails for a call.
#[derive(Clone, Copy)]
enum ChainError {
    /// The parent send has no `loc.dot`.
    NoDot,
    /// The parent's chained range (`loc.dot` to its end) holds the node.
    Clobbering,
}

/// What the cop needs about a call besides its [`Literal`].
struct Extra {
    /// `single_line_ignoring_receiver?`: `(` and `)` on one line.
    single_line_ignoring_receiver: bool,
    /// The index after the call's last nested call.
    subtree_end: usize,
    chain_error: Option<ChainError>,
}

/// The Parser parent send of a call: its `loc.dot`, the end of its range
/// and whether the call is its receiver.
#[derive(Clone, Copy)]
struct Parent {
    dot: Option<usize>,
    end: usize,
    receiver: bool,
}

/// `chained?` / `argument?` / `parent` of a call, keyed by its range.
#[derive(Default, Clone, Copy)]
struct Relation {
    chained: bool,
    argument: bool,
    parent: Option<Parent>,
}

/// Every parenthesised call in the file, in pre-order.
struct Collector<'pr, 's> {
    src: &'s [u8],
    calls: Vec<Literal<'pr>>,
    extra: Vec<Extra>,
    relations: HashMap<(usize, usize), Relation>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// `loc.dot`'s start, if any.
fn dot_of(l: Option<Location<'_>>) -> Option<usize> {
    l.map(|d| d.start() as usize)
}

fn loc_range(l: Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// `first_argument.str_type? && first_argument.heredoc?`: a heredoc
/// without interpolation whose body is one line (Parser makes a `dstr` of
/// one `str` per line otherwise, and of none for an empty body; a `\`
/// line continuation joins lines unless the heredoc is single-quoted).
/// Prism splits a squiggly heredoc with continuations into the string
/// parts of an `InterpolatedStringNode`.
fn str_heredoc(src: &[u8], node: &Node<'_>) -> bool {
    let (open, body) = if let Some(s) = node.as_string_node() {
        let Some(open) = s.opening_loc() else {
            return false;
        };
        (open, loc_range(s.content_loc()))
    } else if let Some(s) = node.as_interpolated_string_node() {
        let Some(open) = s.opening_loc() else {
            return false;
        };
        let parts = s.parts();
        if parts.iter().any(|p| p.as_string_node().is_none()) {
            return false;
        }
        match (parts.iter().next(), parts.iter().last()) {
            (Some(first), Some(last)) => (open, (range(&first).0, range(&last).1)),
            _ => return false,
        }
    } else {
        return false;
    };
    let open = open.as_slice();
    if !open.starts_with(b"<<") {
        return false;
    }
    let raw = &src[body.0..body.1];
    let quoted = open.contains(&b'\'');
    let lines = raw
        .iter()
        .enumerate()
        .filter(|&(i, &b)| {
            if b != b'\n' {
                return false;
            }
            if quoted {
                return true;
            }
            let mut j = i;
            if j > 0 && raw[j - 1] == b'\r' {
                j -= 1;
            }
            let backslashes = raw[..j].iter().rev().take_while(|&&c| c == b'\\').count();
            backslashes % 2 == 0
        })
        .count();
    lines == 1
}

impl<'pr> Collector<'pr, '_> {
    /// The node is the receiver of a `send`/`csend` (`chained?`).
    fn receiver(&mut self, node: Option<Node<'_>>, dot: Option<usize>, end: usize) {
        if let Some(n) = node
            && n.as_call_node().is_some()
        {
            let r = self.relations.entry(range(&n)).or_default();
            r.chained = true;
            r.parent = Some(Parent {
                dot,
                end,
                receiver: true,
            });
        }
    }

    /// The nodes are the arguments of a `send` (`argument?`) or a `csend`.
    fn arguments(
        &mut self,
        args: Option<ruby_prism::ArgumentsNode<'_>>,
        csend: bool,
        dot: Option<usize>,
        end: usize,
    ) {
        for n in args.iter().flat_map(|a| a.arguments().iter()) {
            if n.as_call_node().is_some() {
                let r = self.relations.entry(range(&n)).or_default();
                r.argument = !csend;
                r.parent = Some(Parent {
                    dot,
                    end,
                    receiver: false,
                });
            }
        }
    }

    /// Records a parenthesised call (`on_send` for it) and returns its index.
    fn push(&mut self, node: &CallNode<'pr>, rel: Relation) -> Option<usize> {
        let open = node.opening_loc().map(loc_range)?;
        if &self.src[open.0..open.1] != b"(" {
            return None;
        }
        let close = node.closing_loc().map(loc_range);
        let (begin, end) = util::send_range(node);
        // children(node): node.arguments, a block-pass included.
        let mut children: Vec<Element<'pr>> = node
            .arguments()
            .iter()
            .flat_map(|a| a.arguments().iter())
            .map(|e| {
                let (b, e2) = range(&e);
                Element {
                    begin: b,
                    end: e2,
                    node: e,
                }
            })
            .collect();
        if let Some(b) = node.block()
            && b.as_block_argument_node().is_some()
        {
            let (bb, be) = range(&b);
            children.push(Element {
                begin: bb,
                end: be,
                node: b,
            });
        }
        // use_heredoc_argument_method_chain?(node.parent)
        let mut chain = None;
        let mut chain_error = None;
        if let Some(p) = rel.parent
            && children
                .first()
                .is_some_and(|f| str_heredoc(self.src, &f.node))
        {
            match p.dot {
                None => chain_error = Some(ChainError::NoDot),
                Some(_) if !p.receiver => chain_error = Some(ChainError::Clobbering),
                Some(dot) => chain = Some((dot, p.end)),
            }
        }
        let single_line_ignoring_receiver =
            close.is_some_and(|(cb, _)| !self.src[open.1..cb].contains(&b'\n'));
        let descendants = node.receiver().into_iter().collect();
        let i = self.calls.len();
        self.calls.push(Literal {
            begin,
            end,
            open: Some(open),
            close,
            children,
            descendants,
            chained: rel.chained,
            argument: rel.argument,
            heredoc_argument_method_chain: chain,
        });
        self.extra.push(Extra {
            single_line_ignoring_receiver,
            subtree_end: i + 1,
            chain_error,
        });
        Some(i)
    }
}

impl<'pr> Collector<'pr, '_> {
    /// The callbacks, in walk order.
    fn collect(&mut self, nodes: &NodeIndex<'pr>) {
        // Each recorded call's id, and where its Parser descendants end: its
        // literal block, if any, is its parent instead.
        let mut ids: Vec<Id> = vec![];
        let mut bounds: Vec<Id> = vec![];
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::CallNode => {
                    let node = node.as_call_node().unwrap();
                    if self.on_send(&node).is_some() {
                        ids.push(id);
                        bounds.push(descendants_end(nodes, id, &node));
                    }
                }
                Kind::CallOperatorWriteNode => {
                    let node = node.as_call_operator_write_node().unwrap();
                    let end = node.message_loc().map_or(0, |m| m.end() as usize);
                    self.receiver(node.receiver(), dot_of(node.call_operator_loc()), end);
                }
                Kind::CallOrWriteNode => {
                    let node = node.as_call_or_write_node().unwrap();
                    let end = node.message_loc().map_or(0, |m| m.end() as usize);
                    self.receiver(node.receiver(), dot_of(node.call_operator_loc()), end);
                }
                Kind::CallAndWriteNode => {
                    let node = node.as_call_and_write_node().unwrap();
                    let end = node.message_loc().map_or(0, |m| m.end() as usize);
                    self.receiver(node.receiver(), dot_of(node.call_operator_loc()), end);
                }
                Kind::CallTargetNode => {
                    let node = node.as_call_target_node().unwrap();
                    let end = node.message_loc().end() as usize;
                    self.receiver(
                        Some(node.receiver()),
                        Some(node.call_operator_loc().start() as usize),
                        end,
                    );
                }
                Kind::IndexOperatorWriteNode => {
                    let node = node.as_index_operator_write_node().unwrap();
                    let end = node.closing_loc().end() as usize;
                    let dot = dot_of(node.call_operator_loc());
                    self.receiver(node.receiver(), dot, end);
                    self.arguments(node.arguments(), node.is_safe_navigation(), dot, end);
                }
                Kind::IndexOrWriteNode => {
                    let node = node.as_index_or_write_node().unwrap();
                    let end = node.closing_loc().end() as usize;
                    let dot = dot_of(node.call_operator_loc());
                    self.receiver(node.receiver(), dot, end);
                    self.arguments(node.arguments(), node.is_safe_navigation(), dot, end);
                }
                Kind::IndexAndWriteNode => {
                    let node = node.as_index_and_write_node().unwrap();
                    let end = node.closing_loc().end() as usize;
                    let dot = dot_of(node.call_operator_loc());
                    self.receiver(node.receiver(), dot, end);
                    self.arguments(node.arguments(), node.is_safe_navigation(), dot, end);
                }
                Kind::IndexTargetNode => {
                    let node = node.as_index_target_node().unwrap();
                    let end = node.closing_loc().end() as usize;
                    self.receiver(Some(node.receiver()), None, end);
                    self.arguments(node.arguments(), false, None, end);
                }
                _ => {}
            }
        }
        for (i, bound) in bounds.into_iter().enumerate() {
            self.extra[i].subtree_end = ids.partition_point(|&x| x < bound);
        }
    }

    fn on_send(&mut self, node: &CallNode<'pr>) -> Option<usize> {
        let rel = self
            .relations
            .remove(&range(&node.as_node()))
            .unwrap_or_default();
        let send_end = util::send_range(node).1;
        let dot = dot_of(node.call_operator_loc());
        self.receiver(node.receiver(), dot, send_end);
        self.arguments(node.arguments(), node.is_safe_navigation(), dot, send_end);
        self.push(node, rel)
    }
}

/// Where call `id`'s Parser descendants end: the receiver and arguments (a
/// block-pass included) are the send's descendants; a literal block, the
/// call's last child, is its parent.
fn descendants_end(nodes: &NodeIndex<'_>, id: Id, node: &CallNode<'_>) -> Id {
    let end = nodes.subtree(id).end;
    if node.block().is_some_and(|b| b.as_block_node().is_some()) {
        let blocks = nodes.ids_of(Kind::BlockNode);
        let from = blocks.partition_point(|&b| b <= id);
        if let Some(&b) = blocks[from..]
            .iter()
            .take_while(|&&b| b < end)
            .find(|&&b| nodes.parent(b) == Some(id))
        {
            return b;
        }
    }
    end
}
