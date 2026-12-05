//! `MultilineElementIndentation` (rubocop 1.92.3), shared by
//! `Layout/FirstHashElementIndentation` and
//! `Layout/FirstArrayElementIndentation`, with `Alignment`'s
//! `configured_indentation_width`.
//!
//! The cop keeps `ignored_nodes`, `current_offense_locations` and the
//! offenses; this module gives the parts both cops compute the same way:
//! [`each_argument_node`] (the literals an `on_send` checks against its
//! parenthesis), [`indent_base`] (with the parent pairs from
//! [`parent_pairs`]) and [`check_first`]'s column delta.

use crate::config::{Config, CopConfig, Value};
use crate::cops::util::{column, is_space, line_start_of, line0};
use crate::source::SourceFile;
use ruby_prism::{CallNode, HashNode, Node, ParseResult, Visit};
use std::collections::HashMap;

/// `EnforcedStyle`, with `brace_alignment_style` (`align_braces` for
/// hashes, `align_brackets` for arrays) as `AlignBrackets`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    SpecialInsideParentheses,
    Consistent,
    AlignBrackets,
}

/// The literal kind a cop checks (`each_argument_node(node, type)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Literal {
    Hash,
    Array,
}

impl Literal {
    fn matches(self, node: &Node<'_>) -> bool {
        match self {
            Literal::Hash => node.as_hash_node().is_some(),
            Literal::Array => node.as_array_node().is_some(),
        }
    }
}

/// What the expected column is measured from (`indent_base`'s type).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IndentBase {
    LeftBraceOrBracket,
    FirstColumnAfterLeftParenthesis,
    ParentHashKey,
    StartOfLine,
}

/// The `pair` a literal is the key or value of, as `indent_base` reads it.
#[derive(Clone, Copy, Debug)]
pub struct ParentPair {
    /// `pair.loc.column`.
    column: i64,
    /// `key_and_value_begin_on_same_line?(pair)`.
    key_and_value_same_line: bool,
    /// `right_sibling_begins_on_subsequent_line?(pair)`.
    right_sibling_on_later_line: bool,
}

/// Every literal of `kind` that is a pair's key or value, by its start,
/// with that pair (Prism `AssocNode`s live only in hash elements).
pub fn parent_pairs(
    src: &SourceFile,
    parse: &ParseResult<'_>,
    kind: Literal,
) -> HashMap<usize, ParentPair> {
    let mut v = ParentPairs {
        src,
        kind,
        map: HashMap::new(),
    };
    v.visit(&parse.node());
    v.map
}

struct ParentPairs<'s> {
    src: &'s SourceFile,
    kind: Literal,
    map: HashMap<usize, ParentPair>,
}

impl ParentPairs<'_> {
    fn elements(&mut self, elements: &ruby_prism::NodeList<'_>) {
        let elems: Vec<Node<'_>> = elements.iter().collect();
        for (i, e) in elems.iter().enumerate() {
            let Some(pair) = e.as_assoc_node() else {
                continue;
            };
            let (key, value) = (pair.key(), pair.value());
            let candidates = [&key, &value];
            if !candidates.iter().any(|n| self.kind.matches(n)) {
                continue;
            }
            let src = self.src;
            let loc = pair.location();
            let last_line = line0(src, loc.end() as usize);
            let info = ParentPair {
                column: column(src, loc.start() as usize) as i64,
                key_and_value_same_line: line0(src, key.location().start() as usize)
                    == line0(src, value.location().start() as usize),
                right_sibling_on_later_line: elems
                    .get(i + 1)
                    .is_some_and(|n| last_line < line0(src, n.location().start() as usize)),
            };
            for n in candidates {
                if self.kind.matches(n) {
                    self.map.insert(n.location().start() as usize, info);
                }
            }
        }
    }
}

impl<'pr> Visit<'pr> for ParentPairs<'_> {
    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        self.elements(&node.elements());
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.elements(&node.elements());
        ruby_prism::visit_keyword_hash_node(self, node);
    }
}

/// `each_argument_node(node, type)`: the `(` of a call with a Parser
/// `loc.begin`, and the literals of `kind` among its arguments and their
/// descendants (`on_node(type, arg, :send)`, in Parser pre-order) whose
/// opening is on the parenthesis's line. The caller checks each one unless
/// it is ignored, then ignores it.
pub fn each_argument_node<'pr>(
    src: &SourceFile,
    call: &CallNode<'pr>,
    kind: Literal,
) -> Option<(usize, Vec<Node<'pr>>)> {
    let open = call.opening_loc().filter(|l| l.as_slice() == b"(")?;
    let paren = open.start() as usize;
    let mut walker = ArgumentWalker {
        kind,
        found: vec![],
    };
    if let Some(args) = call.arguments() {
        for a in args.arguments().iter() {
            walker.visit(&a);
        }
    }
    if let Some(b) = call
        .block()
        .filter(|b| b.as_block_argument_node().is_some())
    {
        walker.visit(&b);
    }
    let paren_line = line0(src, paren);
    let found = walker
        .found
        .into_iter()
        .filter(|n| opening(n).is_some_and(|o| line0(src, o) == paren_line))
        .collect();
    Some((paren, found))
}

/// The start of a literal's `loc.begin`, if it has one.
fn opening(node: &Node<'_>) -> Option<usize> {
    if let Some(h) = node.as_hash_node() {
        return Some(h.opening_loc().start() as usize);
    }
    node.as_array_node()
        .and_then(|a| a.opening_loc())
        .map(|l| l.start() as usize)
}

/// `on_node(type, sexp, :send)` over Prism: a Parser `send` (a call
/// without `&.`, and the call inside `a.b += 1` and friends or a multiple
/// assignment target) is not looked into, but a literal block around it
/// is; `match_with_lvasgn` is not a `send`.
struct ArgumentWalker<'pr> {
    kind: Literal,
    found: Vec<Node<'pr>>,
}

impl<'pr> Visit<'pr> for ArgumentWalker<'pr> {
    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        if self.kind == Literal::Hash {
            self.found.push(node.as_node());
        }
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        if self.kind == Literal::Array {
            self.found.push(node.as_node());
        }
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_call_node(self, node);
        }
        // `(block (send ...) args body)`: the block's parameters and body.
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.visit_block_node(&b);
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_call_operator_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_call_and_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_call_or_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_index_operator_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_index_and_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_index_or_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        if node.is_safe_navigation() {
            ruby_prism::visit_call_target_node(self, node);
        }
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        if node.is_safe_navigation() {
            ruby_prism::visit_index_target_node(self, node);
        }
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `(match_with_lvasgn regexp value)`.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        if let Some(a) = call.arguments() {
            for n in a.arguments().iter() {
                self.visit(&n);
            }
        }
    }
}

/// `left_brace.source_line =~ /\S/`.
fn start_of_line_column(src: &SourceFile, byte: usize) -> i64 {
    let start = line_start_of(src, byte);
    src.raw[start..]
        .iter()
        .take_while(|&&b| is_space(b))
        .count() as i64
}

/// `indent_base(left_brace, first, left_parenthesis)`; `has_first` is
/// `!first.nil?` (the parent check then always finds the literal itself).
pub fn indent_base(
    src: &SourceFile,
    style: Style,
    left_brace: usize,
    has_first: bool,
    parent: Option<&ParentPair>,
    left_paren: Option<usize>,
) -> (i64, IndentBase) {
    if style == Style::AlignBrackets {
        return (
            column(src, left_brace) as i64,
            IndentBase::LeftBraceOrBracket,
        );
    }
    if let Some(pair) = parent.filter(|_| has_first)
        && pair.key_and_value_same_line
        && pair.right_sibling_on_later_line
    {
        return (pair.column, IndentBase::ParentHashKey);
    }
    if let Some(p) = left_paren
        && style == Style::SpecialInsideParentheses
    {
        return (
            column(src, p) as i64 + 1,
            IndentBase::FirstColumnAfterLeftParenthesis,
        );
    }
    (
        start_of_line_column(src, left_brace),
        IndentBase::StartOfLine,
    )
}

/// `check_first`: the column delta for the first element starting at
/// `first` (no offense when 0) and the base it was measured from.
#[allow(clippy::too_many_arguments)]
pub fn check_first(
    src: &SourceFile,
    style: Style,
    width: i64,
    first: usize,
    left_brace: usize,
    parent: Option<&ParentPair>,
    left_paren: Option<usize>,
    offset: i64,
) -> (i64, IndentBase) {
    let actual = column(src, first) as i64;
    let (base, ty) = indent_base(src, style, left_brace, true, parent, left_paren);
    (base + width + offset - actual, ty)
}

/// `configured_indentation_width` (`Alignment`):
/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
/// Anything but an integer is unsupported (upstream's `format('%d', ...)`
/// would raise or convert).
pub fn configured_indentation_width(
    cop_config: &CopConfig,
    config: &Config,
) -> Result<i64, String> {
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) => return Ok(*i),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}
