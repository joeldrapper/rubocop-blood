//! `Layout/HeredocArgumentClosingParenthesis`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), on every `send`/`csend`, finds the first
//! argument that is a heredoc, a `<<~X.meth` send ending before the
//! heredoc's terminator, or a hash with such a value, and walks up Parser's
//! parents from that argument to the first `call_type?` node that has it
//! (by `==`) among its arguments, has `(`, and closes on a line other than
//! the argument's last line, stopping at a heredoc or at a block entered
//! from its arguments or body. That call's `)` is the offense unless: the
//! original call has an ancestor whose `loc.end` is `end` (so nothing in a
//! `def`, `class`, `do ... end` block, `if ... end` and the like is ever
//! reported), the text after `)` on its line cannot start a line, the last
//! argument's `loc.end` is the character right before `)`, or there is
//! code between the last heredoc terminator of either call's arguments and
//! its `)` (which also requires the original call to have parentheses).
//!
//! Parser-vs-Prism mapping:
//!
//! * The walk keeps a stack of Prism ancestors. Wrappers Prism adds
//!   (`ArgumentsNode`, `StatementsNode`) are not on it and Parser's
//!   intermediate nodes that are never calls with parentheses (the `send`
//!   of an op-assign target) are missing from it; neither can stop the
//!   walk. A Prism `CallNode` with a literal block is Parser's `send`
//!   inside a `block` whose `send_node` is the child the walk came from, so
//!   that block is transparent; reaching a `BlockNode` or `LambdaNode`
//!   means coming from its parameters or body, a boundary. `MatchWriteNode`'s
//!   `=~` call is not a Parser node.
//! * `loc.begin`/`loc.end` of a send = `(`/`)`; an index call's `[`/`]`
//!   are not (`emit_index` is off: `send_index_map` has neither).
//! * Parser's arguments include a block-pass (`&blk`).
//! * `heredoc?` = a String/InterpolatedString/XString/InterpolatedXString
//!   node whose opening starts with `<<`; its range is the opening, as in
//!   Parser. `heredoc_end.end_pos` = Prism's `closing_loc` end minus the
//!   line break.
//! * The "ancestor with `end`" test includes the `block` Parser wraps
//!   around a call with a `do ... end` block (the call itself or any call
//!   on the stack), and the `end` keywords of def/class/module/sclass,
//!   if/unless, case, while/until, for, begin and lambda.
//!
//! The correction makes upstream's calls one for one: remove the `)` (from
//! the preceding line break when its line is only `)`, up to 20 spaces, a
//! comma and spaces; through a comma right after it), insert `)` after the
//! last argument, remove an "internal" trailing comma (the first comma
//! after the last argument, when it comes before the first line break),
//! and for an "external" comma (after up to 20 spaces) remove it and insert
//! `,` after the last argument. Upstream's quirks are kept (the trailing
//! spaces of a removed `),  ` line join the heredoc terminator's line).
//! A clobbering corrector call is reported as upstream's
//! `Parser::ClobberingError`, with the offense dropped.

use super::util::{
    is_space, line_end_of, line_start_of, line0, parser_args, parser_sexp, send_range,
};
use crate::config::{Config, CopConfig};
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{BlockNode, CallNode, Location, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/HeredocArgumentClosingParenthesis";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&HeredocArgumentClosingParenthesis),
    notes: "",
};

const MSG: &str = "Put the closing parenthesis for a method call with a HEREDOC parameter on the \
                   same line as the HEREDOC opening.";

pub struct HeredocArgumentClosingParenthesis;

pub struct Cfg;

impl super::NativeCop for HeredocArgumentClosingParenthesis {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            src: file.source,
            raw: &file.source.raw[..],
            stack: vec![],
            offenses: vec![],
            seen: HashSet::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

fn range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn node_range(n: &Node<'_>) -> (usize, usize) {
    range(&n.location())
}

/// The same Prism node (kind and range).
fn same_node(a: &Node<'_>, b: &Node<'_>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b) && node_range(a) == node_range(b)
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

/// `extract_heredoc` is truthy.
fn extract_heredoc(node: &Node<'_>, src: &[u8]) -> bool {
    if heredoc_end(node, src).is_some() {
        return true;
    }
    if let Some(call) = node.as_call_node() {
        // single_line_send_with_heredoc_receiver?: `send_type?` (not `&.`,
        // not wrapped in a `block`).
        if call.is_safe_navigation() || call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return false;
        }
        return call
            .receiver()
            .and_then(|r| heredoc_end(&r, src))
            .is_some_and(|he| he > send_range(&call).1);
    }
    let elements = if let Some(h) = node.as_hash_node() {
        h.elements()
    } else if let Some(h) = node.as_keyword_hash_node() {
        h.elements()
    } else {
        return false;
    };
    elements
        .iter()
        .filter_map(|e| e.as_assoc_node())
        .any(|pair| extract_heredoc(&pair.value(), src))
}

/// `(`/`)` of a call with parentheses (Parser's `loc.begin`/`loc.end`).
fn parens(call: &CallNode<'_>) -> Option<(usize, usize)> {
    let open = call.opening_loc()?;
    if open.as_slice() != b"(" {
        return None;
    }
    Some(range(&call.closing_loc()?))
}

/// The Parser `block` a call (or `super`/`zsuper`) is wrapped in.
fn literal_block<'pr>(node: &Node<'pr>) -> Option<BlockNode<'pr>> {
    let block = if let Some(c) = node.as_call_node() {
        c.block()
    } else if let Some(s) = node.as_super_node() {
        s.block()
    } else if let Some(s) = node.as_forwarding_super_node() {
        return s.block();
    } else {
        return None;
    };
    block.and_then(|b| b.as_block_node())
}

/// Parser's `loc.end` of a node, where the node has one.
fn parser_end_loc(node: &Node<'_>, src: &[u8]) -> Option<(usize, usize)> {
    if let Some(b) = literal_block(node) {
        return Some(range(&b.closing_loc()));
    }
    if heredoc_end(node, src).is_some() {
        return None;
    }
    let loc = match node {
        Node::CallNode { .. } => {
            return parens(&node.as_call_node()?);
        }
        Node::SuperNode { .. } => node.as_super_node()?.rparen_loc(),
        Node::YieldNode { .. } => node.as_yield_node()?.rparen_loc(),
        Node::DefinedNode { .. } => node.as_defined_node()?.rparen_loc(),
        Node::LambdaNode { .. } => Some(node.as_lambda_node()?.closing_loc()),
        Node::ParenthesesNode { .. } => Some(node.as_parentheses_node()?.closing_loc()),
        Node::ArrayNode { .. } => node.as_array_node()?.closing_loc(),
        Node::HashNode { .. } => Some(node.as_hash_node()?.closing_loc()),
        Node::StringNode { .. } => node.as_string_node()?.closing_loc(),
        Node::InterpolatedStringNode { .. } => node.as_interpolated_string_node()?.closing_loc(),
        Node::XStringNode { .. } => Some(node.as_x_string_node()?.closing_loc()),
        Node::InterpolatedXStringNode { .. } => {
            Some(node.as_interpolated_x_string_node()?.closing_loc())
        }
        Node::SymbolNode { .. } => node.as_symbol_node()?.closing_loc(),
        Node::InterpolatedSymbolNode { .. } => node.as_interpolated_symbol_node()?.closing_loc(),
        Node::RegularExpressionNode { .. } => {
            Some(node.as_regular_expression_node()?.closing_loc())
        }
        Node::InterpolatedRegularExpressionNode { .. } => Some(
            node.as_interpolated_regular_expression_node()?
                .closing_loc(),
        ),
        _ => end_keyword(node),
    };
    loc.map(|l| range(&l))
}

/// The `end` keyword of a node that has one.
fn end_keyword<'pr>(node: &Node<'pr>) -> Option<Location<'pr>> {
    match node {
        Node::DefNode { .. } => node.as_def_node()?.end_keyword_loc(),
        Node::ClassNode { .. } => Some(node.as_class_node()?.end_keyword_loc()),
        Node::ModuleNode { .. } => Some(node.as_module_node()?.end_keyword_loc()),
        Node::SingletonClassNode { .. } => Some(node.as_singleton_class_node()?.end_keyword_loc()),
        Node::IfNode { .. } => node.as_if_node()?.end_keyword_loc(),
        Node::UnlessNode { .. } => node.as_unless_node()?.end_keyword_loc(),
        Node::CaseNode { .. } => Some(node.as_case_node()?.end_keyword_loc()),
        Node::CaseMatchNode { .. } => Some(node.as_case_match_node()?.end_keyword_loc()),
        Node::WhileNode { .. } => node.as_while_node()?.end_keyword_loc(),
        Node::UntilNode { .. } => node.as_until_node()?.end_keyword_loc(),
        Node::ForNode { .. } => Some(node.as_for_node()?.end_keyword_loc()),
        Node::BeginNode { .. } => node.as_begin_node()?.end_keyword_loc(),
        Node::BlockNode { .. } => Some(node.as_block_node()?.closing_loc()),
        Node::LambdaNode { .. } => Some(node.as_lambda_node()?.closing_loc()),
        _ => None,
    }
}

/// `loc_is?(:end, 'end')` for the node or the `block` wrapped around it.
fn ends_with_end(node: &Node<'_>) -> bool {
    if literal_block(node).is_some_and(|b| b.closing_loc().as_slice() == b"end") {
        return true;
    }
    end_keyword(node).is_some_and(|l| l.as_slice() == b"end")
}

/// Ruby's `String#strip` leaves nothing (whitespace and NUL).
fn blank(s: &[u8]) -> bool {
    s.iter().all(|&b| is_space(b) || b == 0)
}

/// `CODE_THAT_CAN_START_A_LINE`: `/\A\s*(?:\z|[,;)\]}#]|&?\.(?!\.))/`.
fn can_start_a_line(s: &[u8]) -> bool {
    let i = s.iter().position(|&b| !is_space(b)).unwrap_or(s.len());
    let rest = &s[i..];
    match rest {
        [] => true,
        [b',' | b';' | b')' | b']' | b'}' | b'#', ..] => true,
        [b'.', next @ ..] | [b'&', b'.', next @ ..] => next.first() != Some(&b'.'),
        _ => false,
    }
}

/// `safe_to_remove_line_containing_closing_paren?`:
/// `/^ *\) {0,20},{0,1} *$/` on the line.
fn only_closing_paren(line: &[u8]) -> bool {
    let lead = line.iter().take_while(|&&b| b == b' ').count();
    if line.get(lead) != Some(&b')') {
        return false;
    }
    let rest = &line[lead + 1..];
    let n = rest.iter().take_while(|&&b| b == b' ').count();
    if n == rest.len() {
        return true;
    }
    n <= 20 && rest[n] == b',' && rest[n + 1..].iter().all(|&b| b == b' ')
}

/// Collects the largest `heredoc_end.end_pos` below a node.
struct HeredocEnds<'a> {
    src: &'a [u8],
    max: Option<usize>,
}

impl HeredocEnds<'_> {
    fn note(&mut self, node: &Node<'_>) {
        if let Some(e) = heredoc_end(node, self.src) {
            self.max = Some(self.max.map_or(e, |m| m.max(e)));
        }
    }
}

impl<'pr> Visit<'pr> for HeredocEnds<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.note(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.note(&node);
    }
}

struct Walker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    src: &'a SourceFile,
    raw: &'a [u8],
    /// Prism ancestors of the node being visited, the node itself last.
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn line(&self, byte: usize) -> usize {
        line0(self.src, byte)
    }

    fn on_send(&mut self, node: &CallNode<'pr>, ancestors: &[Node<'pr>]) {
        let raw = self.raw;
        // `exist_argument_between_heredoc_end_and_closing_parentheses?(node)`
        // is true without `loc.end`; nothing else has side effects.
        if parens(node).is_none() {
            return;
        }
        let args = parser_args(node.arguments(), node.block());
        let Some(arg) = args.iter().find(|a| extract_heredoc(a, raw)) else {
            return;
        };
        let Some(outer) = self.outermost_send_on_same_line(node, arg, ancestors) else {
            return;
        };
        if ends_with_end(&node.as_node()) || ancestors.iter().any(ends_with_end) {
            return;
        }
        let (close_b, close_e) = parens(&outer).expect("outermost send has parentheses");
        if !can_start_a_line(&raw[close_e..line_end_of(raw, close_e)]) {
            return;
        }
        if self.subsequent_closing_parentheses_in_same_line(&outer, close_b) {
            return;
        }
        if self.argument_after_heredoc_end(node) || self.argument_after_heredoc_end(&outer) {
            return;
        }
        if !self.seen.insert((close_b, close_e)) {
            return;
        }
        let mut corrector = None;
        if self.file.enabled_lines(COP_NAME, close_b, close_e) {
            match self.autocorrect(&outer) {
                Ok(c) => corrector = Some(c),
                Err(_) => {
                    let (line, column) = self.src.line_index().line_col(send_range(node).0);
                    self.file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: Some(line as u64),
                        column: Some(column as u64),
                        class: "Parser::ClobberingError".into(),
                        message: "Parser::Source::TreeRewriter detected clobbering".into(),
                    });
                    return;
                }
            }
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: close_b,
            end: close_e,
            correctable: true,
            corrector,
            ..Offense::default()
        });
    }

    /// `outermost_send_on_same_line`: `arg` is an argument of `node`, whose
    /// Prism ancestors are `ancestors`.
    fn outermost_send_on_same_line(
        &self,
        node: &CallNode<'pr>,
        arg: &Node<'pr>,
        ancestors: &[Node<'pr>],
    ) -> Option<CallNode<'pr>> {
        let last_line = self.line(node_range(arg).1);
        let node = node.as_node();
        let mut previous = arg;
        let mut current = &node;
        let mut i = ancestors.len();
        loop {
            if let Some(call) = current.as_call_node() {
                // send_missing_closing_parens?
                if let Some((close_b, _)) = parens(&call)
                    && self.line(close_b) != last_line
                    && self.arguments_include(&call, previous)
                {
                    return Some(call);
                }
            } else if heredoc_end(current, self.raw).is_some()
                || current.as_block_node().is_some()
                || current.as_lambda_node().is_some()
            {
                // body_boundary?
                return None;
            }
            if i == 0 {
                return None;
            }
            i -= 1;
            previous = current;
            current = &ancestors[i];
        }
    }

    /// `parent.arguments.include?(child)` (Parser node `==`).
    fn arguments_include(&self, call: &CallNode<'pr>, child: &Node<'pr>) -> bool {
        let args = parser_args(call.arguments(), call.block());
        if args.iter().any(|a| same_node(a, child)) {
            return true;
        }
        let sexp = parser_sexp(self.raw, child);
        args.iter().any(|a| parser_sexp(self.raw, a) == sexp)
    }

    fn subsequent_closing_parentheses_in_same_line(
        &self,
        outer: &CallNode<'pr>,
        close_b: usize,
    ) -> bool {
        let args = parser_args(outer.arguments(), outer.block());
        let Some((end_b, _)) = args.last().and_then(|a| parser_end_loc(a, self.raw)) else {
            return false;
        };
        let idx = self.src.line_index();
        let (ol, oc) = idx.line_col(close_b);
        let (el, ec) = idx.line_col(end_b);
        ol == el && oc == ec + 1
    }

    /// `exist_argument_between_heredoc_end_and_closing_parentheses?` for a
    /// call with parentheses.
    fn argument_after_heredoc_end(&self, call: &CallNode<'pr>) -> bool {
        let Some((close_b, _)) = parens(call) else {
            return true;
        };
        let mut v = HeredocEnds {
            src: self.raw,
            max: None,
        };
        for a in parser_args(call.arguments(), call.block()) {
            v.visit(&a);
        }
        let Some(he) = v.max else {
            return false;
        };
        he < close_b && !blank(&self.raw[he..close_b])
    }

    fn autocorrect(&self, outer: &CallNode<'pr>) -> Result<Corrector, CorrectorError> {
        let raw = self.raw;
        let (close_b, close_e) = parens(outer).expect("outermost send has parentheses");
        let args = parser_args(outer.arguments(), outer.block());
        let (_, last_e) = node_range(args.last().ok_or(CorrectorError::OutOfBounds)?);
        let mut c = Corrector::new(raw.len());

        // remove_incorrect_closing_paren
        let line_b = line_start_of(self.src, close_b);
        let begin = if only_closing_paren(&raw[line_b..line_end_of(raw, line_b)]) {
            // From the line break before the `)` line (`\r\n` is one
            // character in Parser's buffer).
            let mut b = line_b - 1;
            if b > 0 && raw[b - 1] == b'\r' {
                b -= 1;
            }
            b
        } else {
            close_e - 1
        };
        let end = if raw.get(close_e) == Some(&b',') {
            close_e + 1
        } else {
            close_e
        };
        c.remove(begin, end)?;
        // add_correct_closing_paren
        c.insert_after(node_range(args.last().unwrap()).0, last_e, ")")?;

        // remove_internal_trailing_comma
        let between = &raw[last_e..close_b];
        let comma = between.iter().position(|&b| b == b',');
        let newline = between.iter().position(|&b| b == b'\n');
        if let (Some(comma), Some(newline)) = (comma, newline)
            && comma <= newline
        {
            c.remove(last_e, last_e + comma + 1)?;
        }

        // fix_external_trailing_comma
        let mut offset = 0;
        while offset < 20 && raw.get(close_e + offset) == Some(&b' ') {
            offset += 1;
        }
        if raw.get(close_e + offset) == Some(&b',') {
            c.remove(close_e, close_e + offset + 1)?;
            c.insert_after(node_range(args.last().unwrap()).0, last_e, ",")?;
        }
        Ok(c)
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // Not entered through `visit` only as `MatchWriteNode`'s `=~` call,
        // which is not a Parser node.
        if self
            .stack
            .last()
            .is_some_and(|top| same_node(top, &node.as_node()))
        {
            let stack = std::mem::take(&mut self.stack);
            self.on_send(node, &stack[..stack.len() - 1]);
            self.stack = stack;
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        // `zsuper`'s block is visited without `visit_branch_node_enter`.
        let entered = self
            .stack
            .last()
            .is_some_and(|top| same_node(top, &node.as_node()));
        if !entered {
            self.stack.push(node.as_node());
        }
        ruby_prism::visit_block_node(self, node);
        if !entered {
            self.stack.pop();
        }
    }
}
