//! `Layout/HeredocArgumentClosingParenthesis`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks, for every `send`/`csend` with a HEREDOC
//! argument (a heredoc, a one-line send on a heredoc receiver such as
//! `<<~A.strip`, or a hash with such a value), for the outermost call on the
//! HEREDOC's line whose `)` is on another line, and reports that `)` unless
//! one of its guards holds. The correction removes the `)` (with its line
//! when nothing else is on it) and inserts it after the last argument,
//! moving the commas around it.
//!
//! Parser shapes over Prism:
//! - the `send`/`csend` nodes are the `CallNode`s except index forms
//!   (`a[1]`, `a[1] = 2`: Parser's `index`/`indexasgn`); a call's Parser
//!   arguments include its `&blk` ([`parser_args`]);
//! - Parser's `block` wraps its call, so a call's literal block is one of
//!   the call's Parser ancestors, and a Prism `BlockNode`/`LambdaNode` on
//!   the way up is always entered from its body (a `body_boundary?`);
//! - a heredoc node's expression is its opening (`<<~A`) in both ASTs;
//!   Parser's `heredoc_end` ends at the terminator, before its line break,
//!   while Prism's `closing_loc` includes the line break.
//!
//! The ancestors are the visitor's stack of branch nodes (the block of a
//! `super` without arguments and the call of a `=~` match write, which the
//! Prism visitor enters without the hook, are pushed by hand).

use super::nodes::{Id, Kind};
use super::util::{column, line_end_of, line_start_of, line0, parser_args, send_range};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/HeredocArgumentClosingParenthesis";

const MSG: &str = "Put the closing parenthesis for a method call with a \
                   HEREDOC parameter on the same line as the HEREDOC opening.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HeredocArgumentClosingParenthesis),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (108 files, 52 offenses), 13 edge files (CRLF, BOM, tabs, multibyte, index forms, heredoc receivers, chains, &., numbered/it blocks, trailing commas, nested calls; 95 offenses, also under Prism/3.4) and the 5 default repos (0 offenses)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct HeredocArgumentClosingParenthesis;

struct Settings;

impl super::NativeCop for HeredocArgumentClosingParenthesis {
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
            raw: &file.source.raw,
            stack: vec![],
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for (id, call) in nodes.calls() {
            // The old walk's stack: the branch nodes it entered through the
            // hook, plus those pushed by hand.
            let pushed = |n: Id| {
                nodes.entered(n)
                    || nodes.parent(n).is_some_and(|p| {
                        matches!(
                            nodes.kind(p),
                            Kind::ForwardingSuperNode | Kind::MatchWriteNode
                        )
                    })
            };
            let Some(top) = std::iter::once(id)
                .chain(nodes.ancestors(id))
                .find(|&n| pushed(n))
            else {
                continue;
            };
            let top_node = nodes.node(top);
            if parser_call(top_node).is_none() || range(top_node) != range(&call.as_node()) {
                continue;
            }
            // `on_send` returns without a heredoc argument: skip building
            // the stack.
            if !parser_args(call.arguments(), call.block())
                .iter()
                .any(|a| v.extract_heredoc(a))
            {
                continue;
            }
            v.stack.clear();
            v.stack.extend(
                nodes
                    .ancestors(top)
                    .filter(|&n| pushed(n))
                    .map(|n| dup(nodes.node(n))),
            );
            v.stack.reverse();
            v.stack.push(dup(top_node));
            let idx = v.stack.len() - 1;
            v.on_send(&call, idx);
        }
        v.offenses
    }
}

struct Checker<'a, 'pr> {
    src: &'a SourceFile,
    raw: &'a [u8],
    /// The branch nodes from the root down to the call being checked, as
    /// the old walk's stack held them.
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// An index form (`a[1]`, `a[1] = 2`). RuboCop's builder leaves
/// `emit_index` off, so Parser makes it a `send` of `[]`/`[]=` whose
/// `loc.begin` and `loc.end` are nil (Prism gives it `[`/`]`).
fn index_form(call: &CallNode<'_>) -> bool {
    call.call_operator_loc().is_none()
        && matches!(call.name().as_slice(), b"[]" | b"[]=")
        && call.opening_loc().is_some_and(|o| o.as_slice() == b"[")
}

/// A Parser `send`/`csend` with parentheses-capable `loc.begin`/`loc.end`:
/// a call that is not an index form. An index form never reports (its
/// `exist_argument_between_heredoc_end_and_closing_parentheses?` is true
/// without `loc.end`) nor stops the climb (no `loc.begin`).
fn parser_call<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    (!index_form(&call)).then_some(call)
}

/// `StrNode#heredoc?` (`str`, `dstr`, `xstr` with a heredoc map).
fn heredoc_node(node: &Node<'_>) -> bool {
    let opening = if let Some(n) = node.as_string_node() {
        n.opening_loc()
    } else if let Some(n) = node.as_interpolated_string_node() {
        n.opening_loc()
    } else if let Some(n) = node.as_x_string_node() {
        Some(n.opening_loc())
    } else {
        node.as_interpolated_x_string_node()
            .map(|n| n.opening_loc())
    };
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

/// A heredoc node's `loc.heredoc_end.end_pos`: Prism's `closing_loc` without
/// its line break.
fn heredoc_end(raw: &[u8], node: &Node<'_>) -> Option<usize> {
    let closing = if let Some(n) = node.as_string_node() {
        n.closing_loc()
    } else if let Some(n) = node.as_interpolated_string_node() {
        n.closing_loc()
    } else if let Some(n) = node.as_x_string_node() {
        Some(n.closing_loc())
    } else {
        node.as_interpolated_x_string_node()
            .map(|n| n.closing_loc())
    }?;
    let (b, mut e) = (closing.start() as usize, closing.end() as usize);
    if e > b && raw[e - 1] == b'\n' {
        e -= 1;
        if e > b && raw[e - 1] == b'\r' {
            e -= 1;
        }
    }
    Some(e)
}

/// The values of a `hash` (`HashNode#values`: pairs only, no `**kw`).
fn hash_values<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let elements = match node.as_keyword_hash_node() {
        Some(h) => h.elements(),
        None => node.as_hash_node()?.elements(),
    };
    Some(
        elements
            .iter()
            .filter_map(|e| e.as_assoc_node().map(|a| a.value()))
            .collect(),
    )
}

/// The begin offset of a Parser node's `loc.end`, for the nodes whose `end`
/// is a one-character closing (`)`, `]`, `}`, a quote or a `%` delimiter).
/// Nodes whose `end` is the `end` keyword are left out: the only caller
/// compares it with a `)` one column to its right, which can't be inside
/// a keyword.
fn parser_end_begin(node: &Node<'_>) -> Option<usize> {
    let loc = if let Some(c) = node.as_call_node() {
        match c.block().and_then(|b| b.as_block_node()) {
            Some(b) => Some(b.closing_loc()),
            None if index_form(&c) => None,
            None => c.closing_loc(),
        }
    } else if let Some(n) = node.as_super_node() {
        match n.block().and_then(|b| b.as_block_node()) {
            Some(b) => Some(b.closing_loc()),
            None => n.rparen_loc(),
        }
    } else if let Some(n) = node.as_forwarding_super_node() {
        n.block().map(|b| b.closing_loc())
    } else if let Some(n) = node.as_yield_node() {
        n.rparen_loc()
    } else if let Some(n) = node.as_defined_node() {
        n.rparen_loc()
    } else if let Some(n) = node.as_lambda_node() {
        Some(n.closing_loc())
    } else if heredoc_node(node) {
        None
    } else if let Some(n) = node.as_string_node() {
        n.closing_loc()
    } else if let Some(n) = node.as_interpolated_string_node() {
        n.closing_loc()
    } else if let Some(n) = node.as_x_string_node() {
        Some(n.closing_loc())
    } else if let Some(n) = node.as_interpolated_x_string_node() {
        Some(n.closing_loc())
    } else if let Some(n) = node.as_symbol_node() {
        n.closing_loc()
    } else if let Some(n) = node.as_interpolated_symbol_node() {
        n.closing_loc()
    } else if let Some(n) = node.as_regular_expression_node() {
        Some(n.closing_loc())
    } else if let Some(n) = node.as_interpolated_regular_expression_node() {
        Some(n.closing_loc())
    } else if let Some(n) = node.as_array_node() {
        n.closing_loc()
    } else if let Some(n) = node.as_hash_node() {
        Some(n.closing_loc())
    } else {
        node.as_parentheses_node().map(|n| n.closing_loc())
    };
    loc.map(|l| l.start() as usize)
}

/// Collects `loc.heredoc_end.end_pos` of every heredoc in a subtree
/// (`each_node(:any_str)` filtered on `loc?(:heredoc_end)`).
struct HeredocEnds<'a> {
    raw: &'a [u8],
    max: Option<usize>,
}

impl HeredocEnds<'_> {
    fn note(&mut self, node: &Node<'_>) {
        if heredoc_node(node)
            && let Some(e) = heredoc_end(self.raw, node)
        {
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

impl<'pr> Checker<'_, 'pr> {
    /// `on_send` (also `on_csend`); `idx` is the call's place in the stack.
    fn on_send(&mut self, node: &CallNode<'pr>, idx: usize) {
        let args = parser_args(node.arguments(), node.block());
        // extract_heredoc_argument
        let Some(heredoc_arg) = args.iter().find(|a| self.extract_heredoc(a)) else {
            return;
        };
        let Some(outermost) = self.outermost_send_on_same_line(heredoc_arg, idx) else {
            return;
        };
        if self.end_keyword_before_closing_parenthesis(idx)
            || self.code_after_closing_parenthesis_cannot_start_a_line(&outermost)
            || self.subsequent_closing_parentheses_in_same_line(&outermost)
            || self.exist_argument_between_heredoc_end_and_closing_parentheses(node)
            || self.exist_argument_between_heredoc_end_and_closing_parentheses(&outermost)
        {
            return;
        }
        let Some(close) = outermost.closing_loc() else {
            return;
        };
        let (begin, end) = (close.start() as usize, close.end() as usize);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let Some(corrector) = self.autocorrect(&outermost) else {
            return; // upstream's block would raise; no offense is added
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }

    /// `extract_heredoc` (truthiness only).
    fn extract_heredoc(&self, node: &Node<'pr>) -> bool {
        if heredoc_node(node) || self.single_line_send_with_heredoc_receiver(node) {
            return true;
        }
        hash_values(node).is_some_and(|vs| vs.iter().any(|v| self.extract_heredoc(v)))
    }

    /// `single_line_send_with_heredoc_receiver?`: a `send` (index forms
    /// included; not `csend`, not a call with a literal block, which is a
    /// Parser `block`) on a heredoc whose body ends after the send.
    fn single_line_send_with_heredoc_receiver(&self, node: &Node<'pr>) -> bool {
        let Some(call) = node.as_call_node() else {
            return false;
        };
        if call.is_safe_navigation() || call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return false;
        }
        let Some(recv) = call.receiver() else {
            return false;
        };
        heredoc_node(&recv) && heredoc_end(self.raw, &recv).is_some_and(|e| e > send_range(&call).1)
    }

    /// `outermost_send_on_same_line`: climbs from the heredoc argument of the
    /// call at `stack[idx]`.
    fn outermost_send_on_same_line(
        &self,
        heredoc: &Node<'pr>,
        idx: usize,
    ) -> Option<CallNode<'pr>> {
        let heredoc_last_line = line0(self.src, range(heredoc).1);
        let mut previous = range(heredoc).0;
        let mut i = idx;
        loop {
            let current = &self.stack[i];
            // send_missing_closing_parens?
            if let Some(call) = parser_call(current)
                && Self::argument_of(&call, previous)
                && call.opening_loc().is_some()
                && call
                    .closing_loc()
                    .is_some_and(|c| line0(self.src, c.start() as usize) != heredoc_last_line)
            {
                return Some(call);
            }
            // body_boundary?: a heredoc, or a block entered from its body
            // (in Prism a block is below its call, so it is never entered from
            // its send node).
            if heredoc_node(current)
                || current.as_block_node().is_some()
                || current.as_lambda_node().is_some()
            {
                return None;
            }
            previous = range(current).0;
            i = i.checked_sub(1)?;
        }
    }

    /// `parent.arguments.include?(child)` for the child of `call` starting at
    /// `child`: an argument or the `&blk`, not the receiver.
    fn argument_of(call: &CallNode<'pr>, child: usize) -> bool {
        let within =
            |l: ruby_prism::Location<'_>| (l.start() as usize) <= child && child < l.end() as usize;
        call.arguments().is_some_and(|a| within(a.location()))
            || call
                .block()
                .is_some_and(|b| b.as_block_argument_node().is_some() && within(b.location()))
    }

    /// `end_keyword_before_closing_parenthesis?`: an ancestor of the call at
    /// `stack[idx]` whose `loc.end` is `end`. Parser's `block` of a call with
    /// a literal block is an ancestor of everything in the call, the send
    /// itself included.
    fn end_keyword_before_closing_parenthesis(&self, idx: usize) -> bool {
        self.stack[..=idx]
            .iter()
            .enumerate()
            .any(|(i, n)| (i < idx && end_keyword(n)) || block_with_end(n))
    }

    /// `code_after_closing_parenthesis_cannot_start_a_line?`: the rest of the
    /// `)` line must match `CODE_THAT_CAN_START_A_LINE`
    /// (`/\A\s*(?:\z|[,;)\]}#]|&?\.(?!\.))/`).
    fn code_after_closing_parenthesis_cannot_start_a_line(&self, node: &CallNode<'pr>) -> bool {
        let Some(close) = node.closing_loc() else {
            return false;
        };
        let after = close.end() as usize;
        let rest = &self.raw[after..line_end_of(self.raw, after).max(after)];
        let rest = &rest[rest
            .iter()
            .take_while(|&&b| super::util::is_space(b))
            .count()..];
        let can_start = match rest {
            [] => true,
            [b',' | b';' | b')' | b']' | b'}' | b'#', ..] => true,
            [b'.', next @ ..] | [b'&', b'.', next @ ..] => next.first() != Some(&b'.'),
            _ => false,
        };
        !can_start
    }

    /// `subsequent_closing_parentheses_in_same_line?`: the last argument's
    /// `loc.end` right before the `)`.
    fn subsequent_closing_parentheses_in_same_line(&self, outermost: &CallNode<'pr>) -> bool {
        let args = parser_args(outermost.arguments(), outermost.block());
        let Some(last_end) = args.last().and_then(parser_end_begin) else {
            return false;
        };
        let Some(close) = outermost.closing_loc() else {
            return false;
        };
        let close = close.start() as usize;
        line0(self.src, close) == line0(self.src, last_end)
            && column(self.src, close) == column(self.src, last_end) + 1
    }

    /// `exist_argument_between_heredoc_end_and_closing_parentheses?`.
    fn exist_argument_between_heredoc_end_and_closing_parentheses(
        &self,
        node: &CallNode<'pr>,
    ) -> bool {
        let Some(close) = node.closing_loc() else {
            return true;
        };
        // find_most_bottom_of_heredoc_end
        let mut ends = HeredocEnds {
            raw: self.raw,
            max: None,
        };
        for arg in parser_args(node.arguments(), node.block()) {
            ends.visit(&arg);
        }
        let Some(heredoc_end) = ends.max else {
            return false;
        };
        let close = close.start() as usize;
        // `range_between(...).source.strip != ''` (`strip` also drops NULs).
        heredoc_end < close
            && self.raw[heredoc_end..close]
                .iter()
                .any(|&b| !matches!(b, 0 | b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
    }

    /// `autocorrect`: the corrector upstream's block builds, or `None` where
    /// it would raise.
    fn autocorrect(&self, node: &CallNode<'pr>) -> Option<Corrector> {
        let mut c = Corrector::new(self.raw.len());
        let args = parser_args(node.arguments(), node.block());
        let (last_b, last_e) = range(args.last()?);
        let close_begin = node.closing_loc()?.start() as usize;
        let end_pos = send_range(node).1;

        // fix_closing_parenthesis: remove_incorrect_closing_paren, then
        // add_correct_closing_paren.
        let begin = self.incorrect_parenthesis_removal_begin(close_begin, end_pos);
        let end = if self.raw.get(end_pos) == Some(&b',') {
            end_pos + 1
        } else {
            end_pos
        };
        c.remove(begin, end).ok()?;
        c.insert_after(last_b, last_e, ")").ok()?;

        // remove_internal_trailing_comma
        if let Some(offset) = self.internal_trailing_comma_offset_from_last_arg(last_e, close_begin)
        {
            c.remove(last_e, last_e + offset).ok()?;
        }

        // fix_external_trailing_comma: remove_incorrect_external_trailing_comma,
        // then add_correct_external_trailing_comma.
        if let Some(offset) = self.external_trailing_comma_offset_from_loc_end(end_pos) {
            c.remove(end_pos, end_pos + offset).ok()?;
            c.insert_after(last_b, last_e, ",").ok()?;
        }
        Some(c)
    }

    /// `incorrect_parenthesis_removal_begin`: the line break before the `)`
    /// line when `safe_to_remove_line_containing_closing_paren?` (the line is
    /// `/^ *\) {0,20},{0,1} *$/`), else the `)`. The send's last source line
    /// starts at the `)` line's start; a CRLF break is removed whole, as
    /// Parser's buffer holds it as one `\n`.
    fn incorrect_parenthesis_removal_begin(&self, close_begin: usize, end_pos: usize) -> usize {
        let start = line_start_of(self.src, close_begin);
        let line = &self.raw[start..line_end_of(self.raw, close_begin).max(start)];
        if safe_paren_line(line) && start > 0 {
            let mut b = start - 1;
            if b > 0 && self.raw[b] == b'\n' && self.raw[b - 1] == b'\r' {
                b -= 1;
            }
            b
        } else {
            end_pos - 1
        }
    }

    /// `internal_trailing_comma_offset_from_last_arg`: a comma after the last
    /// argument before the first line break.
    fn internal_trailing_comma_offset_from_last_arg(
        &self,
        last_arg_end: usize,
        close_begin: usize,
    ) -> Option<usize> {
        let after = self.raw.get(last_arg_end..close_begin)?;
        let comma = after.iter().position(|&b| b == b',')?;
        let newline = after.iter().position(|&b| b == b'\n')?;
        (comma <= newline).then_some(comma + 1)
    }

    /// `external_trailing_comma_offset_from_loc_end`: up to 20 spaces, then a
    /// comma.
    fn external_trailing_comma_offset_from_loc_end(&self, end_pos: usize) -> Option<usize> {
        let mut offset = 0;
        while offset < 20 && self.raw.get(end_pos + offset) == Some(&b' ') {
            offset += 1;
        }
        (self.raw.get(end_pos + offset) == Some(&b',')).then_some(offset + 1)
    }
}

/// `/^ *\) {0,20},{0,1} *$/` on one line.
fn safe_paren_line(line: &[u8]) -> bool {
    let mut i = line.iter().take_while(|&&b| b == b' ').count();
    if line.get(i) != Some(&b')') {
        return false;
    }
    i += 1;
    let spaces = line[i..].iter().take_while(|&&b| b == b' ').count();
    i += spaces;
    if line.get(i) == Some(&b',') {
        // A comma is only reachable after at most 20 spaces.
        if spaces > 20 {
            return false;
        }
        i += 1;
    }
    line[i..].iter().all(|&b| b == b' ')
}

/// A node whose Parser `loc.end` is the `end` keyword.
fn end_keyword(node: &Node<'_>) -> bool {
    let is_end = |l: Option<ruby_prism::Location<'_>>| l.is_some_and(|l| l.as_slice() == b"end");
    if let Some(n) = node.as_def_node() {
        is_end(n.end_keyword_loc())
    } else if let Some(n) = node.as_class_node() {
        is_end(Some(n.end_keyword_loc()))
    } else if let Some(n) = node.as_module_node() {
        is_end(Some(n.end_keyword_loc()))
    } else if let Some(n) = node.as_singleton_class_node() {
        is_end(Some(n.end_keyword_loc()))
    } else if let Some(n) = node.as_if_node() {
        is_end(n.end_keyword_loc())
    } else if let Some(n) = node.as_unless_node() {
        is_end(n.end_keyword_loc())
    } else if let Some(n) = node.as_while_node() {
        is_end(n.end_keyword_loc())
    } else if let Some(n) = node.as_until_node() {
        is_end(n.end_keyword_loc())
    } else if let Some(n) = node.as_case_node() {
        is_end(Some(n.end_keyword_loc()))
    } else if let Some(n) = node.as_case_match_node() {
        is_end(Some(n.end_keyword_loc()))
    } else if let Some(n) = node.as_begin_node() {
        n.begin_keyword_loc().is_some() && is_end(n.end_keyword_loc())
    } else if let Some(n) = node.as_for_node() {
        is_end(Some(n.end_keyword_loc()))
    } else if let Some(n) = node.as_block_node() {
        is_end(Some(n.closing_loc()))
    } else if let Some(n) = node.as_lambda_node() {
        is_end(Some(n.closing_loc()))
    } else {
        false
    }
}

/// A call (or `super`) with a `do ... end` block: its Parser `block`, an
/// ancestor of the call, ends with `end`.
fn block_with_end(node: &Node<'_>) -> bool {
    let block = if let Some(c) = node.as_call_node() {
        c.block().and_then(|b| b.as_block_node())
    } else if let Some(s) = node.as_super_node() {
        s.block().and_then(|b| b.as_block_node())
    } else if let Some(s) = node.as_forwarding_super_node() {
        s.block()
    } else {
        None
    };
    block.is_some_and(|b| b.closing_loc().as_slice() == b"end")
}

/// A copy of a Prism node handle (Prism nodes are pointers into the parse
/// result without `Drop`, but not `Clone`).
fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the parse
    // result's lifetime and has no `Drop`; a bitwise copy is another handle.
    unsafe { std::ptr::read(n) }
}
