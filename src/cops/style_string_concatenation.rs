//! `Style/StringConcatenation`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_send` for `+`: a `send`
//! (not `csend`) whose receiver is a `str` and which has exactly one
//! argument, or whose single argument is a `str`. It climbs to the topmost
//! `+` send of the chain (parents that are `+` sends, the node being their
//! receiver or *any* argument), skips line-end concatenation of two strings
//! and chains with a heredoc among their descendants, collects the parts
//! (receivers and first arguments of the chained `+` sends) and registers
//! the topmost send. The correction rebuilds the parts as one double-quoted
//! string, unless a part is multiline or holds a block, or an ancestor send
//! was already corrected in this investigation.
//!
//! Parser shapes this relies on:
//!
//! * `str`: a Prism `StringNode` or `SourceFileNode` (`__FILE__`). A
//!   non-heredoc literal whose content has a source newline followed by
//!   more content (other than a `\` line continuation in an interpolating
//!   literal) is split by Parser into a `dstr` ([`splits_into_dstr`]).
//!   Heredocs make the chain exempt anyway.
//! * `dstr` is `InterpolatedStringNode`; `begin` is `ParenthesesNode` and
//!   `EmbeddedStatementsNode`; `#@x` (`EmbeddedVariableNode`) is the bare
//!   variable in Parser. A `str` piece of a `dstr` has no `loc.begin`
//!   unless it is an adjacent literal (`'a' "b"`), as Prism's `opening_loc`.
//! * A call with a literal block is the `send_node` of a `block`: the block
//!   is its parent (it never chains to an outer `+`), and the block's body
//!   is not under the send (not a descendant, nor are its ancestors there).
//!   `any_block` descendants are Prism blocks and lambdas.
//!
//! Upstream quirks reproduced: an argument after the first of a chained
//! `+` is dropped from the parts (`x.+(y, 'a' + b)` reports the outer send
//! with parts `x`, `y`); a topmost `+` without arguments makes
//! `collect_parts` return nil, so upstream raises `NoMethodError` (in the
//! corrector block in aggressive mode, only on enabled lines; before
//! `add_offense` in conservative mode), reproduced with
//! [`super::FileContext::cop_error`]; `String#inspect` depends on the
//! default external encoding (non-ASCII escaped under a non-UTF-8 locale).

use super::nodes::{Id, Kind, NodeIndex};
use super::util as shapes;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, StringNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/StringConcatenation";

const MSG: &str = "Prefer string interpolation to string concatenation.";

pub const COP: super::Cop = super::Cop {
    native: Some(&StringConcatenation),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff/difftest (repos + full spec suite), -a/-A on repos and mini spec corpus; Mode aggressive/conservative on repos and an edge file (CRLF, Latin-1, binary, multibyte, &., blocks/numblock/itblock, heredocs, __FILE__, #{/#@ escaping, no-arg + NoMethodError) at 2.7, 3.4, parser_prism and parser_whitequark 3.4.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct StringConcatenation;

impl super::NativeCop for StringConcatenation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['Mode'].to_sym`: only `:conservative` is special; a
        // value that is not a string goes to the bridge.
        let conservative = match cop_config.str("Mode") {
            Some(mode) => mode == "conservative",
            None => return Err("Mode is not a string".to_string()),
        };
        // `Offense#correction_safe` is `safe_autocorrect?` (`Safe: false` by
        // default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            conservative,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    conservative: bool,
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            file,
            conservative: self.conservative,
            values: ValueEncoding::of(file.source),
            utf8_external: utf8_external(),
            stack: vec![],
            locations: HashSet::new(),
            corrected: HashSet::new(),
            offenses: vec![],
        };
        c.walk(file.nodes());
        let mut offenses = c.offenses;
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// `Encoding.default_external` is UTF-8 (what `String#inspect` escapes).
fn utf8_external() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("external"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

/// The encoding of upstream's string values: RuboCop re-encodes a source
/// to UTF-8, except a binary one, whose strings keep their bytes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ValueEncoding {
    Utf8,
    Binary,
    Transcoded,
}

impl ValueEncoding {
    fn of(source: &crate::source::SourceFile) -> ValueEncoding {
        let enc = source.encoding();
        if enc.is_binary() {
            ValueEncoding::Binary
        } else if enc.name == "UTF-8" {
            ValueEncoding::Utf8
        } else {
            ValueEncoding::Transcoded
        }
    }
}

/// What the cop needs of a topmost `+` send, computed when the traversal
/// enters it.
struct TopInfo {
    range: (usize, usize),
    heredoc: bool,
    /// `collect_parts` returned nil.
    parts_nil: bool,
    first_is_str: bool,
    /// `replacement(parts)`, or `None` when a part is uncorrectable.
    replacement: Option<Vec<u8>>,
}

/// A `+` send on the traversal's path (its receiver or arguments are being
/// visited).
struct Entry {
    range: (usize, usize),
    /// Set for a topmost send whose chain has a string concatenation.
    info: Option<TopInfo>,
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    conservative: bool,
    values: ValueEncoding,
    utf8_external: bool,
    stack: Vec<Entry>,
    /// `current_offense_locations`.
    locations: HashSet<(usize, usize)>,
    /// `@corrected_nodes`, by range.
    corrected: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// `plus_node?`: a `send` (not `csend`) of `+`.
fn is_plus(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"+" && !call.is_safe_navigation()
}

/// A `+` send in Parser's sense that is not wrapped in a `block` node.
fn is_chained_plus(node: &Node<'_>) -> bool {
    node.as_call_node()
        .is_some_and(|c| is_plus(&c) && shapes::literal_block(&c).is_none())
}

/// `node.first_argument` (a block-pass is the last argument).
fn first_argument<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    call.arguments()
        .and_then(|a| a.arguments().iter().next())
        .or_else(|| {
            call.block()
                .filter(|b| b.as_block_argument_node().is_some())
        })
}

fn parser_arg_count(call: &CallNode<'_>) -> usize {
    call.arguments().map_or(0, |a| a.arguments().len())
        + usize::from(
            call.block()
                .is_some_and(|b| b.as_block_argument_node().is_some()),
        )
}

/// Visits the Parser children of a send: receiver, arguments, block-pass.
fn send_children<'pr>(call: &CallNode<'pr>, f: &mut impl FnMut(Node<'pr>)) {
    if let Some(r) = call.receiver() {
        f(r);
    }
    if let Some(args) = call.arguments() {
        for a in args.arguments().iter() {
            f(a);
        }
    }
    if let Some(b) = call
        .block()
        .filter(|b| b.as_block_argument_node().is_some())
    {
        f(b);
    }
}

fn is_heredoc_opening(opening: Option<&[u8]>) -> bool {
    opening.is_some_and(|o| o.starts_with(b"<<"))
}

/// `str_type?` on a Prism node.
fn is_parser_str(node: &Node<'_>) -> bool {
    if node.as_source_file_node().is_some() {
        return true;
    }
    let Some(s) = node.as_string_node() else {
        return false;
    };
    let opening = s.opening_loc().map(|l| l.as_slice());
    if is_heredoc_opening(opening) {
        // Single-line heredocs are `str`, others `dstr`; either way the
        // chain is exempt.
        return true;
    }
    let interpolating = match opening {
        Some(o) => !(o.starts_with(b"'") || o.starts_with(b"%q")),
        None => true,
    };
    !splits_into_dstr(s.content_loc().as_slice(), interpolating)
}

/// Whether Parser splits a non-heredoc literal with this content into a
/// `dstr` (one `str` per source line): a source newline followed by more
/// content. A `\` line continuation of an interpolating literal is no
/// newline; in a non-interpolating one the backslash stays and the newline
/// counts.
pub fn splits_into_dstr(content: &[u8], interpolating: bool) -> bool {
    let mut i = 0;
    while i < content.len() {
        match content[i] {
            b'\\' => {
                let next = content.get(i + 1).copied();
                if interpolating {
                    i += 2;
                    if next == Some(b'\r') && content.get(i) == Some(&b'\n') {
                        i += 1;
                    }
                } else if matches!(next, Some(b'\n' | b'\r')) {
                    i += 1;
                } else {
                    i += 2;
                }
                continue;
            }
            b'\n' if i + 1 < content.len() => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

#[derive(Default)]
struct HeredocFinder(bool);

impl<'pr> Visit<'pr> for HeredocFinder {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        if is_heredoc_opening(node.opening_loc().map(|l| l.as_slice())) {
            self.0 = true;
        }
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        if is_heredoc_opening(node.opening_loc().map(|l| l.as_slice())) {
            self.0 = true;
        }
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        if is_heredoc_opening(Some(node.opening_loc().as_slice())) {
            self.0 = true;
        }
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        if is_heredoc_opening(Some(node.opening_loc().as_slice())) {
            self.0 = true;
        }
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

/// Counts Parser `block`/`numblock`/`itblock` nodes: Prism blocks and
/// lambdas.
#[derive(Default)]
struct BlockCounter(usize);

impl<'pr> Visit<'pr> for BlockCounter {
    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.0 += 1;
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.0 += 1;
        ruby_prism::visit_lambda_node(self, node);
    }
}

/// `part.each_descendant(:any_block).any?`: the part's own block (when the
/// part is a `block` node) does not count.
fn has_descendant_block(part: &Node<'_>) -> bool {
    let mut counter = BlockCounter::default();
    counter.visit(part);
    let own = if let Some(c) = part.as_call_node() {
        shapes::literal_block(&c).is_some()
    } else if let Some(s) = part.as_super_node() {
        s.block().is_some_and(|b| b.as_block_node().is_some())
    } else if let Some(s) = part.as_forwarding_super_node() {
        s.block().is_some()
    } else {
        part.as_lambda_node().is_some()
    };
    counter.0 > usize::from(own)
}

/// `collect_parts` from the topmost send: `false` where upstream returns
/// nil. The topmost send is a `send` even when it has a literal block (the
/// block is its parent), so its receiver and argument are always split;
/// below it, a call with a literal block is a `block` node, an opaque part.
fn collect_top_parts<'pr>(top: &CallNode<'pr>, parts: &mut Vec<Node<'pr>>) -> bool {
    if let Some(r) = top.receiver() {
        collect_parts(r, parts);
    }
    match first_argument(top) {
        Some(a) => collect_parts(a, parts),
        None => false,
    }
}

/// `collect_parts` below the topmost send.
fn collect_parts<'pr>(node: Node<'pr>, parts: &mut Vec<Node<'pr>>) -> bool {
    if is_chained_plus(&node) {
        collect_top_parts(&node.as_call_node().expect("a call"), parts)
    } else {
        parts.push(node);
        true
    }
}

/// `string_concatenation?` for the members of a chain (the topmost send and
/// the `+` sends chained to it).
fn chain_has_match(call: &CallNode<'_>) -> bool {
    if string_concatenation(call) {
        return true;
    }
    let mut found = false;
    send_children(call, &mut |n| {
        if !found && is_chained_plus(&n) {
            found = chain_has_match(&n.as_call_node().expect("a call"));
        }
    });
    found
}

/// `(send {str_type? :+ _} | {_ :+ str_type?})`.
fn string_concatenation(call: &CallNode<'_>) -> bool {
    if parser_arg_count(call) != 1 {
        return false;
    }
    call.receiver().is_some_and(|r| is_parser_str(&r))
        || first_argument(call).is_some_and(|a| is_parser_str(&a))
}

/// `/\+\s*\n/`.
fn plus_before_newline(src: &[u8]) -> bool {
    src.iter().enumerate().any(|(i, &b)| {
        b == b'+'
            && src[i + 1..]
                .iter()
                .take_while(|&&c| matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
                .any(|&c| c == b'\n')
    })
}

impl Checker<'_, '_> {
    /// The old walk visited every call in preorder; a `+` send pushed an
    /// [`Entry`] while its receiver and arguments (not its literal block)
    /// were visited, and passed its topmost's index to a call that is its
    /// direct receiver or argument.
    fn walk(&mut self, nodes: &NodeIndex<'_>) {
        // Per entry of `self.stack`: the node's id, where the part of its
        // subtree the entry covers ends, and its topmost's index.
        let mut path: Vec<(Id, Id, usize)> = vec![];
        for (id, node) in nodes.calls() {
            if !is_plus(&node) {
                continue;
            }
            while path.last().is_some_and(|&(_, end, _)| end <= id) {
                path.pop();
                self.stack.pop();
            }
            // A direct child (receiver or argument) of the innermost `+`.
            let parent_top = path.last().and_then(|&(p, _, top)| {
                let parent = nodes.parent(id)?;
                let direct = parent == p
                    || (nodes.kind(parent) == Kind::ArgumentsNode
                        && nodes.parent(parent) == Some(p));
                direct.then_some(top)
            });
            let block = shapes::literal_block(&node);
            let idx = self.stack.len();
            let top = match parent_top {
                Some(t) if block.is_none() => t,
                _ => idx,
            };
            let info = (top == idx && chain_has_match(&node)).then(|| self.top_info(&node));
            let sub = nodes.subtree(id);
            let end = if block.is_some() {
                let blocks = nodes.ids_of(Kind::BlockNode);
                let from = blocks.partition_point(|&b| b <= id);
                blocks[from..]
                    .iter()
                    .copied()
                    .take_while(|&b| b < sub.end)
                    .find(|&b| nodes.parent(b) == Some(id))
                    .expect("the literal block")
            } else {
                sub.end
            };
            path.push((id, end, top));
            self.stack.push(Entry {
                range: shapes::send_range(&node),
                info,
            });
            self.on_send(&node, top);
        }
    }
}

impl Checker<'_, '_> {
    fn multiline(&self, begin: usize, end: usize) -> bool {
        let idx = self.file.source.line_index();
        idx.line_of(begin) != idx.line_of(end)
    }

    /// `Range#source` as Parser's buffer holds it.
    fn buffer(&self, begin: usize, end: usize, out: &mut Vec<u8>) {
        self.file.source.buffer_bytes(begin, end, out);
    }

    fn on_send(&mut self, node: &CallNode<'_>, top: usize) {
        if !string_concatenation(node) || self.line_end_concatenation(node) {
            return;
        }
        let info = self.stack[top]
            .info
            .as_ref()
            .expect("the chain has a string concatenation");
        if info.heredoc {
            return;
        }
        if self.conservative {
            if info.parts_nil {
                self.error(node, "undefined method `first' for nil");
                return;
            }
            if !info.first_is_str {
                return;
            }
        }
        let (begin, end) = info.range;
        let parts_nil = info.parts_nil;
        let replacement = info.replacement.clone();
        if !self.locations.insert((begin, end)) {
            return;
        }
        if !self.file.enabled_lines(COP_NAME, begin, end) {
            // The corrector block does not run.
            self.push(begin, end, None);
            return;
        }
        if parts_nil {
            self.error(node, "undefined method `none?' for nil");
            return;
        }
        let edits = match replacement {
            Some(replacement) if !self.corrected_ancestor(top) => {
                self.corrected.insert((begin, end));
                Some(vec![Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                }])
            }
            _ => None,
        };
        self.push(begin, end, edits);
    }

    fn push(&mut self, begin: usize, end: usize, edits: Option<Vec<Edit>>) {
        self.offenses.push(shapes::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            edits,
        ));
    }

    fn error(&self, node: &CallNode<'_>, message: &str) {
        let (line, column) = self
            .file
            .source
            .line_index()
            .line_col(node.location().start() as usize);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: "NoMethodError".into(),
            message: message.into(),
        });
    }

    /// `corrected_ancestor?`: the `+` sends above the topmost one.
    fn corrected_ancestor(&self, top: usize) -> bool {
        self.stack[..top]
            .iter()
            .any(|e| self.corrected.contains(&e.range))
    }

    fn line_end_concatenation(&self, node: &CallNode<'_>) -> bool {
        if !node.receiver().is_some_and(|r| is_parser_str(&r))
            || !first_argument(node).is_some_and(|a| is_parser_str(&a))
        {
            return false;
        }
        let (begin, end) = shapes::send_range(node);
        self.multiline(begin, end) && plus_before_newline(&self.file.source.raw[begin..end])
    }

    fn top_info(&self, top: &CallNode<'_>) -> TopInfo {
        let range = shapes::send_range(top);
        let mut finder = HeredocFinder::default();
        send_children(top, &mut |n| finder.visit(&n));
        let mut info = TopInfo {
            range,
            heredoc: finder.0,
            parts_nil: false,
            first_is_str: false,
            replacement: None,
        };
        if info.heredoc {
            return info;
        }
        let mut parts = vec![];
        if !collect_top_parts(top, &mut parts) {
            info.parts_nil = true;
            return info;
        }
        info.first_is_str = parts.first().is_some_and(is_parser_str);
        let correctable = parts.iter().all(|p| {
            let loc = p.location();
            !self.multiline(loc.start() as usize, loc.end() as usize) && !has_descendant_block(p)
        });
        if correctable {
            info.replacement = Some(self.replacement(&parts));
        }
        info
    }

    fn replacement(&self, parts: &[Node<'_>]) -> Vec<u8> {
        let mut result = vec![b'"'];
        let body_start = result.len();
        for part in parts {
            let mut adjusted = vec![];
            self.adjust_str(part, &mut adjusted);
            // `handle_quotes`
            if adjusted == b"\"" {
                adjusted = b"\\\"".to_vec();
            }
            // `interpolation_formed?`: the result so far ends with a `#`
            // after an even number of backslashes.
            if matches!(adjusted.first(), Some(b'{' | b'@' | b'$'))
                && result.len() > body_start
                && result.last() == Some(&b'#')
            {
                let backslashes = result[body_start..result.len() - 1]
                    .iter()
                    .rev()
                    .take_while(|&&b| b == b'\\')
                    .count();
                if backslashes % 2 == 0 {
                    let at = result.len() - 1;
                    result.insert(at, b'\\');
                }
            }
            result.extend_from_slice(&adjusted);
        }
        result.push(b'"');
        result
    }

    /// `adjust_str`.
    fn adjust_str(&self, part: &Node<'_>, out: &mut Vec<u8>) {
        if let Some(s) = part.as_string_node() {
            self.adjust_str_literal(&s, out);
        } else if let Some(d) = part.as_interpolated_string_node() {
            for child in d.parts().iter() {
                self.adjust_str(&child, out);
            }
        } else if let Some(p) = part.as_parentheses_node() {
            match p.body() {
                None => {}
                Some(body) => match body.as_statements_node() {
                    Some(stmts) => {
                        for child in stmts.body().iter() {
                            self.adjust_str(&child, out);
                        }
                    }
                    None => self.adjust_str(&body, out),
                },
            }
        } else if let Some(e) = part.as_embedded_statements_node() {
            if let Some(stmts) = e.statements() {
                for child in stmts.body().iter() {
                    self.adjust_str(&child, out);
                }
            }
        } else if let Some(v) = part.as_embedded_variable_node() {
            self.adjust_str(&v.variable(), out);
        } else {
            // Includes `__FILE__` (`file_keyword?`: its parent is never a
            // `dstr`).
            self.interpolate(part, out);
        }
    }

    /// `"\#{#{part.source}}"`.
    fn interpolate(&self, part: &Node<'_>, out: &mut Vec<u8>) {
        let loc = part.location();
        out.extend_from_slice(b"#{");
        self.buffer(loc.start() as usize, loc.end() as usize, out);
        out.push(b'}');
    }

    /// `adjust_str_literal` for a `StringNode`.
    fn adjust_str_literal(&self, s: &StringNode<'_>, out: &mut Vec<u8>) {
        let content = s.content_loc();
        let (begin, end) = (content.start() as usize, content.end() as usize);
        match s.opening_loc().and_then(|o| o.as_slice().first().copied()) {
            Some(b'\'') => {
                // `part.value.gsub(/(\\|"|#\{|#@|#\$)/, '\\\\\&')`
                let mut text = vec![];
                self.buffer(begin, end, &mut text);
                let value = single_quoted_value(&text);
                for (i, &b) in value.iter().enumerate() {
                    let escape = match b {
                        b'\\' | b'"' => true,
                        b'#' => matches!(value.get(i + 1), Some(b'{' | b'@' | b'$')),
                        _ => false,
                    };
                    if escape {
                        out.push(b'\\');
                    }
                    out.push(b);
                }
            }
            // `part.source[1..-2]`
            Some(b'"') => self.buffer(begin, end, out),
            // `part.value.inspect[1..-2]`
            _ => {
                let value = s.unescaped();
                match self.values {
                    ValueEncoding::Binary => ruby_inspect::binary(value, out),
                    ValueEncoding::Utf8 => ruby_inspect::utf8(value, self.utf8_external, out),
                    ValueEncoding::Transcoded => {
                        if value.is_ascii() || content.as_slice().contains(&b'\\') {
                            ruby_inspect::utf8(value, self.utf8_external, out);
                        } else {
                            // The value is the content, decoded.
                            let mut text = vec![];
                            self.buffer(begin, end, &mut text);
                            ruby_inspect::utf8(&text, self.utf8_external, out);
                        }
                    }
                }
            }
        }
    }
}

/// The value of a single-quoted literal from its content: `\\` and `\'`
/// lose their backslash.
fn single_quoted_value(content: &[u8]) -> Vec<u8> {
    let mut value = Vec::with_capacity(content.len());
    let mut i = 0;
    while i < content.len() {
        if content[i] == b'\\' && matches!(content.get(i + 1), Some(b'\\' | b'\'')) {
            value.push(content[i + 1]);
            i += 2;
        } else {
            value.push(content[i]);
            i += 1;
        }
    }
    value
}

/// Ruby 3.3.6's `String#inspect` (`rb_str_inspect`), without the quotes.
pub mod ruby_inspect {
    use std::io::Write;

    /// For a UTF-8 string (possibly with invalid bytes). `utf8_external`:
    /// `Encoding.default_external` is UTF-8, so printable non-ASCII
    /// characters are kept; otherwise every non-ASCII character is escaped.
    pub fn utf8(value: &[u8], utf8_external: bool, out: &mut Vec<u8>) {
        for chunk in value.utf8_chunks() {
            let valid = chunk.valid();
            let mut chars = valid.chars().peekable();
            while let Some(c) = chars.next() {
                match c {
                    '"' => out.extend_from_slice(b"\\\""),
                    '\\' => out.extend_from_slice(b"\\\\"),
                    '#' if matches!(chars.peek(), Some('$' | '@' | '{')) => {
                        out.extend_from_slice(b"\\#")
                    }
                    '\n' => out.extend_from_slice(b"\\n"),
                    '\r' => out.extend_from_slice(b"\\r"),
                    '\t' => out.extend_from_slice(b"\\t"),
                    '\x0c' => out.extend_from_slice(b"\\f"),
                    '\x0b' => out.extend_from_slice(b"\\v"),
                    '\x08' => out.extend_from_slice(b"\\b"),
                    '\x07' => out.extend_from_slice(b"\\a"),
                    '\x1b' => out.extend_from_slice(b"\\e"),
                    ' '..='~' => out.push(c as u8),
                    c if utf8_external && is_print(c) => {
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
                    }
                    c if (c as u32) < 0x10000 => {
                        let _ = write!(out, "\\u{:04X}", c as u32);
                    }
                    c => {
                        let _ = write!(out, "\\u{{{:X}}}", c as u32);
                    }
                }
            }
            for &b in chunk.invalid() {
                let _ = write!(out, "\\x{b:02X}");
            }
        }
    }

    /// For an ASCII-8BIT string.
    pub fn binary(value: &[u8], out: &mut Vec<u8>) {
        for (i, &b) in value.iter().enumerate() {
            match b {
                b'"' => out.extend_from_slice(b"\\\""),
                b'\\' => out.extend_from_slice(b"\\\\"),
                b'#' if matches!(value.get(i + 1), Some(b'$' | b'@' | b'{')) => {
                    out.extend_from_slice(b"\\#")
                }
                b'\n' => out.extend_from_slice(b"\\n"),
                b'\r' => out.extend_from_slice(b"\\r"),
                b'\t' => out.extend_from_slice(b"\\t"),
                0x0c => out.extend_from_slice(b"\\f"),
                0x0b => out.extend_from_slice(b"\\v"),
                0x08 => out.extend_from_slice(b"\\b"),
                0x07 => out.extend_from_slice(b"\\a"),
                0x1b => out.extend_from_slice(b"\\e"),
                0x20..=0x7e => out.push(b),
                _ => {
                    let _ = write!(out, "\\x{b:02X}");
                }
            }
        }
    }

    /// Whether `inspect` keeps a non-ASCII character as is in a UTF-8
    /// string under a UTF-8 default external encoding (Onigmo's `print`,
    /// minus U+0085). Generated on Ruby 3.3.6 by checking `c.inspect` for
    /// every code point.
    pub fn is_print(c: char) -> bool {
        let cp = c as u32;
        let i = PRINT.partition_point(|&(_, hi)| hi < cp);
        PRINT.get(i).is_some_and(|&(lo, _)| lo <= cp)
    }

    static PRINT: [(u32, u32); 708] = [
        (0xA0, 0x377),
        (0x37A, 0x37F),
        (0x384, 0x38A),
        (0x38C, 0x38C),
        (0x38E, 0x3A1),
        (0x3A3, 0x52F),
        (0x531, 0x556),
        (0x559, 0x58A),
        (0x58D, 0x58F),
        (0x591, 0x5C7),
        (0x5D0, 0x5EA),
        (0x5EF, 0x5F4),
        (0x600, 0x70D),
        (0x70F, 0x74A),
        (0x74D, 0x7B1),
        (0x7C0, 0x7FA),
        (0x7FD, 0x82D),
        (0x830, 0x83E),
        (0x840, 0x85B),
        (0x85E, 0x85E),
        (0x860, 0x86A),
        (0x870, 0x88E),
        (0x890, 0x891),
        (0x898, 0x983),
        (0x985, 0x98C),
        (0x98F, 0x990),
        (0x993, 0x9A8),
        (0x9AA, 0x9B0),
        (0x9B2, 0x9B2),
        (0x9B6, 0x9B9),
        (0x9BC, 0x9C4),
        (0x9C7, 0x9C8),
        (0x9CB, 0x9CE),
        (0x9D7, 0x9D7),
        (0x9DC, 0x9DD),
        (0x9DF, 0x9E3),
        (0x9E6, 0x9FE),
        (0xA01, 0xA03),
        (0xA05, 0xA0A),
        (0xA0F, 0xA10),
        (0xA13, 0xA28),
        (0xA2A, 0xA30),
        (0xA32, 0xA33),
        (0xA35, 0xA36),
        (0xA38, 0xA39),
        (0xA3C, 0xA3C),
        (0xA3E, 0xA42),
        (0xA47, 0xA48),
        (0xA4B, 0xA4D),
        (0xA51, 0xA51),
        (0xA59, 0xA5C),
        (0xA5E, 0xA5E),
        (0xA66, 0xA76),
        (0xA81, 0xA83),
        (0xA85, 0xA8D),
        (0xA8F, 0xA91),
        (0xA93, 0xAA8),
        (0xAAA, 0xAB0),
        (0xAB2, 0xAB3),
        (0xAB5, 0xAB9),
        (0xABC, 0xAC5),
        (0xAC7, 0xAC9),
        (0xACB, 0xACD),
        (0xAD0, 0xAD0),
        (0xAE0, 0xAE3),
        (0xAE6, 0xAF1),
        (0xAF9, 0xAFF),
        (0xB01, 0xB03),
        (0xB05, 0xB0C),
        (0xB0F, 0xB10),
        (0xB13, 0xB28),
        (0xB2A, 0xB30),
        (0xB32, 0xB33),
        (0xB35, 0xB39),
        (0xB3C, 0xB44),
        (0xB47, 0xB48),
        (0xB4B, 0xB4D),
        (0xB55, 0xB57),
        (0xB5C, 0xB5D),
        (0xB5F, 0xB63),
        (0xB66, 0xB77),
        (0xB82, 0xB83),
        (0xB85, 0xB8A),
        (0xB8E, 0xB90),
        (0xB92, 0xB95),
        (0xB99, 0xB9A),
        (0xB9C, 0xB9C),
        (0xB9E, 0xB9F),
        (0xBA3, 0xBA4),
        (0xBA8, 0xBAA),
        (0xBAE, 0xBB9),
        (0xBBE, 0xBC2),
        (0xBC6, 0xBC8),
        (0xBCA, 0xBCD),
        (0xBD0, 0xBD0),
        (0xBD7, 0xBD7),
        (0xBE6, 0xBFA),
        (0xC00, 0xC0C),
        (0xC0E, 0xC10),
        (0xC12, 0xC28),
        (0xC2A, 0xC39),
        (0xC3C, 0xC44),
        (0xC46, 0xC48),
        (0xC4A, 0xC4D),
        (0xC55, 0xC56),
        (0xC58, 0xC5A),
        (0xC5D, 0xC5D),
        (0xC60, 0xC63),
        (0xC66, 0xC6F),
        (0xC77, 0xC8C),
        (0xC8E, 0xC90),
        (0xC92, 0xCA8),
        (0xCAA, 0xCB3),
        (0xCB5, 0xCB9),
        (0xCBC, 0xCC4),
        (0xCC6, 0xCC8),
        (0xCCA, 0xCCD),
        (0xCD5, 0xCD6),
        (0xCDD, 0xCDE),
        (0xCE0, 0xCE3),
        (0xCE6, 0xCEF),
        (0xCF1, 0xCF3),
        (0xD00, 0xD0C),
        (0xD0E, 0xD10),
        (0xD12, 0xD44),
        (0xD46, 0xD48),
        (0xD4A, 0xD4F),
        (0xD54, 0xD63),
        (0xD66, 0xD7F),
        (0xD81, 0xD83),
        (0xD85, 0xD96),
        (0xD9A, 0xDB1),
        (0xDB3, 0xDBB),
        (0xDBD, 0xDBD),
        (0xDC0, 0xDC6),
        (0xDCA, 0xDCA),
        (0xDCF, 0xDD4),
        (0xDD6, 0xDD6),
        (0xDD8, 0xDDF),
        (0xDE6, 0xDEF),
        (0xDF2, 0xDF4),
        (0xE01, 0xE3A),
        (0xE3F, 0xE5B),
        (0xE81, 0xE82),
        (0xE84, 0xE84),
        (0xE86, 0xE8A),
        (0xE8C, 0xEA3),
        (0xEA5, 0xEA5),
        (0xEA7, 0xEBD),
        (0xEC0, 0xEC4),
        (0xEC6, 0xEC6),
        (0xEC8, 0xECE),
        (0xED0, 0xED9),
        (0xEDC, 0xEDF),
        (0xF00, 0xF47),
        (0xF49, 0xF6C),
        (0xF71, 0xF97),
        (0xF99, 0xFBC),
        (0xFBE, 0xFCC),
        (0xFCE, 0xFDA),
        (0x1000, 0x10C5),
        (0x10C7, 0x10C7),
        (0x10CD, 0x10CD),
        (0x10D0, 0x1248),
        (0x124A, 0x124D),
        (0x1250, 0x1256),
        (0x1258, 0x1258),
        (0x125A, 0x125D),
        (0x1260, 0x1288),
        (0x128A, 0x128D),
        (0x1290, 0x12B0),
        (0x12B2, 0x12B5),
        (0x12B8, 0x12BE),
        (0x12C0, 0x12C0),
        (0x12C2, 0x12C5),
        (0x12C8, 0x12D6),
        (0x12D8, 0x1310),
        (0x1312, 0x1315),
        (0x1318, 0x135A),
        (0x135D, 0x137C),
        (0x1380, 0x1399),
        (0x13A0, 0x13F5),
        (0x13F8, 0x13FD),
        (0x1400, 0x169C),
        (0x16A0, 0x16F8),
        (0x1700, 0x1715),
        (0x171F, 0x1736),
        (0x1740, 0x1753),
        (0x1760, 0x176C),
        (0x176E, 0x1770),
        (0x1772, 0x1773),
        (0x1780, 0x17DD),
        (0x17E0, 0x17E9),
        (0x17F0, 0x17F9),
        (0x1800, 0x1819),
        (0x1820, 0x1878),
        (0x1880, 0x18AA),
        (0x18B0, 0x18F5),
        (0x1900, 0x191E),
        (0x1920, 0x192B),
        (0x1930, 0x193B),
        (0x1940, 0x1940),
        (0x1944, 0x196D),
        (0x1970, 0x1974),
        (0x1980, 0x19AB),
        (0x19B0, 0x19C9),
        (0x19D0, 0x19DA),
        (0x19DE, 0x1A1B),
        (0x1A1E, 0x1A5E),
        (0x1A60, 0x1A7C),
        (0x1A7F, 0x1A89),
        (0x1A90, 0x1A99),
        (0x1AA0, 0x1AAD),
        (0x1AB0, 0x1ACE),
        (0x1B00, 0x1B4C),
        (0x1B50, 0x1B7E),
        (0x1B80, 0x1BF3),
        (0x1BFC, 0x1C37),
        (0x1C3B, 0x1C49),
        (0x1C4D, 0x1C88),
        (0x1C90, 0x1CBA),
        (0x1CBD, 0x1CC7),
        (0x1CD0, 0x1CFA),
        (0x1D00, 0x1F15),
        (0x1F18, 0x1F1D),
        (0x1F20, 0x1F45),
        (0x1F48, 0x1F4D),
        (0x1F50, 0x1F57),
        (0x1F59, 0x1F59),
        (0x1F5B, 0x1F5B),
        (0x1F5D, 0x1F5D),
        (0x1F5F, 0x1F7D),
        (0x1F80, 0x1FB4),
        (0x1FB6, 0x1FC4),
        (0x1FC6, 0x1FD3),
        (0x1FD6, 0x1FDB),
        (0x1FDD, 0x1FEF),
        (0x1FF2, 0x1FF4),
        (0x1FF6, 0x1FFE),
        (0x2000, 0x2027),
        (0x202A, 0x2064),
        (0x2066, 0x2071),
        (0x2074, 0x208E),
        (0x2090, 0x209C),
        (0x20A0, 0x20C0),
        (0x20D0, 0x20F0),
        (0x2100, 0x218B),
        (0x2190, 0x2426),
        (0x2440, 0x244A),
        (0x2460, 0x2B73),
        (0x2B76, 0x2B95),
        (0x2B97, 0x2CF3),
        (0x2CF9, 0x2D25),
        (0x2D27, 0x2D27),
        (0x2D2D, 0x2D2D),
        (0x2D30, 0x2D67),
        (0x2D6F, 0x2D70),
        (0x2D7F, 0x2D96),
        (0x2DA0, 0x2DA6),
        (0x2DA8, 0x2DAE),
        (0x2DB0, 0x2DB6),
        (0x2DB8, 0x2DBE),
        (0x2DC0, 0x2DC6),
        (0x2DC8, 0x2DCE),
        (0x2DD0, 0x2DD6),
        (0x2DD8, 0x2DDE),
        (0x2DE0, 0x2E5D),
        (0x2E80, 0x2E99),
        (0x2E9B, 0x2EF3),
        (0x2F00, 0x2FD5),
        (0x2FF0, 0x2FFB),
        (0x3000, 0x303F),
        (0x3041, 0x3096),
        (0x3099, 0x30FF),
        (0x3105, 0x312F),
        (0x3131, 0x318E),
        (0x3190, 0x31E3),
        (0x31F0, 0x321E),
        (0x3220, 0xA48C),
        (0xA490, 0xA4C6),
        (0xA4D0, 0xA62B),
        (0xA640, 0xA6F7),
        (0xA700, 0xA7CA),
        (0xA7D0, 0xA7D1),
        (0xA7D3, 0xA7D3),
        (0xA7D5, 0xA7D9),
        (0xA7F2, 0xA82C),
        (0xA830, 0xA839),
        (0xA840, 0xA877),
        (0xA880, 0xA8C5),
        (0xA8CE, 0xA8D9),
        (0xA8E0, 0xA953),
        (0xA95F, 0xA97C),
        (0xA980, 0xA9CD),
        (0xA9CF, 0xA9D9),
        (0xA9DE, 0xA9FE),
        (0xAA00, 0xAA36),
        (0xAA40, 0xAA4D),
        (0xAA50, 0xAA59),
        (0xAA5C, 0xAAC2),
        (0xAADB, 0xAAF6),
        (0xAB01, 0xAB06),
        (0xAB09, 0xAB0E),
        (0xAB11, 0xAB16),
        (0xAB20, 0xAB26),
        (0xAB28, 0xAB2E),
        (0xAB30, 0xAB6B),
        (0xAB70, 0xABED),
        (0xABF0, 0xABF9),
        (0xAC00, 0xD7A3),
        (0xD7B0, 0xD7C6),
        (0xD7CB, 0xD7FB),
        (0xE000, 0xFA6D),
        (0xFA70, 0xFAD9),
        (0xFB00, 0xFB06),
        (0xFB13, 0xFB17),
        (0xFB1D, 0xFB36),
        (0xFB38, 0xFB3C),
        (0xFB3E, 0xFB3E),
        (0xFB40, 0xFB41),
        (0xFB43, 0xFB44),
        (0xFB46, 0xFBC2),
        (0xFBD3, 0xFD8F),
        (0xFD92, 0xFDC7),
        (0xFDCF, 0xFDCF),
        (0xFDF0, 0xFE19),
        (0xFE20, 0xFE52),
        (0xFE54, 0xFE66),
        (0xFE68, 0xFE6B),
        (0xFE70, 0xFE74),
        (0xFE76, 0xFEFC),
        (0xFEFF, 0xFEFF),
        (0xFF01, 0xFFBE),
        (0xFFC2, 0xFFC7),
        (0xFFCA, 0xFFCF),
        (0xFFD2, 0xFFD7),
        (0xFFDA, 0xFFDC),
        (0xFFE0, 0xFFE6),
        (0xFFE8, 0xFFEE),
        (0xFFF9, 0xFFFD),
        (0x10000, 0x1000B),
        (0x1000D, 0x10026),
        (0x10028, 0x1003A),
        (0x1003C, 0x1003D),
        (0x1003F, 0x1004D),
        (0x10050, 0x1005D),
        (0x10080, 0x100FA),
        (0x10100, 0x10102),
        (0x10107, 0x10133),
        (0x10137, 0x1018E),
        (0x10190, 0x1019C),
        (0x101A0, 0x101A0),
        (0x101D0, 0x101FD),
        (0x10280, 0x1029C),
        (0x102A0, 0x102D0),
        (0x102E0, 0x102FB),
        (0x10300, 0x10323),
        (0x1032D, 0x1034A),
        (0x10350, 0x1037A),
        (0x10380, 0x1039D),
        (0x1039F, 0x103C3),
        (0x103C8, 0x103D5),
        (0x10400, 0x1049D),
        (0x104A0, 0x104A9),
        (0x104B0, 0x104D3),
        (0x104D8, 0x104FB),
        (0x10500, 0x10527),
        (0x10530, 0x10563),
        (0x1056F, 0x1057A),
        (0x1057C, 0x1058A),
        (0x1058C, 0x10592),
        (0x10594, 0x10595),
        (0x10597, 0x105A1),
        (0x105A3, 0x105B1),
        (0x105B3, 0x105B9),
        (0x105BB, 0x105BC),
        (0x10600, 0x10736),
        (0x10740, 0x10755),
        (0x10760, 0x10767),
        (0x10780, 0x10785),
        (0x10787, 0x107B0),
        (0x107B2, 0x107BA),
        (0x10800, 0x10805),
        (0x10808, 0x10808),
        (0x1080A, 0x10835),
        (0x10837, 0x10838),
        (0x1083C, 0x1083C),
        (0x1083F, 0x10855),
        (0x10857, 0x1089E),
        (0x108A7, 0x108AF),
        (0x108E0, 0x108F2),
        (0x108F4, 0x108F5),
        (0x108FB, 0x1091B),
        (0x1091F, 0x10939),
        (0x1093F, 0x1093F),
        (0x10980, 0x109B7),
        (0x109BC, 0x109CF),
        (0x109D2, 0x10A03),
        (0x10A05, 0x10A06),
        (0x10A0C, 0x10A13),
        (0x10A15, 0x10A17),
        (0x10A19, 0x10A35),
        (0x10A38, 0x10A3A),
        (0x10A3F, 0x10A48),
        (0x10A50, 0x10A58),
        (0x10A60, 0x10A9F),
        (0x10AC0, 0x10AE6),
        (0x10AEB, 0x10AF6),
        (0x10B00, 0x10B35),
        (0x10B39, 0x10B55),
        (0x10B58, 0x10B72),
        (0x10B78, 0x10B91),
        (0x10B99, 0x10B9C),
        (0x10BA9, 0x10BAF),
        (0x10C00, 0x10C48),
        (0x10C80, 0x10CB2),
        (0x10CC0, 0x10CF2),
        (0x10CFA, 0x10D27),
        (0x10D30, 0x10D39),
        (0x10E60, 0x10E7E),
        (0x10E80, 0x10EA9),
        (0x10EAB, 0x10EAD),
        (0x10EB0, 0x10EB1),
        (0x10EFD, 0x10F27),
        (0x10F30, 0x10F59),
        (0x10F70, 0x10F89),
        (0x10FB0, 0x10FCB),
        (0x10FE0, 0x10FF6),
        (0x11000, 0x1104D),
        (0x11052, 0x11075),
        (0x1107F, 0x110C2),
        (0x110CD, 0x110CD),
        (0x110D0, 0x110E8),
        (0x110F0, 0x110F9),
        (0x11100, 0x11134),
        (0x11136, 0x11147),
        (0x11150, 0x11176),
        (0x11180, 0x111DF),
        (0x111E1, 0x111F4),
        (0x11200, 0x11211),
        (0x11213, 0x11241),
        (0x11280, 0x11286),
        (0x11288, 0x11288),
        (0x1128A, 0x1128D),
        (0x1128F, 0x1129D),
        (0x1129F, 0x112A9),
        (0x112B0, 0x112EA),
        (0x112F0, 0x112F9),
        (0x11300, 0x11303),
        (0x11305, 0x1130C),
        (0x1130F, 0x11310),
        (0x11313, 0x11328),
        (0x1132A, 0x11330),
        (0x11332, 0x11333),
        (0x11335, 0x11339),
        (0x1133B, 0x11344),
        (0x11347, 0x11348),
        (0x1134B, 0x1134D),
        (0x11350, 0x11350),
        (0x11357, 0x11357),
        (0x1135D, 0x11363),
        (0x11366, 0x1136C),
        (0x11370, 0x11374),
        (0x11400, 0x1145B),
        (0x1145D, 0x11461),
        (0x11480, 0x114C7),
        (0x114D0, 0x114D9),
        (0x11580, 0x115B5),
        (0x115B8, 0x115DD),
        (0x11600, 0x11644),
        (0x11650, 0x11659),
        (0x11660, 0x1166C),
        (0x11680, 0x116B9),
        (0x116C0, 0x116C9),
        (0x11700, 0x1171A),
        (0x1171D, 0x1172B),
        (0x11730, 0x11746),
        (0x11800, 0x1183B),
        (0x118A0, 0x118F2),
        (0x118FF, 0x11906),
        (0x11909, 0x11909),
        (0x1190C, 0x11913),
        (0x11915, 0x11916),
        (0x11918, 0x11935),
        (0x11937, 0x11938),
        (0x1193B, 0x11946),
        (0x11950, 0x11959),
        (0x119A0, 0x119A7),
        (0x119AA, 0x119D7),
        (0x119DA, 0x119E4),
        (0x11A00, 0x11A47),
        (0x11A50, 0x11AA2),
        (0x11AB0, 0x11AF8),
        (0x11B00, 0x11B09),
        (0x11C00, 0x11C08),
        (0x11C0A, 0x11C36),
        (0x11C38, 0x11C45),
        (0x11C50, 0x11C6C),
        (0x11C70, 0x11C8F),
        (0x11C92, 0x11CA7),
        (0x11CA9, 0x11CB6),
        (0x11D00, 0x11D06),
        (0x11D08, 0x11D09),
        (0x11D0B, 0x11D36),
        (0x11D3A, 0x11D3A),
        (0x11D3C, 0x11D3D),
        (0x11D3F, 0x11D47),
        (0x11D50, 0x11D59),
        (0x11D60, 0x11D65),
        (0x11D67, 0x11D68),
        (0x11D6A, 0x11D8E),
        (0x11D90, 0x11D91),
        (0x11D93, 0x11D98),
        (0x11DA0, 0x11DA9),
        (0x11EE0, 0x11EF8),
        (0x11F00, 0x11F10),
        (0x11F12, 0x11F3A),
        (0x11F3E, 0x11F59),
        (0x11FB0, 0x11FB0),
        (0x11FC0, 0x11FF1),
        (0x11FFF, 0x12399),
        (0x12400, 0x1246E),
        (0x12470, 0x12474),
        (0x12480, 0x12543),
        (0x12F90, 0x12FF2),
        (0x13000, 0x13455),
        (0x14400, 0x14646),
        (0x16800, 0x16A38),
        (0x16A40, 0x16A5E),
        (0x16A60, 0x16A69),
        (0x16A6E, 0x16ABE),
        (0x16AC0, 0x16AC9),
        (0x16AD0, 0x16AED),
        (0x16AF0, 0x16AF5),
        (0x16B00, 0x16B45),
        (0x16B50, 0x16B59),
        (0x16B5B, 0x16B61),
        (0x16B63, 0x16B77),
        (0x16B7D, 0x16B8F),
        (0x16E40, 0x16E9A),
        (0x16F00, 0x16F4A),
        (0x16F4F, 0x16F87),
        (0x16F8F, 0x16F9F),
        (0x16FE0, 0x16FE4),
        (0x16FF0, 0x16FF1),
        (0x17000, 0x187F7),
        (0x18800, 0x18CD5),
        (0x18D00, 0x18D08),
        (0x1AFF0, 0x1AFF3),
        (0x1AFF5, 0x1AFFB),
        (0x1AFFD, 0x1AFFE),
        (0x1B000, 0x1B122),
        (0x1B132, 0x1B132),
        (0x1B150, 0x1B152),
        (0x1B155, 0x1B155),
        (0x1B164, 0x1B167),
        (0x1B170, 0x1B2FB),
        (0x1BC00, 0x1BC6A),
        (0x1BC70, 0x1BC7C),
        (0x1BC80, 0x1BC88),
        (0x1BC90, 0x1BC99),
        (0x1BC9C, 0x1BCA3),
        (0x1CF00, 0x1CF2D),
        (0x1CF30, 0x1CF46),
        (0x1CF50, 0x1CFC3),
        (0x1D000, 0x1D0F5),
        (0x1D100, 0x1D126),
        (0x1D129, 0x1D1EA),
        (0x1D200, 0x1D245),
        (0x1D2C0, 0x1D2D3),
        (0x1D2E0, 0x1D2F3),
        (0x1D300, 0x1D356),
        (0x1D360, 0x1D378),
        (0x1D400, 0x1D454),
        (0x1D456, 0x1D49C),
        (0x1D49E, 0x1D49F),
        (0x1D4A2, 0x1D4A2),
        (0x1D4A5, 0x1D4A6),
        (0x1D4A9, 0x1D4AC),
        (0x1D4AE, 0x1D4B9),
        (0x1D4BB, 0x1D4BB),
        (0x1D4BD, 0x1D4C3),
        (0x1D4C5, 0x1D505),
        (0x1D507, 0x1D50A),
        (0x1D50D, 0x1D514),
        (0x1D516, 0x1D51C),
        (0x1D51E, 0x1D539),
        (0x1D53B, 0x1D53E),
        (0x1D540, 0x1D544),
        (0x1D546, 0x1D546),
        (0x1D54A, 0x1D550),
        (0x1D552, 0x1D6A5),
        (0x1D6A8, 0x1D7CB),
        (0x1D7CE, 0x1DA8B),
        (0x1DA9B, 0x1DA9F),
        (0x1DAA1, 0x1DAAF),
        (0x1DF00, 0x1DF1E),
        (0x1DF25, 0x1DF2A),
        (0x1E000, 0x1E006),
        (0x1E008, 0x1E018),
        (0x1E01B, 0x1E021),
        (0x1E023, 0x1E024),
        (0x1E026, 0x1E02A),
        (0x1E030, 0x1E06D),
        (0x1E08F, 0x1E08F),
        (0x1E100, 0x1E12C),
        (0x1E130, 0x1E13D),
        (0x1E140, 0x1E149),
        (0x1E14E, 0x1E14F),
        (0x1E290, 0x1E2AE),
        (0x1E2C0, 0x1E2F9),
        (0x1E2FF, 0x1E2FF),
        (0x1E4D0, 0x1E4F9),
        (0x1E7E0, 0x1E7E6),
        (0x1E7E8, 0x1E7EB),
        (0x1E7ED, 0x1E7EE),
        (0x1E7F0, 0x1E7FE),
        (0x1E800, 0x1E8C4),
        (0x1E8C7, 0x1E8D6),
        (0x1E900, 0x1E94B),
        (0x1E950, 0x1E959),
        (0x1E95E, 0x1E95F),
        (0x1EC71, 0x1ECB4),
        (0x1ED01, 0x1ED3D),
        (0x1EE00, 0x1EE03),
        (0x1EE05, 0x1EE1F),
        (0x1EE21, 0x1EE22),
        (0x1EE24, 0x1EE24),
        (0x1EE27, 0x1EE27),
        (0x1EE29, 0x1EE32),
        (0x1EE34, 0x1EE37),
        (0x1EE39, 0x1EE39),
        (0x1EE3B, 0x1EE3B),
        (0x1EE42, 0x1EE42),
        (0x1EE47, 0x1EE47),
        (0x1EE49, 0x1EE49),
        (0x1EE4B, 0x1EE4B),
        (0x1EE4D, 0x1EE4F),
        (0x1EE51, 0x1EE52),
        (0x1EE54, 0x1EE54),
        (0x1EE57, 0x1EE57),
        (0x1EE59, 0x1EE59),
        (0x1EE5B, 0x1EE5B),
        (0x1EE5D, 0x1EE5D),
        (0x1EE5F, 0x1EE5F),
        (0x1EE61, 0x1EE62),
        (0x1EE64, 0x1EE64),
        (0x1EE67, 0x1EE6A),
        (0x1EE6C, 0x1EE72),
        (0x1EE74, 0x1EE77),
        (0x1EE79, 0x1EE7C),
        (0x1EE7E, 0x1EE7E),
        (0x1EE80, 0x1EE89),
        (0x1EE8B, 0x1EE9B),
        (0x1EEA1, 0x1EEA3),
        (0x1EEA5, 0x1EEA9),
        (0x1EEAB, 0x1EEBB),
        (0x1EEF0, 0x1EEF1),
        (0x1F000, 0x1F02B),
        (0x1F030, 0x1F093),
        (0x1F0A0, 0x1F0AE),
        (0x1F0B1, 0x1F0BF),
        (0x1F0C1, 0x1F0CF),
        (0x1F0D1, 0x1F0F5),
        (0x1F100, 0x1F1AD),
        (0x1F1E6, 0x1F202),
        (0x1F210, 0x1F23B),
        (0x1F240, 0x1F248),
        (0x1F250, 0x1F251),
        (0x1F260, 0x1F265),
        (0x1F300, 0x1F6D7),
        (0x1F6DC, 0x1F6EC),
        (0x1F6F0, 0x1F6FC),
        (0x1F700, 0x1F776),
        (0x1F77B, 0x1F7D9),
        (0x1F7E0, 0x1F7EB),
        (0x1F7F0, 0x1F7F0),
        (0x1F800, 0x1F80B),
        (0x1F810, 0x1F847),
        (0x1F850, 0x1F859),
        (0x1F860, 0x1F887),
        (0x1F890, 0x1F8AD),
        (0x1F8B0, 0x1F8B1),
        (0x1F900, 0x1FA53),
        (0x1FA60, 0x1FA6D),
        (0x1FA70, 0x1FA7C),
        (0x1FA80, 0x1FA88),
        (0x1FA90, 0x1FABD),
        (0x1FABF, 0x1FAC5),
        (0x1FACE, 0x1FADB),
        (0x1FAE0, 0x1FAE8),
        (0x1FAF0, 0x1FAF8),
        (0x1FB00, 0x1FB92),
        (0x1FB94, 0x1FBCA),
        (0x1FBF0, 0x1FBF9),
        (0x20000, 0x2A6DF),
        (0x2A700, 0x2B739),
        (0x2B740, 0x2B81D),
        (0x2B820, 0x2CEA1),
        (0x2CEB0, 0x2EBE0),
        (0x2F800, 0x2FA1D),
        (0x30000, 0x3134A),
        (0x31350, 0x323AF),
        (0xE0001, 0xE0001),
        (0xE0020, 0xE007F),
        (0xE0100, 0xE01EF),
        (0xF0000, 0xFFFFD),
        (0x100000, 0x10FFFD),
    ];
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inspect(value: &[u8], utf8: bool) -> String {
        let mut out = vec![];
        ruby_inspect::utf8(value, utf8, &mut out);
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn inspect_matches_ruby() {
        assert_eq!(
            inspect(
                "é\t\u{85}\u{a0}\u{2028}\u{200b}\0\x7f\u{e0080}\u{10ffff}\u{e0001}\x1b".as_bytes(),
                true
            ),
            "é\\t\\u0085\u{a0}\\u2028\u{200b}\\u0000\\u007F\\u{E0080}\\u{10FFFF}\u{e0001}\\e"
        );
        assert_eq!(inspect(b"\xff#{#\\{\"", true), "\\xFF\\#{#\\\\{\\\"");
        assert_eq!(inspect("é#x".as_bytes(), false), "\\u00E9#x");
    }

    #[test]
    fn dstr_splits() {
        assert!(splits_into_dstr(b"a\nb", true));
        assert!(!splits_into_dstr(b"a\n", true));
        assert!(!splits_into_dstr(b"a\\\nb", true));
        assert!(!splits_into_dstr(b"a\\\r\nb", true));
        assert!(splits_into_dstr(b"a\\\\\nb", true));
        assert!(splits_into_dstr(b"a\\\nb", false));
        assert!(splits_into_dstr(b"a\\\\\nb", false));
        assert!(!splits_into_dstr(b"a\\'b", false));
    }

    #[test]
    fn line_end_plus() {
        assert!(plus_before_newline(b"'a' +\n 'b'"));
        assert!(plus_before_newline(b"'a' + \r\n 'b'"));
        assert!(!plus_before_newline(b"'a'\n + 'b'"));
    }
}
