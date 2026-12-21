//! `Style/NegativeArrayIndex`, matched on Prism's AST.
//!
//! Upstream's `on_send` runs for every Parser `(send recv :[] ...)`: an
//! index or explicit `.[]`/`&.[]` call, and the target of `a[i] op= v`,
//! `a[i] ||= v` and `a[i] &&= v` (Prism's `Index*WriteNode`s; `a[i] = v` and
//! multiple-assignment targets are `[]=`). The rest follows upstream step by
//! step, with Parser's view of each node rebuilt from Prism:
//!
//! - `length_subtraction?` is `(send (send $_ {:length :size :count}) :-
//!   (int $_))`: plain sends (no `&.`, no block or `&blk`, no arguments on
//!   the length call) and a Parser `int`, which includes `__LINE__` and,
//!   under parser_whitequark, `+ 1` (a sign and whitespace before the
//!   literal; Prism and its translation keep the `+@` send).
//! - `Node#receiver` is a send's (or a literal block's send's) receiver and
//!   a `defs`'s; every other node, `super`/`yield`/`defined?` included, has
//!   none. `method_name` of a block is its send's.
//! - `extract_inner_end` unwraps any Parser node with exactly one child:
//!   parentheses and `begin ... end` around one statement, `defined?`,
//!   one-argument `yield`/`super`/`return`/`break`/`next`, one-element arrays.
//!   (A node with one non-node child, `(lvar :x)` say, unwraps to that value,
//!   which never matches; keeping the node instead gives the same result.)
//! - Receivers are compared by their source text as Parser's buffer holds it.
//!
//! `arr[0..(length - 1)]` with a preserving receiver raises in upstream's
//! `receivers_match_strict?` (`nil.source`); that is reproduced as a cop error.

use super::nodes::{Kind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::Node;

pub const COP_NAME: &str = "Style/NegativeArrayIndex";

const LENGTH_METHODS: [&[u8]; 3] = [b"length", b"size", b"count"];
const PRESERVING_METHODS: [&[u8]; 4] = [b"sort", b"reverse", b"shuffle", b"rotate"];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NegativeArrayIndex),
    notes: "verified 0 diffs: spec corpus, 5 default repos, TargetRubyVersion 2.7/3.4 and Safe variants on 3 repos, -a/-A autocorrect, edge files (spaced signs, CRLF, BOM, heredocs, &., cop error)",
};

pub struct NegativeArrayIndex;

struct Configured {
    correction_safe: bool,
}

impl super::NativeCop for NegativeArrayIndex {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `safe_autocorrect?`: `cop_config.fetch('Safe', true) &&
        // cop_config.fetch('SafeAutoCorrect', true)`.
        let fetch = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            correction_safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut checker = Checker {
            source: file.source,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            correction_safe: self.correction_safe,
            offenses: vec![],
            errors: vec![],
        };
        checker.walk(file.nodes());
        let idx = file.source.line_index();
        for begin in checker.errors {
            let (line, column) = idx.line_col(begin);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `source' for nil".into(),
            });
        }
        checker.offenses
    }
}

struct Checker<'a> {
    source: &'a SourceFile,
    whitequark: bool,
    correction_safe: bool,
    offenses: Vec<Offense>,
    /// Start offsets of the sends whose callback raised.
    errors: Vec<usize>,
}

/// The outcome of `range_with_length_subtraction?`.
enum RangeMatch<'pr> {
    No,
    /// The `irange`/`erange` and the index.
    Yes(ruby_prism::RangeNode<'pr>, String),
    /// `receivers_match_strict?` called `nil.source`.
    Raises,
}

impl<'a> Checker<'a> {
    /// `on_send` for a Parser `(send receiver :[] first_arg ...)` starting at
    /// `start`.
    fn on_index(&mut self, receiver: Option<Node<'_>>, first_arg: Option<Node<'_>>, start: usize) {
        let Some(index_arg) = first_arg else {
            return;
        };
        // A receiverless `[]` send does not parse.
        let Some(receiver) = receiver else {
            return;
        };
        let range_node = match index_arg.as_parentheses_node() {
            Some(p) => p
                .body()
                .and_then(first_statement)
                .and_then(|n| n.as_range_node()),
            None => index_arg.as_range_node(),
        };
        if let Some(range) = range_node {
            match self.range_with_length_subtraction(range, &receiver) {
                RangeMatch::No => {}
                RangeMatch::Raises => {
                    self.errors.push(start);
                    return;
                }
                RangeMatch::Yes(range, index) => {
                    self.handle_range_pattern(&receiver, &range, &index, &index_arg);
                    return;
                }
            }
        }
        self.handle_simple_index_pattern(&receiver, &index_arg);
    }

    fn handle_simple_index_pattern(&mut self, receiver: &Node<'_>, index_arg: &Node<'_>) {
        let Some((length_receiver, index)) = self.length_subtraction(index_arg) else {
            return;
        };
        if !self.receivers_match(length_receiver.as_ref(), receiver) {
            return;
        }
        let recv = self.text(receiver);
        let message = format!(
            "Use `{recv}[-{index}]` instead of `{recv}[{}]`.",
            self.text(index_arg)
        );
        let loc = index_arg.location();
        self.add_offense(
            loc.start() as usize,
            loc.end() as usize,
            message,
            loc.start() as usize,
            loc.end() as usize,
            format!("-{index}").into_bytes(),
        );
    }

    fn range_with_length_subtraction<'pr>(
        &self,
        range: ruby_prism::RangeNode<'pr>,
        array_receiver: &Node<'_>,
    ) -> RangeMatch<'pr> {
        let (Some(range_start), Some(range_end)) = (range.left(), range.right()) else {
            return RangeMatch::No;
        };
        if !preserving_method(&range_start) {
            return RangeMatch::No;
        }
        let inner_child = extract_inner_end(&range_end);
        let inner_end = inner_child.as_ref().unwrap_or(&range_end);
        let Some((length_receiver, index)) = self.length_subtraction(inner_end) else {
            return RangeMatch::No;
        };
        // receivers_match_strict?
        if !preserving_method(array_receiver) {
            return RangeMatch::No;
        }
        let Some(length_receiver) = length_receiver else {
            return RangeMatch::Raises;
        };
        if !self.same_source(&length_receiver, array_receiver) {
            return RangeMatch::No;
        }
        RangeMatch::Yes(range, index)
    }

    fn handle_range_pattern(
        &mut self,
        receiver: &Node<'_>,
        range: &ruby_prism::RangeNode<'_>,
        index: &str,
        index_arg: &Node<'_>,
    ) {
        let range_end = range.right().expect("checked");
        let range_end = &range_end;
        let inner_child = extract_inner_end(range_end);
        let inner_end = inner_child.as_ref().unwrap_or(range_end);
        let range_op = if range.is_exclude_end() { "..." } else { ".." };
        let start_node = range.left().expect("checked");
        let range_start = self.text(&start_node);
        let end_expression = if range_end.as_parentheses_node().is_some() {
            self.text(range_end)
        } else {
            self.text(inner_end)
        };
        let range_without_parens = format!("{range_start}{range_op}{end_expression}");
        let recv = self.text(receiver);
        let parens = index_arg.as_parentheses_node().is_some();
        let (current, start, idx) = if parens {
            (
                format!("{recv}[({range_without_parens})]"),
                format!("({range_start}"),
                format!("{index})"),
            )
        } else {
            (
                format!("{recv}[{range_without_parens}]"),
                range_start.clone(),
                index.to_string(),
            )
        };
        let message = format!("Use `{recv}[{start}{range_op}-{idx}]` instead of `{current}`.");
        let mut replacement = Vec::new();
        if parens {
            replacement.push(b'(');
        }
        let sl = start_node.location();
        self.source
            .buffer_bytes(sl.start() as usize, sl.end() as usize, &mut replacement);
        replacement.extend_from_slice(range_op.as_bytes());
        replacement.push(b'-');
        replacement.extend_from_slice(index.as_bytes());
        if parens {
            replacement.push(b')');
        }
        let el = range_end.location();
        let al = index_arg.location();
        self.add_offense(
            el.start() as usize,
            el.end() as usize,
            message,
            al.start() as usize,
            al.end() as usize,
            replacement,
        );
    }

    fn add_offense(
        &mut self,
        begin: usize,
        end: usize,
        message: String,
        edit_begin: usize,
        edit_end: usize,
        replacement: Vec<u8>,
    ) {
        // `current_offense_locations`: one offense per range.
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin: edit_begin,
                end: edit_end,
                replacement,
                replacement_json: None,
            }],
            correction_safe: self.correction_safe,
            ..Default::default()
        });
    }

    /// `length_subtraction?`: `(send (send $_ {:length :size :count}) :-
    /// (int $_))`, with the index as decimal text when it is positive (the
    /// only case upstream goes on with).
    fn length_subtraction<'pr>(&self, node: &Node<'pr>) -> Option<(Option<Node<'pr>>, String)> {
        let call = node.as_call_node()?;
        if call.name().as_slice() != b"-" || call.is_safe_navigation() || call.block().is_some() {
            return None;
        }
        let args = call.arguments()?.arguments();
        if args.len() != 1 {
            return None;
        }
        let index = self.positive_int(&args.iter().next()?)?;
        let length = call.receiver()?.as_call_node()?;
        if length.is_safe_navigation()
            || !LENGTH_METHODS.contains(&length.name().as_slice())
            || length
                .arguments()
                .is_some_and(|a| !a.arguments().is_empty())
            || length.block().is_some()
        {
            return None;
        }
        Some((length.receiver(), index))
    }

    /// The value of a Parser `int` node as decimal text, if `node` is one
    /// and the value is positive.
    fn positive_int(&self, node: &Node<'_>) -> Option<String> {
        if let Some(i) = node.as_integer_node() {
            return positive_decimal(&i.value(), false);
        }
        if node.as_source_line_node().is_some() {
            let line = self
                .source
                .line_index()
                .line_of(node.location().start() as usize)
                + 1;
            return Some(line.to_string());
        }
        if self.whitequark {
            let call = node.as_call_node()?;
            let lit = super::util::signed_numeric(&call)?;
            let i = lit.as_integer_node()?;
            return positive_decimal(&i.value(), call.name().as_slice() == b"-@");
        }
        None
    }

    /// `receivers_match?`.
    fn receivers_match(
        &self,
        length_receiver: Option<&Node<'_>>,
        array_receiver: &Node<'_>,
    ) -> bool {
        let Some(length_receiver) = length_receiver else {
            return array_receiver.as_self_node().is_some();
        };
        if !(preserving_method(array_receiver) && preserving_method(length_receiver)) {
            return false;
        }
        if self.same_source(length_receiver, array_receiver) {
            return true;
        }
        let Some(base) = extract_base_receiver(array_receiver) else {
            return false;
        };
        match extract_base_receiver(length_receiver) {
            Some(other) => self.same_source(&base, &other),
            None => self.same_source(&base, length_receiver),
        }
    }

    /// `a.source == b.source`.
    fn same_source(&self, a: &Node<'_>, b: &Node<'_>) -> bool {
        let (la, lb) = (a.location(), b.location());
        if la.as_slice() == lb.as_slice() {
            return true;
        }
        let (mut x, mut y) = (Vec::new(), Vec::new());
        self.source
            .buffer_bytes(la.start() as usize, la.end() as usize, &mut x);
        self.source
            .buffer_bytes(lb.start() as usize, lb.end() as usize, &mut y);
        x == y
    }

    fn text(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        self.source
            .text(loc.start() as usize, loc.end() as usize)
            .into_owned()
    }
}

/// The first statement of a Parser `begin` (parentheses' body).
fn first_statement(body: Node<'_>) -> Option<Node<'_>> {
    if let Some(s) = body.as_statements_node() {
        return s.body().iter().next();
    }
    Some(body)
}

/// The only statement of `body`, if it has exactly one.
fn only_statement(body: Node<'_>) -> Option<Node<'_>> {
    if let Some(s) = body.as_statements_node() {
        let stmts = s.body();
        return if stmts.len() == 1 {
            stmts.iter().next()
        } else {
            None
        };
    }
    Some(body)
}

fn only_argument<'pr>(args: Option<ruby_prism::ArgumentsNode<'pr>>) -> Option<Node<'pr>> {
    let args = args?.arguments();
    if args.len() == 1 {
        args.iter().next()
    } else {
        None
    }
}

/// `extract_inner_end`: the only child of a Parser node with one child
/// (`None`: the node itself).
fn extract_inner_end<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(p) = node.as_parentheses_node() {
        p.body().and_then(only_statement)
    } else if let Some(b) = node.as_begin_node() {
        if b.begin_keyword_loc().is_some()
            && b.rescue_clause().is_none()
            && b.else_clause().is_none()
            && b.ensure_clause().is_none()
        {
            b.statements().and_then(|s| only_statement(s.as_node()))
        } else {
            None
        }
    } else if let Some(d) = node.as_defined_node() {
        Some(d.value())
    } else if let Some(y) = node.as_yield_node() {
        only_argument(y.arguments())
    } else if let Some(s) = node.as_super_node() {
        if s.block().is_none() {
            only_argument(s.arguments())
        } else {
            None
        }
    } else if let Some(r) = node.as_return_node() {
        only_argument(r.arguments())
    } else if let Some(b) = node.as_break_node() {
        only_argument(b.arguments())
    } else if let Some(n) = node.as_next_node() {
        only_argument(n.arguments())
    } else if let Some(a) = node.as_array_node() {
        let elements = a.elements();
        if elements.len() == 1 {
            elements.iter().next()
        } else {
            None
        }
    } else {
        None
    }
}

/// `Node#receiver` of the Parser node for `node`: a send's or literal
/// block's receiver, a `defs`'s; `nil` for every other node.
fn parser_receiver<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(call) = node.as_call_node() {
        return call.receiver();
    }
    if let Some(def) = node.as_def_node() {
        return def.receiver();
    }
    None
}

/// `method_name` of a node [`parser_receiver`] gives a receiver for.
fn method_name(node: &Node<'_>) -> Vec<u8> {
    if let Some(call) = node.as_call_node() {
        return call.name().as_slice().to_vec();
    }
    if let Some(def) = node.as_def_node() {
        return def.name().as_slice().to_vec();
    }
    vec![]
}

/// `preserving_method?`.
fn preserving_method(node: &Node<'_>) -> bool {
    match parser_receiver(node) {
        None => true,
        Some(receiver) => {
            PRESERVING_METHODS.contains(&method_name(node).as_slice())
                && preserving_method(&receiver)
        }
    }
}

/// `extract_base_receiver`.
fn extract_base_receiver<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let mut receiver = parser_receiver(node)?;
    while let Some(next) = parser_receiver(&receiver) {
        receiver = next;
    }
    Some(receiver)
}

/// `value` (negated if `negate`) as `Integer#to_s`, if it is positive.
fn positive_decimal(value: &ruby_prism::Integer<'_>, negate: bool) -> Option<String> {
    let (neg, digits) = value.to_u32_digits();
    let mut mag: Vec<u32> = digits.to_vec();
    while mag.last() == Some(&0) {
        mag.pop();
    }
    if mag.is_empty() || neg != negate {
        return None;
    }
    const BASE: u64 = 1_000_000_000;
    let mut chunks: Vec<u32> = vec![];
    while !mag.is_empty() {
        let mut rem: u64 = 0;
        for d in mag.iter_mut().rev() {
            let cur = (rem << 32) | u64::from(*d);
            *d = (cur / BASE) as u32;
            rem = cur % BASE;
        }
        chunks.push(rem as u32);
        while mag.last() == Some(&0) {
            mag.pop();
        }
    }
    let mut out = chunks.pop().expect("non-zero").to_string();
    for c in chunks.iter().rev() {
        out.push_str(&format!("{c:09}"));
    }
    Some(out)
}

/// The start of the Parser send: its receiver's start.
fn send_start(receiver: Option<&Node<'_>>, node_start: u32) -> usize {
    receiver.map_or(node_start, |r| r.location().start()) as usize
}

impl Checker<'_> {
    fn walk(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
        ]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                if node.name().as_slice() == b"[]" {
                    let receiver = node.receiver();
                    let start = send_start(receiver.as_ref(), node.location().start());
                    let first = node.arguments().and_then(|a| a.arguments().iter().next());
                    self.on_index(receiver, first, start);
                }
            } else if let Some(node) = node.as_index_operator_write_node() {
                let receiver = node.receiver();
                let start = send_start(receiver.as_ref(), node.location().start());
                let first = node.arguments().and_then(|a| a.arguments().iter().next());
                self.on_index(receiver, first, start);
            } else if let Some(node) = node.as_index_or_write_node() {
                let receiver = node.receiver();
                let start = send_start(receiver.as_ref(), node.location().start());
                let first = node.arguments().and_then(|a| a.arguments().iter().next());
                self.on_index(receiver, first, start);
            } else if let Some(node) = node.as_index_and_write_node() {
                let receiver = node.receiver();
                let start = send_start(receiver.as_ref(), node.location().start());
                let first = node.arguments().and_then(|a| a.arguments().iter().next());
                self.on_index(receiver, first, start);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, whitequark: bool) -> (Vec<(String, String, String)>, usize) {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut checker = Checker {
            source: &source,
            whitequark,
            correction_safe: false,
            offenses: vec![],
            errors: vec![],
        };
        checker.walk(&NodeIndex::build(&result.node()));
        let offenses = checker
            .offenses
            .iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                let e = &o.edits[0];
                out.splice(e.begin..e.end, e.replacement.iter().copied());
                (
                    src[o.begin..o.end].to_string(),
                    o.message.clone(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect();
        (offenses, checker.errors.len())
    }

    fn corrected(src: &str) -> Vec<String> {
        run(src, true).0.into_iter().map(|o| o.2).collect()
    }

    #[test]
    fn simple_index() {
        let (o, _) = run("arr[arr.count - 2]", true);
        assert_eq!(
            o,
            vec![(
                "arr.count - 2".into(),
                "Use `arr[-2]` instead of `arr[arr.count - 2]`.".into(),
                "arr[-2]".into()
            )]
        );
        assert_eq!(
            corrected("arr.sort[arr.reverse.length - 2]"),
            vec!["arr.sort[-2]"]
        );
        assert_eq!(
            corrected("arr.sort.reverse[arr.sort.size - 2]"),
            vec!["arr.sort.reverse[-2]"]
        );
        assert_eq!(corrected("self[size - 1]"), vec!["self[-1]"]);
        assert_eq!(corrected("arr[arr.size - 0x10]"), vec!["arr[-16]"]);
        assert_eq!(
            corrected("arr[arr.size - 100000000000000000000000]"),
            vec!["arr[-100000000000000000000000]"]
        );
        assert_eq!(corrected("\narr[arr.size - __LINE__]"), vec!["\narr[-2]"]);
        assert_eq!(corrected("arr[arr.size - 1] += 1"), vec!["arr[-1] += 1"]);
        assert_eq!(corrected("arr&.[](arr.size - 1)"), vec!["arr&.[](-1)"]);
        assert!(corrected("foo[size - 1]").is_empty());
        assert!(corrected("a.b[a.b.size - 1]").is_empty());
        assert!(corrected("arr[arr&.size - 1]").is_empty());
        assert!(corrected("arr[arr.size&.-(1)]").is_empty());
        assert!(corrected("arr[arr.size - 0]").is_empty());
        assert!(corrected("arr[(arr.size - 1)]").is_empty());
        assert!(corrected("arr[arr.size - 1] = 2").is_empty());
    }

    #[test]
    fn spaced_sign() {
        assert_eq!(run("arr[arr.size - + 1]", true).0.len(), 1);
        assert!(run("arr[arr.size - + 1]", false).0.is_empty());
        assert!(run("arr[arr.size - - 1]", true).0.is_empty());
    }

    #[test]
    fn ranges() {
        let (o, _) = run("arr[(0...(arr.length - 2))]", true);
        assert_eq!(
            o,
            vec![(
                "(arr.length - 2)".into(),
                "Use `arr[(0...-2)]` instead of `arr[(0...(arr.length - 2))]`.".into(),
                "arr[(0...-2)]".into()
            )]
        );
        let (o, _) = run("arr[ 0 .. arr.length - 1 ]", true);
        assert_eq!(
            o[0].1,
            "Use `arr[0..-1]` instead of `arr[0..arr.length - 1]`."
        );
        assert_eq!(o[0].2, "arr[ 0..-1 ]");
        assert_eq!(
            corrected("arr[0..begin arr.length - 1 end]"),
            vec!["arr[0..-1]"]
        );
        assert_eq!(corrected("arr[0..[arr.length - 1]]"), vec!["arr[0..-1]"]);
        assert_eq!(corrected("arr[(0..arr.size - 1; x)]"), vec!["arr[(0..-1)]"]);
        assert_eq!(
            corrected("arr[x.sort..(arr.size - 1)]"),
            vec!["arr[x.sort..-1]"]
        );
        assert!(corrected("arr.sort[0..(arr.size - 1)]").is_empty());
        assert!(corrected("arr[x.foo..(arr.size - 1)]").is_empty());
        assert!(corrected("arr[0..((arr.size - 1))]").is_empty());
        assert!(corrected("arr[0..(arr.size - 1; x)]").is_empty());
    }

    #[test]
    fn receiverless_length_in_range_raises() {
        assert_eq!(run("arr[0..(length - 1)]", true), (vec![], 1));
        assert_eq!(run("foo.bar[0..(length - 1)]", true), (vec![], 0));
    }
}
