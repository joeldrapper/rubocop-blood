//! `Style/Sample`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend` for `first`, `last`,
//! `[]`, `at` and `slice` and matches
//! `(call $(call _ :shuffle $...) ${:first :last :[] :at :slice} $...)`.
//! The offense runs from `shuffle`'s selector to the end of the outer send;
//! it is corrected (replaced with `sample(...)`) only when `shuffle` has no
//! arguments.
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser `send`/`csend` is a `CallNode`. A call with a literal block is
//!   a Parser `block` node wrapping the send: as `shuffle` (the receiver) it
//!   is no `call`, so it does not match; as the outer call, `on_send` still
//!   sees the inner send, whose range ends before the block
//!   (`util::send_range`).
//! * Parser's arguments include the `block_pass` (`&blk`), which Prism keeps
//!   in `CallNode#block` as a `BlockArgumentNode`: it is the last argument.
//! * `x.shuffle.first += 1` / `||=` / `&&=` is `(op_asgn (send .. :first)
//!   ..)` in Parser, and `x.shuffle[0] += 1` is `(op_asgn (send .. :[] (int
//!   0)) ..)` (RuboCop's builder does not emit `index`): `on_send` sees those
//!   sends too. Prism has `Call{Operator,Or,And}WriteNode` (no arguments, the
//!   send ends at the selector) and `Index{Operator,Or,And}WriteNode` (the
//!   send ends at `]`). Multiple-assignment targets are `first=`/`[]=` sends,
//!   never candidates.
//! * `int_type?` is Prism's `IntegerNode`, and `__LINE__`
//!   (`SourceLineNode`, an `int` of its line in Parser). Under
//!   parser_whitequark a sign, whitespace and an integer literal (`- 1`) is
//!   one `int` (`util::signed_numeric`); under parser_prism it is a `-@`
//!   send. Values are arbitrary-precision: `shuffle[0..99999999999999999999]`
//!   suggests `sample(100000000000000000000)`, the value printed in decimal.
//! * `irange`/`erange` are Prism's `RangeNode` (`exclude_end?`); a
//!   parenthesized range is a `begin`, not a range.
//! * Sources (message and correction) are taken as Parser's `Range#source`
//!   gives them, CRLF as LF.
//!
//! Upstream quirks reproduced: `at` never passes its size to `sample`
//! (`shuffle.at(0..2)` becomes `sample`); `[]`/`slice` with no or more than
//! two arguments is reported as plain `sample`; `shuffle[0, -3]` suggests
//! `sample(-3)`; `first`/`last` pass only their first argument.

use super::nodes::{Kind, NodeIndex};
use super::util::{send_range, signed_numeric};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, IndexAndWriteNode,
    IndexOperatorWriteNode, IndexOrWriteNode, Location, Node,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/Sample";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Sample),
    notes: "0 diffs on the spec corpus, 5 real-world trees (own and default config) and adversarial inputs (op-assign sends, block-pass, literal blocks, `- 1` under both parser engines, `__LINE__`, bignums, CRLF); autocorrect -a/-A 0 diffs",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct Sample;

/// The cop has no options of its own.
pub struct Configured;

impl super::NativeCop for Sample {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let fold = file.config.parser_engine() == "parser_whitequark";
        check(file.source, file.nodes(), fold)
    }
}

/// Runs the cop over one parsed file; `fold` is parser_whitequark's
/// folding of `- 1` into one literal.
pub fn check(source: &SourceFile, nodes: &NodeIndex<'_>, fold: bool) -> Vec<Offense> {
    let mut v = Checker {
        source,
        fold,
        seen: HashSet::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        Kind::CallNode,
        Kind::CallOperatorWriteNode,
        Kind::CallOrWriteNode,
        Kind::CallAndWriteNode,
        Kind::IndexOperatorWriteNode,
        Kind::IndexOrWriteNode,
        Kind::IndexAndWriteNode,
    ]) {
        let node = nodes.node(id);
        if let Some(n) = node.as_call_node() {
            v.visit_call(&n);
        } else if let Some(n) = node.as_call_operator_write_node() {
            v.visit_call_operator_write(&n);
        } else if let Some(n) = node.as_call_or_write_node() {
            v.visit_call_or_write(&n);
        } else if let Some(n) = node.as_call_and_write_node() {
            v.visit_call_and_write(&n);
        } else if let Some(n) = node.as_index_operator_write_node() {
            v.visit_index_operator_write(&n);
        } else if let Some(n) = node.as_index_or_write_node() {
            v.visit_index_or_write(&n);
        } else if let Some(n) = node.as_index_and_write_node() {
            v.visit_index_and_write(&n);
        }
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    fold: bool,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// Parser's arguments of a call: Prism's arguments, then the block pass.
fn parser_args<'pr>(
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut out: Vec<Node<'pr>> = args
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    out.extend(block.filter(|b| b.as_block_argument_node().is_some()));
    out
}

impl Checker<'_> {
    fn visit_call(&mut self, node: &CallNode<'_>) {
        let args = parser_args(node.arguments(), node.block());
        let end = send_range(node).1;
        self.on_send(node.receiver(), node.name().as_slice(), &args, end);
    }

    fn visit_call_operator_write(&mut self, node: &CallOperatorWriteNode<'_>) {
        self.on_op_asgn(
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }

    fn visit_call_or_write(&mut self, node: &CallOrWriteNode<'_>) {
        self.on_op_asgn(
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }

    fn visit_call_and_write(&mut self, node: &CallAndWriteNode<'_>) {
        self.on_op_asgn(
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }

    fn visit_index_operator_write(&mut self, node: &IndexOperatorWriteNode<'_>) {
        let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
        let end = node.closing_loc().end() as usize;
        self.on_send(node.receiver(), b"[]", &args, end);
    }

    fn visit_index_or_write(&mut self, node: &IndexOrWriteNode<'_>) {
        let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
        let end = node.closing_loc().end() as usize;
        self.on_send(node.receiver(), b"[]", &args, end);
    }

    fn visit_index_and_write(&mut self, node: &IndexAndWriteNode<'_>) {
        let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
        let end = node.closing_loc().end() as usize;
        self.on_send(node.receiver(), b"[]", &args, end);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Method {
    First,
    Last,
    Index,
    At,
    Slice,
}

/// `sample_size`: `None` is upstream's `:unknown`, `Some(None)` its `nil`.
type Size = Option<Option<Int>>;

impl Checker<'_> {
    /// A `Call*WriteNode`'s send: no arguments, ending at the selector.
    fn on_op_asgn(&mut self, receiver: Option<Node<'_>>, name: &[u8], msg: Option<Location<'_>>) {
        if let Some(m) = msg {
            self.on_send(receiver, name, &[], m.end() as usize);
        }
    }

    /// `on_send` for a send with `receiver`, `name`, Parser arguments `args`,
    /// ending at byte `end`.
    fn on_send(&mut self, receiver: Option<Node<'_>>, name: &[u8], args: &[Node<'_>], end: usize) {
        let method = match name {
            b"first" => Method::First,
            b"last" => Method::Last,
            b"[]" => Method::Index,
            b"at" => Method::At,
            b"slice" => Method::Slice,
            _ => return,
        };
        let Some(shuffle) = receiver.as_ref().and_then(|r| r.as_call_node()) else {
            return;
        };
        if shuffle.name().as_slice() != b"shuffle"
            || shuffle.block().is_some_and(|b| b.as_block_node().is_some())
        {
            return;
        }
        let Some(selector) = shuffle.message_loc() else {
            return;
        };
        let shuffle_args = parser_args(shuffle.arguments(), shuffle.block());

        // `offensive?`
        let size = match method {
            Method::First | Method::Last => None,
            _ => match self.sample_size(args) {
                Some(s) => Some(s),
                None => return,
            },
        };

        let begin = selector.start() as usize;
        if !self.seen.insert((begin, end)) {
            return;
        }
        let correction = self.correction(&shuffle_args, method, args, size);
        let message = format!(
            "Use `{correction}` instead of `{}`.",
            self.source.exact_text(begin, end)
        );
        let message_state = self.source.formatted_state(&message);
        let edits = shuffle_args.is_empty().then(|| {
            vec![Edit {
                begin,
                end,
                replacement: self.source.text_bytes(&correction),
                replacement_json: None,
            }]
        });
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin,
            end,
            correctable: edits.is_some(),
            edits: edits.unwrap_or_default(),
            ..Default::default()
        });
    }

    fn sample_size(&self, args: &[Node<'_>]) -> Size {
        match args {
            [arg] => self.sample_size_for_one_arg(arg),
            [first, second] => self.sample_size_for_two_args(first, second),
            _ => Some(None),
        }
    }

    fn sample_size_for_one_arg(&self, arg: &Node<'_>) -> Size {
        if let Some(range) = arg.as_range_node() {
            self.range_size(&range)
        } else if let Some(v) = self.int_value(arg) {
            (v.is_zero() || v.is_minus_one()).then_some(None)
        } else {
            None
        }
    }

    fn sample_size_for_two_args(&self, first: &Node<'_>, second: &Node<'_>) -> Size {
        if !self.int_value(first).is_some_and(|v| v.is_zero()) {
            return None;
        }
        self.int_value(second).map(Some)
    }

    fn range_size(&self, range: &ruby_prism::RangeNode<'_>) -> Size {
        let low_ok = match range.left() {
            None => true,
            Some(low) => self.int_value(&low).is_some_and(|v| v.is_zero()),
        };
        if !low_ok {
            return None;
        }
        let high = self.int_value(&range.right()?)?;
        if high.neg {
            return None;
        }
        Some(Some(if range.is_exclude_end() {
            high
        } else {
            high.succ()
        }))
    }

    /// The value of a Parser `int` node, if `node` is one.
    fn int_value(&self, node: &Node<'_>) -> Option<Int> {
        if let Some(i) = node.as_integer_node() {
            return Some(Int::from_prism(&i.value(), false));
        }
        if node.as_source_line_node().is_some() {
            let line = 1 + self.source.raw[..node.location().start() as usize]
                .iter()
                .filter(|&&b| b == b'\n')
                .count();
            return Some(Int::from_u64(line as u64));
        }
        if self.fold {
            let call = node.as_call_node()?;
            let lit = signed_numeric(&call)?;
            let i = lit.as_integer_node()?;
            let negate = call.name().as_slice() == b"-@";
            return Some(Int::from_prism(&i.value(), negate));
        }
        None
    }

    fn correction(
        &self,
        shuffle_args: &[Node<'_>],
        method: Method,
        args: &[Node<'_>],
        size: Size,
    ) -> String {
        let sample_arg = match method {
            Method::First | Method::Last => args.first().map(|a| self.node_source(a)),
            Method::Index | Method::Slice => size.flatten().map(|v| v.to_string()),
            Method::At => None,
        };
        let shuffle_arg = shuffle_args.first().map(|a| self.node_source(a));
        let parts: Vec<String> = sample_arg.into_iter().chain(shuffle_arg).collect();
        if parts.is_empty() {
            "sample".to_string()
        } else {
            format!("sample({})", parts.join(", "))
        }
    }

    fn node_source(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        self.source
            .exact_text(loc.start() as usize, loc.end() as usize)
    }
}

/// An arbitrary-precision integer: sign and magnitude (base 2^32, least
/// significant digit first, no leading zero digits; zero is non-negative).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Int {
    neg: bool,
    mag: Vec<u32>,
}

impl Int {
    fn new(neg: bool, mut mag: Vec<u32>) -> Int {
        while mag.last() == Some(&0) {
            mag.pop();
        }
        Int {
            neg: neg && !mag.is_empty(),
            mag,
        }
    }

    fn from_prism(v: &ruby_prism::Integer<'_>, negate: bool) -> Int {
        let (neg, digits) = v.to_u32_digits();
        Int::new(neg != negate, digits.to_vec())
    }

    fn from_u64(v: u64) -> Int {
        Int::new(false, vec![v as u32, (v >> 32) as u32])
    }

    fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }

    fn is_minus_one(&self) -> bool {
        self.neg && self.mag == [1]
    }

    /// `self + 1` for a non-negative value.
    fn succ(mut self) -> Int {
        for d in self.mag.iter_mut() {
            let (v, carry) = d.overflowing_add(1);
            *d = v;
            if !carry {
                return self;
            }
        }
        self.mag.push(1);
        self
    }
}

impl std::fmt::Display for Int {
    /// `Integer#to_s`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        const BASE: u64 = 1_000_000_000;
        let mut mag = self.mag.clone();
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
        if self.neg {
            write!(f, "-")?;
        }
        match chunks.split_last() {
            None => write!(f, "0"),
            Some((top, rest)) => {
                write!(f, "{top}")?;
                for c in rest.iter().rev() {
                    write!(f, "{c:09}")?;
                }
                Ok(())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, corrected source or None) per offense.
    fn run(src: &str, fold: bool) -> Vec<(String, String, Option<String>)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut offs = check(&file, &NodeIndex::build(&result.node()), fold);
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let corrected = o.correctable.then(|| {
                    let mut out = src.as_bytes().to_vec();
                    for e in o.edits.iter().rev() {
                        out.splice(e.begin..e.end, e.replacement.iter().copied());
                    }
                    String::from_utf8(out).unwrap()
                });
                (
                    src[o.begin..o.end].to_string(),
                    o.message.clone(),
                    corrected,
                )
            })
            .collect()
    }

    fn msg(src: &str, fold: bool) -> Vec<String> {
        run(src, fold).into_iter().map(|o| o.1).collect()
    }

    #[test]
    fn registers_and_corrects() {
        assert_eq!(
            run("[1, 2].shuffle.first(2)\n", true),
            [(
                "shuffle.first(2)".into(),
                "Use `sample(2)` instead of `shuffle.first(2)`.".into(),
                Some("[1, 2].sample(2)\n".into())
            )]
        );
        assert_eq!(
            run("x.shuffle(random: r).last\n", true),
            [(
                "shuffle(random: r).last".into(),
                "Use `sample(random: r)` instead of `shuffle(random: r).last`.".into(),
                None
            )]
        );
        assert_eq!(
            run("x.shuffle.first { |y| y }\n", true)[0].2.as_deref(),
            Some("x.sample { |y| y }\n")
        );
    }

    #[test]
    fn sizes() {
        assert_eq!(
            msg("x.shuffle[0, 0x10]", true),
            ["Use `sample(16)` instead of `shuffle[0, 0x10]`."]
        );
        assert_eq!(
            msg("x.shuffle[0..99999999999999999999999]", true),
            [
                "Use `sample(100000000000000000000000)` instead of `shuffle[0..99999999999999999999999]`."
            ]
        );
        assert_eq!(
            msg("x.shuffle[...4294967295]", true),
            ["Use `sample(4294967295)` instead of `shuffle[...4294967295]`."]
        );
        assert_eq!(
            msg("x.shuffle[0..4294967295]", true),
            ["Use `sample(4294967296)` instead of `shuffle[0..4294967295]`."]
        );
        assert_eq!(
            msg("x.shuffle.slice(0, -3)", true),
            ["Use `sample(-3)` instead of `shuffle.slice(0, -3)`."]
        );
        assert_eq!(
            msg("x.shuffle.at(0..2)", true),
            ["Use `sample` instead of `shuffle.at(0..2)`."]
        );
        assert_eq!(msg("x.shuffle[- 1]", true).len(), 1);
        assert!(msg("x.shuffle[- 1]", false).is_empty());
        for src in [
            "x.shuffle[1]",
            "x.shuffle[1, 3]",
            "x.shuffle[1..3]",
            "x.shuffle[0..]",
            "x.shuffle[(0..2)]",
            "x.shuffle[foo, bar]",
            "x.shuffle { }.first",
            "x.shuffle[0, 2] = 1",
            "x.shuffle.at(&b)",
        ] {
            assert!(msg(src, true).is_empty(), "{src}");
        }
    }

    #[test]
    fn op_assign() {
        assert_eq!(
            run("x.shuffle.first += 1\nx&.shuffle[0] ||= 2\n", true)
                .into_iter()
                .map(|o| o.0)
                .collect::<Vec<_>>(),
            ["shuffle.first", "shuffle[0]"]
        );
    }
}
