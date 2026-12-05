//! `Style/RandomWithOffset`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_send` (Parser `send` only: no `on_csend`)
//! for `+`, `-`, `succ`, `pred` and `next` flags three shapes, where
//! `RAND` is `(send {nil? (const {nil? cbase} :Random) (const {nil? cbase}
//! :Kernel)} :rand {int (range int int)})`:
//!
//! * `(send int {:+ :-} RAND)`;
//! * `(send RAND {:+ :-} int)`;
//! * `(send RAND {:succ :pred :next})`.
//!
//! In Prism every `send` is a `CallNode` without `&.` and without a block
//! (a literal block makes a Parser `block`, a `&blk` is one more argument).
//! The outer call may have a literal block (`rand(6).succ { }`): Parser
//! wraps its `send` in a `block`, which `on_send` still visits; the offense
//! and the replacement then cover the `send` only, the block stays.
//! A Parser `int` is an `IntegerNode`, `__LINE__` (`SourceLineNode`, an
//! `int` of its line) and, under parser_whitequark only, a sign and
//! whitespace before an unsigned integer literal (`- 1`, one literal for
//! Parser, a `-@` call in Prism and in Prism's translation). A range
//! argument is a `RangeNode` with both ends `int` (no parentheses).
//!
//! The offense is the outer send; the correction replaces it with
//! `"#{prefix}(#{low}..#{high})"`, `prefix` being the inner receiver's
//! source and `.rand` (or `rand`), the bounds computed with Ruby's
//! arbitrary-precision integers.

use super::util::{is_global_const, offense, send_range, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/RandomWithOffset";

const MSG: &str = "Prefer ranges when generating random numbers instead of integers with offsets.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RandomWithOffset),
    notes: "Verified 0 diffs: spec corpus, 5 default repos, TargetRubyVersion 2.7/3.4 variants, edge files (CRLF, BOM, multibyte, spaced signs at 2.7 and 3.4, __LINE__, &., blocks); -a/-A acdiff 0 diffs",
};

pub struct RandomWithOffset;

struct Configured;

impl super::NativeCop for RandomWithOffset {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        check(&file.source.raw, &file.parse.node(), whitequark)
    }
}

pub fn check(src: &[u8], root: &Node<'_>, whitequark: bool) -> Vec<Offense> {
    let mut v = Checker {
        src,
        whitequark,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// A Parser `send`: no safe navigation, no block or block-pass.
fn plain_send(call: &CallNode<'_>) -> bool {
    call.block().is_none()
        && call
            .call_operator_loc()
            .is_none_or(|l| l.as_slice() != b"&.")
}

/// The outer call as a Parser `send`: no safe navigation and no `&blk`
/// (one more Parser argument). A literal block is allowed: Parser wraps the
/// `send` in a `block` node and `on_send` still sees the `send`.
fn outer_send(call: &CallNode<'_>) -> bool {
    call.block().is_none_or(|b| b.as_block_node().is_some())
        && call
            .call_operator_loc()
            .is_none_or(|l| l.as_slice() != b"&.")
}

/// The call's arguments (Parser's arguments: there is no block-pass here).
fn args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    call.arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default()
}

impl Checker<'_> {
    /// The value of a Parser `int`.
    fn int(&self, node: &Node<'_>) -> Option<BigInt> {
        if let Some(i) = node.as_integer_node() {
            let value = i.value();
            let (neg, digits) = value.to_u32_digits();
            return Some(BigInt::new(neg, digits));
        }
        if node.as_source_line_node().is_some() {
            let start = node.location().start() as usize;
            let line = self.src[..start].iter().filter(|&&b| b == b'\n').count() + 1;
            return Some(BigInt::from_u64(line as u64));
        }
        if !self.whitequark {
            return None;
        }
        let call = node.as_call_node()?;
        let lit = signed_numeric(&call)?;
        let int = lit.as_integer_node()?;
        // `- -1` is a `-@` send of `(int -1)` for Parser too.
        if !lit.location().as_slice().first()?.is_ascii_digit() {
            return None;
        }
        let value = int.value();
        let (neg, digits) = value.to_u32_digits();
        let v = BigInt::new(neg, digits);
        Some(if call.name().as_slice() == b"-@" {
            v.negate()
        } else {
            v
        })
    }

    /// `RAND`: the prefix (`Random.`, `::Kernel.` or none) and the
    /// bounds `boundaries_from_random_node` gives.
    fn rand_call(&self, node: &Node<'_>) -> Option<(String, BigInt, BigInt)> {
        let call = node.as_call_node()?;
        if call.name().as_slice() != b"rand" || !plain_send(&call) {
            return None;
        }
        let prefix = match call.receiver() {
            None => String::new(),
            Some(r) => {
                if !is_global_const(&r, &[b"Random", b"Kernel"]) {
                    return None;
                }
                let l = r.location();
                format!("{}.", String::from_utf8_lossy(l.as_slice()))
            }
        };
        let a = args(&call);
        if a.len() != 1 {
            return None;
        }
        let (low, high) = if let Some(range) = a[0].as_range_node() {
            let low = self.int(&range.left()?)?;
            let high = self.int(&range.right()?)?;
            if range.operator_loc().as_slice() == b"..." {
                (low, high.sub(&BigInt::from_u64(1)))
            } else {
                (low, high)
            }
        } else {
            let n = self.int(&a[0])?;
            (BigInt::from_u64(0), n.sub(&BigInt::from_u64(1)))
        };
        Some((prefix, low, high))
    }

    fn on_call(&mut self, call: &CallNode<'_>) {
        let name = call.name();
        let name = name.as_slice();
        if !matches!(name, b"+" | b"-" | b"succ" | b"pred" | b"next") || !outer_send(call) {
            return;
        }
        let Some(recv) = call.receiver() else {
            return;
        };
        let a = args(call);
        let corrected = if matches!(name, b"+" | b"-") {
            if a.len() != 1 {
                return;
            }
            if let (Some(offset), Some((prefix, low, high))) =
                (self.int(&recv), self.rand_call(&a[0]))
            {
                // integer_op_rand
                if name == b"+" {
                    (prefix, offset.add(&low), offset.add(&high))
                } else {
                    (prefix, offset.sub(&high), offset.sub(&low))
                }
            } else if let (Some((prefix, low, high)), Some(offset)) =
                (self.rand_call(&recv), self.int(&a[0]))
            {
                // rand_op_integer
                if name == b"+" {
                    (prefix, low.add(&offset), high.add(&offset))
                } else {
                    (prefix, low.sub(&offset), high.sub(&offset))
                }
            } else {
                return;
            }
        } else {
            if !a.is_empty() {
                return;
            }
            let Some((prefix, low, high)) = self.rand_call(&recv) else {
                return;
            };
            let one = BigInt::from_u64(1);
            if name == b"pred" {
                (prefix, low.sub(&one), high.sub(&one))
            } else {
                (prefix, low.add(&one), high.add(&one))
            }
        };
        let (prefix, low, high) = corrected;
        let (begin, end) = send_range(call);
        let replacement = format!("{prefix}rand({}..{})", low.to_s(), high.to_s());
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }]),
        ));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// A signed arbitrary-precision integer: sign and little-endian `u32`
/// magnitude without high zero digits (zero is never negative).
#[derive(Clone, Debug, PartialEq, Eq)]
struct BigInt {
    neg: bool,
    mag: Vec<u32>,
}

impl BigInt {
    fn new(neg: bool, digits: &[u32]) -> Self {
        let mut mag = digits.to_vec();
        while mag.last() == Some(&0) {
            mag.pop();
        }
        let neg = neg && !mag.is_empty();
        BigInt { neg, mag }
    }

    fn from_u64(v: u64) -> Self {
        Self::new(false, &[v as u32, (v >> 32) as u32])
    }

    fn negate(&self) -> Self {
        Self::new(!self.neg, &self.mag)
    }

    fn add(&self, other: &Self) -> Self {
        if self.neg == other.neg {
            return Self::new(self.neg, &mag_add(&self.mag, &other.mag));
        }
        if mag_cmp(&self.mag, &other.mag) == std::cmp::Ordering::Less {
            Self::new(other.neg, &mag_sub(&other.mag, &self.mag))
        } else {
            Self::new(self.neg, &mag_sub(&self.mag, &other.mag))
        }
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.negate())
    }

    /// `Integer#to_s`.
    fn to_s(&self) -> String {
        if self.mag.is_empty() {
            return "0".to_string();
        }
        let mut d = self.mag.clone();
        let mut chunks = vec![];
        while !d.is_empty() {
            let mut rem: u64 = 0;
            for x in d.iter_mut().rev() {
                let cur = (rem << 32) | u64::from(*x);
                *x = (cur / 1_000_000_000) as u32;
                rem = cur % 1_000_000_000;
            }
            chunks.push(rem);
            while d.last() == Some(&0) {
                d.pop();
            }
        }
        let mut s = String::new();
        if self.neg {
            s.push('-');
        }
        s.push_str(&chunks.pop().unwrap().to_string());
        for c in chunks.iter().rev() {
            s.push_str(&format!("{c:09}"));
        }
        s
    }
}

fn mag_cmp(a: &[u32], b: &[u32]) -> std::cmp::Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn mag_add(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
    let mut carry = 0u64;
    for i in 0..a.len().max(b.len()) {
        let s = u64::from(*a.get(i).unwrap_or(&0)) + u64::from(*b.get(i).unwrap_or(&0)) + carry;
        out.push(s as u32);
        carry = s >> 32;
    }
    out.push(carry as u32);
    out
}

/// `a - b` for `a >= b`.
fn mag_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i64;
    for (i, &x) in a.iter().enumerate() {
        let mut d = i64::from(x) - i64::from(*b.get(i).unwrap_or(&0)) - borrow;
        borrow = 0;
        if d < 0 {
            d += 1 << 32;
            borrow = 1;
        }
        out.push(d as u32);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_with(src: &str, whitequark: bool) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &result.node(), whitequark)
            .into_iter()
            .map(|o| {
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(o.edits[0].replacement.clone()).unwrap(),
                )
            })
            .collect()
    }

    fn one(src: &str, range: &str, repl: &str) {
        assert_eq!(
            run_with(src, true),
            vec![(range.to_string(), repl.to_string())],
            "{src}"
        );
    }

    fn none(src: &str) {
        assert_eq!(run_with(src, true), vec![], "{src}");
    }

    #[test]
    fn offenses() {
        one("rand(6) + 1", "rand(6) + 1", "rand(1..6)");
        one("1 + rand(6)", "1 + rand(6)", "rand(1..6)");
        one("rand(6) - 1", "rand(6) - 1", "rand(-1..4)");
        one("1 - rand(6)", "1 - rand(6)", "rand(-4..1)");
        one("rand(6).succ", "rand(6).succ", "rand(1..6)");
        one("rand(6).pred", "rand(6).pred", "rand(-1..4)");
        one("rand(6).next()", "rand(6).next()", "rand(1..6)");
        one("rand(6).succ { }", "rand(6).succ", "rand(1..6)");
        one("rand(6).next do _1 end", "rand(6).next", "rand(1..6)");
        one("rand(6).+(1) { }", "rand(6).+(1)", "rand(1..6)");
        one(
            "::Kernel.rand(6) + 1",
            "::Kernel.rand(6) + 1",
            "::Kernel.rand(1..6)",
        );
        one(
            "Random::rand(0...6) - 1",
            "Random::rand(0...6) - 1",
            "Random.rand(-1..4)",
        );
        one("1 - rand(0..6)", "1 - rand(0..6)", "rand(-5..1)");
        one("rand(6) + - 1", "rand(6) + - 1", "rand(-1..4)");
        one("x = 2 + rand(- 2..3)", "2 + rand(- 2..3)", "rand(0..5)");
        one("\nrand(6) + __LINE__", "rand(6) + __LINE__", "rand(2..7)");
        one(
            "rand(6) + 99999999999999999999999999",
            "rand(6) + 99999999999999999999999999",
            "rand(99999999999999999999999999..100000000000000000000000004)",
        );
    }

    #[test]
    fn no_offenses() {
        none("rand(1..6)");
        none("rand(0..limit) + 1");
        none("rand(6)&.succ");
        none("Foo.rand(6) + 1");
        none("Foo::Random.rand(6) + 1");
        none("rand(6) { } + 1");
        none("rand(6, &b) + 1");
        none("rand((0..6)) + 1");
        none("rand(1..) + 1");
        none("rand(6) + - -1");
        none("rand(6).succ(1)");
        none("rand(6).succ(&b)");
        none("1.+(rand(6), &b)");
        none("rand(6) + 1.0");
        none("rand(6) * 1");
        assert_eq!(run_with("rand(6) + - 1", false), vec![]);
    }
}
