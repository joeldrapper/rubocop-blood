//! `Style/EachForSimpleLoop`, matched on Prism's AST.
//!
//! Upstream's `on_block` (Parser `block` only, not `numblock`/`itblock`)
//! flags a block with no arguments whose send is `(call (begin (range (int)
//! (int))) :each)`: a `.each`/`&.each` without arguments on a parenthesized
//! single integer range literal. In Prism that is a `CallNode` named `each`
//! with a `BlockNode`, no arguments, and a `ParenthesesNode` receiver whose
//! body is one `RangeNode` with `IntegerNode` (or `__LINE__`, an `int` in
//! Parser) ends. "No arguments" is Parser's empty `args`: no parameters
//! and no block-locals (`||` is empty). A Prism block with numbered
//! parameters is a `block` below Ruby 2.7 and one using `it` below 3.4 or
//! under parser_whitequark (whose Ruby34 grammar has no `itblock`), as the
//! Parser grammar there sees no parameters.
//!
//! The offense is on the send (receiver to `each`, or to `)` of `each()`)
//! and the correction replaces it with `"#{max - min}.times"` (`max + 1`
//! for `..`), with Ruby's arbitrary-precision integers.
//!
//! Under parser_whitequark a spaced sign folds into the literal (`(- 1..3)`
//! is `(range (int -1) (int 3))`), where Prism has a `-@`/`+@` CallNode
//! (`util::signed_numeric`).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/EachForSimpleLoop";

const MSG: &str = "Use `Integer#times` for a simple loop which iterates a fixed number of times.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EachForSimpleLoop),
    notes: "zero diffs (2026-12-05): spec corpus, repos, spec suite, -a/-A, edge files \
            (CRLF, SJIS/binary, `&.`, numbered/it blocks, signs, bignums) on Ruby 2.0-3.5, both engines",
};

pub struct EachForSimpleLoop;

struct Configured {
    /// Target Ruby 2.7 or later: `_1` makes a `numblock`.
    ruby27: bool,
    /// Target Ruby 3.4 or later under parser_prism: `it` makes an
    /// `itblock`.
    ruby34: bool,
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for EachForSimpleLoop {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let v = config.target_ruby_version();
        let whitequark = config.parser_engine() == "parser_whitequark";
        Ok(Box::new(Configured {
            ruby27: v >= 2.7,
            // Parser's Ruby34 grammar has no `itblock`: `it` stays a send.
            ruby34: v >= 3.4 && !whitequark,
            whitequark,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(
            &file.source.raw,
            &file.parse.node(),
            self.ruby27,
            self.ruby34,
            self.whitequark,
        )
    }
}

pub fn check(
    src: &[u8],
    root: &Node<'_>,
    ruby27: bool,
    ruby34: bool,
    whitequark: bool,
) -> Vec<Offense> {
    let mut v = Checker {
        src,
        ruby27,
        ruby34,
        whitequark,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    ruby27: bool,
    ruby34: bool,
    whitequark: bool,
    offenses: Vec<Offense>,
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

impl Checker<'_> {
    /// The value of a Parser `int`: an integer literal or `__LINE__`.
    fn int(&self, node: &Node<'_>) -> Option<BigInt> {
        if self.whitequark
            && let Some(sign) = node.as_call_node()
            && let Some(lit) = crate::cops::util::signed_numeric(&sign)
        {
            let value = lit.as_integer_node()?.value();
            let (neg, digits) = value.to_u32_digits();
            let v = BigInt::new(neg, digits);
            return Some(if sign.name().as_slice() == b"-@" {
                v.negate()
            } else {
                v
            });
        }
        if let Some(i) = node.as_integer_node() {
            let value = i.value();
            let (neg, digits) = value.to_u32_digits();
            return Some(BigInt::new(neg, digits));
        }
        node.as_source_line_node()?;
        let start = node.location().start() as usize;
        let line = self.src[..start].iter().filter(|&&b| b == b'\n').count() + 1;
        Some(BigInt::from_u64(line as u64))
    }

    /// Whether the block's parameters are Parser's empty `args` of a
    /// `block`.
    fn no_args_block(&self, params: Option<Node<'_>>) -> bool {
        match params {
            None => true,
            Some(Node::NumberedParametersNode { .. }) => !self.ruby27,
            Some(Node::ItParametersNode { .. }) => !self.ruby34,
            Some(Node::BlockParametersNode { .. }) => {
                let p = params.unwrap();
                let p = p.as_block_parameters_node().unwrap();
                p.parameters().is_none() && p.locals().iter().next().is_none()
            }
            Some(_) => false,
        }
    }

    fn on_call(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"each" || call.arguments().is_some() {
            return;
        }
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        if !self.no_args_block(block.parameters()) {
            return;
        }
        let Some(recv) = call.receiver() else {
            return;
        };
        let Some(paren) = recv.as_parentheses_node() else {
            return;
        };
        let Some(stmts) = paren.body().and_then(|b| b.as_statements_node()) else {
            return;
        };
        let body = stmts.body();
        if body.len() != 1 {
            return;
        }
        let Some(range) = body.iter().next().unwrap().as_range_node() else {
            return;
        };
        let (Some(min), Some(max)) = (
            range.left().and_then(|n| self.int(&n)),
            range.right().and_then(|n| self.int(&n)),
        ) else {
            return;
        };
        let mut count = max.sub(&min);
        if range.operator_loc().as_slice() == b".." {
            count = count.add(&BigInt::from_u64(1));
        }
        let begin = recv.location().start() as usize;
        let end = call
            .closing_loc()
            .or_else(|| call.message_loc())
            .map_or(begin, |l| l.end() as usize);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: format!("{}.times", count.to_s()).into_bytes(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_with(src: &str, ruby27: bool, ruby34: bool) -> Vec<(String, String)> {
        run_engine(src, ruby27, ruby34, false)
    }

    fn run_engine(
        src: &str,
        ruby27: bool,
        ruby34: bool,
        whitequark: bool,
    ) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &result.node(), ruby27, ruby34, whitequark)
            .into_iter()
            .map(|o| {
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(o.edits[0].replacement.clone()).unwrap(),
                )
            })
            .collect()
    }

    fn run(src: &str) -> Vec<(String, String)> {
        run_with(src, true, false)
    }

    fn one(src: &str, range: &str, repl: &str) {
        assert_eq!(
            run(src),
            vec![(range.to_string(), repl.to_string())],
            "{src}"
        );
    }

    #[test]
    fn offenses() {
        one("(1..5).each { }", "(1..5).each", "5.times");
        one("(0...10).each {}", "(0...10).each", "10.times");
        one("(0...10).each() {}", "(0...10).each()", "10.times");
        one("(1..5)&.each do\nend", "(1..5)&.each", "5.times");
        one("(1..5).each { || }", "(1..5).each", "5.times");
        one("(5..1).each { }", "(5..1).each", "-3.times");
        one("(-3..-1).each { }", "(-3..-1).each", "3.times");
        one("(0x10...1_0).each { }", "(0x10...1_0).each", "-6.times");
        one(
            "(1..99999999999999999999999999999999999).each {}",
            "(1..99999999999999999999999999999999999).each",
            "99999999999999999999999999999999999.times",
        );
        one(
            "(-18446744073709551616..18446744073709551616).each {}",
            "(-18446744073709551616..18446744073709551616).each",
            "36893488147419103233.times",
        );
        one("\n(__LINE__..5).each {}", "(__LINE__..5).each", "4.times");
    }

    #[test]
    fn no_offenses() {
        assert!(run("(1..5).each { |x| }").is_empty());
        assert!(run("(1..5).each { |;x| }").is_empty());
        assert!(run("(0..2).each { |x| }").is_empty());
        assert!(run("(0..5).each { _1 }").is_empty());
        assert!(run("(0..5).each(&b)").is_empty());
        assert!(run("(1..).each { }").is_empty());
        assert!(run("((1..5)).each { }").is_empty());
        assert!(run("(1..5).each(1) { }").is_empty());
        assert!(run("(1..5).map { }").is_empty());
        assert!(run("(1..- 2).each { }").is_empty());
        assert!(run("(1.0..2).each { }").is_empty());
    }

    #[test]
    fn target_versions() {
        assert!(run_with("(1..5).each { it }", true, true).is_empty());
        assert_eq!(run_with("(1..5).each { it }", true, false).len(), 1);
        assert_eq!(run_with("(1..5).each { _1 }", false, false).len(), 1);
    }

    #[test]
    fn spaced_signs_fold_under_whitequark() {
        let wq = |src: &str| run_engine(src, true, false, true);
        assert_eq!(
            wq("(- 1..3).each { }"),
            vec![("(- 1..3).each".into(), "5.times".into())]
        );
        assert_eq!(
            wq("(+ 1..+ 4).each { }"),
            vec![("(+ 1..+ 4).each".into(), "4.times".into())]
        );
        assert!(run("(- 1..3).each { }").is_empty());
        assert!(wq("(- -1..3).each { }").is_empty());
    }
}
