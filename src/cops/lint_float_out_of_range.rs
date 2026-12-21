//! `Lint/FloatOutOfRange`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `float` node whose value is
//! infinite, or zero while its source contains a digit `1`-`9` (so `0.0e5`
//! is flagged too, an upstream quirk reproduced here). No autocorrect.
//! Parser-vs-Prism mapping:
//!
//! * `float` = a Prism FloatNode, except the one inside an ImaginaryNode
//!   (`1e400i` is Parser's `complex`, not a `float`). Prism's RationalNode
//!   holds no FloatNode.
//! * A negated or plus-signed literal (`-1e400`, `+1e400`) is one Parser
//!   `float` (`unary_num`) whose range includes the sign, as Prism's
//!   FloatNode location does; `-1e400 ** 2` leaves the sign out in both.
//! * The value depends on the parser engine. Under `parser_prism` it is
//!   Prism's own value ([`FloatNode::value`], what the translation layer
//!   hands to `builder.float`). Under `parser_whitequark` it is Ruby's
//!   `Float(digits)` of the literal's source without its sign, which is not
//!   always correctly rounded: Ruby's `strtod` (`missing/dtoa.c`) ignores
//!   fraction digits once 61 significant digits are read, and with an
//!   underscore `rb_cstr_to_dbl` first copies the literal into a buffer
//!   that keeps only 60 mantissa characters. [`ruby_float`] reproduces
//!   both (Ruby 3.3's `object.c` and `dtoa.c`); what is left is exact
//!   decimal-to-double rounding, which Rust's `str::parse::<f64>` does.
//! * Under `parser_whitequark` a spaced sign is folded into the literal
//!   (`- 1e999` and `- 1e999.abs` hold `(float -Infinity)` with source
//!   `- 1e999`) where Prism keeps a `-@`/`+@` CallNode
//!   (`util::signed_numeric_operand`): the offense starts at the sign.

use super::util::{offense, signed_numeric_operand};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, FloatNode};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/FloatOutOfRange";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FloatOutOfRange),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), stress files under \
            parser_whitequark and parser_prism (Ruby's Float() digit truncation reproduced, \
            fuzzed against Ruby 3.3). No options, no autocorrect.",
};

const MSG: &str = "Float out of range.";

pub struct FloatOutOfRange;

pub struct Cfg;

impl super::NativeCop for FloatOutOfRange {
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
            src: &file.source.raw,
            prism: file.config.parser_engine() == "parser_prism",
            whitequark: file.config.parser_engine() == "parser_whitequark",
            signs: HashMap::new(),
            offenses: vec![],
        };
        w.walk(file.nodes());
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s [u8],
    prism: bool,
    whitequark: bool,
    /// Literal start to the start of the spaced sign Parser folds into it.
    signs: HashMap<usize, usize>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        use super::nodes::Kind;
        let mut skip_until = None;
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::FloatNode, Kind::ImaginaryNode]) {
            if let Some(s) = skip_until {
                if id < s {
                    continue;
                }
                skip_until = None;
            }
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::CallNode => self.at_call(&node.as_call_node().unwrap()),
                Kind::FloatNode => self.at_float(&node.as_float_node().unwrap()),
                // Parser's `complex`: its float is not a `float` node.
                _ => skip_until = Some(nodes.subtree(id).end),
            }
        }
    }

    fn at_call(&mut self, node: &CallNode<'_>) {
        if self.whitequark
            && let Some((_, lit)) = signed_numeric_operand(node)
        {
            self.signs.insert(
                lit.location().start() as usize,
                node.location().start() as usize,
            );
        }
    }

    fn at_float(&mut self, node: &FloatNode<'_>) {
        let loc = node.location();
        let (literal, end) = (loc.start() as usize, loc.end() as usize);
        let begin = self.signs.get(&literal).copied().unwrap_or(literal);
        let source = &self.src[begin..end];
        let value = if self.prism {
            node.value()
        } else {
            let digits = &self.src[literal..end];
            let digits = digits.strip_prefix(b"-").unwrap_or(digits);
            ruby_float(digits.strip_prefix(b"+").unwrap_or(digits))
        };
        let nonzero_digit = source.iter().any(|b| (b'1'..=b'9').contains(b));
        if value.is_infinite() || (value == 0.0 && nonzero_digit) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
    }
}

/// `DBL_DIG * 4` in Ruby's `object.c` and `dtoa.c`.
const DBL_DIG_4: usize = 60;

/// Ruby's `Float(s)` (`rb_cstr_to_dbl_raise` with `badcheck`) for a
/// valid Ruby float literal without sign. Literals never take the
/// paths that raise, so those are not reproduced.
fn ruby_float(s: &[u8]) -> f64 {
    let (d, end) = ruby_strtod(s);
    if end >= s.len() {
        return d;
    }
    // A character `strtod` stops at, i.e. an underscore: copy the literal
    // into `char buf[DBL_DIG * 4 + 10]` without underscores, keeping only
    // `DBL_DIG * 4` characters of the mantissa.
    let mut buf: Vec<u8> = Vec::with_capacity(DBL_DIG_4 + 10);
    let init_e = DBL_DIG_4;
    let mut e = init_e;
    let mut p = 0;
    let mut prev = 0u8;
    let mut dot_seen = false;
    let at = |i: usize| s.get(i).copied().unwrap_or(0);
    if at(p) == b'+' || at(p) == b'-' {
        prev = at(p);
        buf.push(prev);
        p += 1;
    }
    if at(p) == b'0' {
        prev = b'0';
        buf.push(b'0');
        p += 1;
        while at(p) == b'0' {
            p += 1;
        }
    }
    while p < end && buf.len() < e {
        prev = at(p);
        buf.push(prev);
        p += 1;
    }
    while at(p) != 0 {
        if at(p) == b'_' {
            p += 1;
            if buf.is_empty() || !prev.is_ascii_digit() || !at(p).is_ascii_digit() {
                break;
            }
        }
        prev = at(p);
        p += 1;
        if e == init_e && matches!(prev, b'e' | b'E' | b'p' | b'P') {
            e = DBL_DIG_4 + 10 - 1;
            buf.push(prev);
            if at(p) == b'+' || at(p) == b'-' {
                prev = at(p);
                buf.push(prev);
                p += 1;
            }
            if at(p) == b'0' {
                prev = b'0';
                buf.push(b'0');
                p += 1;
                while at(p) == b'0' {
                    p += 1;
                }
            }
            continue;
        } else if prev == b'.' {
            if dot_seen {
                break;
            }
            dot_seen = true;
        } else if !prev.is_ascii_digit() {
            break;
        }
        if buf.len() < e {
            buf.push(prev);
        }
    }
    ruby_strtod(&buf).0
}

/// Ruby's `ruby_strtod` (`missing/dtoa.c`) on a decimal string: the value
/// and the index it stopped at. Fraction digits after the first 61
/// significant ones are ignored; the exponent is capped at 19999.
fn ruby_strtod(s: &[u8]) -> (f64, usize) {
    let at = |i: usize| s.get(i).copied().unwrap_or(0);
    let mut i = 0;
    let mut negative = false;
    if at(i) == b'+' || at(i) == b'-' {
        negative = at(i) == b'-';
        i += 1;
    }
    let mut nz0 = false;
    if at(i) == b'0' {
        nz0 = true;
        while at(i) == b'0' {
            i += 1;
        }
        if at(i) == 0 {
            return (0.0, i);
        }
    }
    // The significant digits read and the number of them after the point.
    let mut digits: Vec<u8> = Vec::new();
    let mut nf: i64 = 0;
    let mut nz: usize = 0;
    while at(i).is_ascii_digit() {
        digits.push(at(i));
        i += 1;
    }
    if at(i) == b'.' && at(i + 1).is_ascii_digit() {
        i += 1;
        let mut in_fraction = true;
        if digits.is_empty() {
            while at(i) == b'0' {
                nz += 1;
                i += 1;
            }
            if at(i).is_ascii_digit() {
                nf += nz as i64;
                nz = 0;
            } else {
                in_fraction = false;
            }
        }
        while in_fraction && at(i).is_ascii_digit() {
            let c = at(i);
            i += 1;
            nz += 1;
            if digits.len() > DBL_DIG_4 {
                continue;
            }
            if c != b'0' {
                nf += nz as i64;
                digits.extend(std::iter::repeat_n(b'0', nz - 1));
                digits.push(c);
                nz = 0;
            }
        }
    }
    let mut e: i64 = 0;
    if matches!(at(i), b'e' | b'E') && (!digits.is_empty() || nz > 0 || nz0) {
        let s00 = i;
        i += 1;
        let mut esign = false;
        if at(i) == b'+' || at(i) == b'-' {
            esign = at(i) == b'-';
            i += 1;
        }
        if at(i).is_ascii_digit() {
            while at(i) == b'0' {
                i += 1;
            }
            let s1 = i;
            let mut l: i64 = 0;
            while at(i).is_ascii_digit() {
                l = (l * 10 + i64::from(at(i) - b'0')).min(1 << 40);
                i += 1;
            }
            e = if i - s1 > 8 || l > 19999 { 19999 } else { l };
            if esign {
                e = -e;
            }
        } else {
            i = s00;
        }
    }
    if digits.is_empty() {
        return (0.0, i);
    }
    let text = format!("{}e{}", String::from_utf8_lossy(&digits), e - nf);
    let v: f64 = text.parse().unwrap_or(0.0);
    (if negative { -v } else { v }, i)
}

#[cfg(test)]
mod tests {
    use super::ruby_float;

    fn kind(s: &str) -> &'static str {
        let v = ruby_float(s.as_bytes());
        if v.is_infinite() {
            "inf"
        } else if v == 0.0 {
            "zero"
        } else {
            "fin"
        }
    }

    #[test]
    fn plain_literals() {
        assert_eq!(kind("9.9999e999"), "inf");
        assert_eq!(kind("1.0e-400"), "zero");
        assert_eq!(kind("1.1e-100"), "fin");
        assert_eq!(kind("0.0"), "zero");
        assert_eq!(kind("1e1_0"), "fin");
        assert_eq!(kind("1_0.0_1e-4_00"), "zero");
    }

    #[test]
    fn long_mantissas_are_truncated_as_ruby_does() {
        // Correctly rounded, these are just above half the smallest
        // subnormal (so 5e-324); Ruby drops the digits that make it so.
        assert_eq!(
            kind(
                "2.4703282292062327208828439643411068618252990130716238221279284125033775364e-324"
            ),
            "zero"
        );
        assert_eq!(
            kind("1.79769313486231580793728971405303415079934132710037826936173799e308"),
            "fin"
        );
    }
}
