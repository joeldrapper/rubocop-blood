//! `Style/NumericLiterals`, matched on Prism's AST.
//!
//! Upstream checks every Parser `int` and `float` node (`on_int`,
//! `on_float`) by its source text. How those map onto Prism:
//!
//! * An `IntegerNode`/`FloatNode` is an `int`/`float`, with the same range,
//!   except below an `ImaginaryNode` (`1i` is a Parser `complex`, with no
//!   `int` child). A `RationalNode` has no numeric child. `__LINE__` is an
//!   `int` in Parser and a `SourceLineNode` in Prism; its source never
//!   matches the cop's offense regexps, so it is skipped.
//! * `parser_prism` (target Ruby 3.3 and later by default) keeps Prism's
//!   shapes: `- 1` is `(send (int 1) :-@)`, `+1 ** 2` has the `int` `+1`.
//! * `parser_whitequark` lexes a sign, whitespace (or a line continuation)
//!   and a digit as one numeric literal (`tUNARY_NUM`): `- 12345` is
//!   `(int -12345)` with source `- 12345`, and it binds tighter than method
//!   calls on it (`- 12345.abs` is `(send (int -12345) :abs)`), where Prism
//!   has a `-@`/`+@` call around the whole receiver chain. The exception is
//!   a literal directly followed by `**` (`tUNARY_NUM simple_numeric tPOW
//!   arg`): the sign stays a `-@`/`+@` send around the power and the `int`
//!   is unsigned. That also holds for `+12345 ** 2`, which Prism lexes as
//!   the literal `+12345`: Parser's `int` there starts after the `+`.
//!
//! The source text is upstream's `node.source`: Parser's buffer, with CRLF
//! read as LF. `format_number`'s `Integer(int_part)` raises `ArgumentError`
//! for a whitequark literal with a line continuation (`-\` newline
//! `12345`); the offense is then not added and the error is reported, as
//! `Commissioner` does.
//!
//! `exclude_limit 'MinDigits'` and the corrector block's
//! `config_to_allow_offenses` only matter for `--auto-gen-config`, which
//! the runner does not support natively.

use super::nodes::Kind;
use crate::config::value::{Regexp, Value, inspect_str};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};
use std::collections::HashMap;
use std::sync::Arc;

pub const COP_NAME: &str = "Style/NumericLiterals";

const MSG: &str =
    "Use underscores(_) as thousands separator and separate every 3 digits with them.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NumericLiterals),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            MinDigits/Strict/AllowedNumbers/AllowedPatterns variants, parser_whitequark \
            and parser_prism sign shapes; autocorrect -a/-A on repos and specs",
};

pub struct NumericLiterals;

#[derive(Clone, Copy)]
enum MinDigits {
    Int(i64),
    Float(f64),
}

impl MinDigits {
    /// `int.size >= min_digits`.
    fn reached(self, size: usize) -> bool {
        match self {
            MinDigits::Int(i) => (size as i128) >= i as i128,
            MinDigits::Float(f) => (size as f64) >= f,
        }
    }
}

struct Configured {
    min_digits: MinDigits,
    strict: bool,
    allowed_numbers: Vec<String>,
    patterns: Vec<Arc<Regexp>>,
    whitequark: bool,
}

/// `Array(cop_config.fetch(key, []))`.
fn array(cop_config: &crate::config::CopConfig, key: &str) -> Vec<Value> {
    cop_config.get(key).map(Value::to_array).unwrap_or_default()
}

impl super::NativeCop for NumericLiterals {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let min_digits = match cop_config.get("MinDigits") {
            Some(Value::Int(i)) => MinDigits::Int(*i),
            Some(Value::Float(f)) if !f.is_nan() => MinDigits::Float(*f),
            other => {
                return Err(format!(
                    "unsupported MinDigits {}",
                    other.map_or("nil".into(), Value::inspect)
                ));
            }
        };
        let strict = cop_config.get("Strict").is_some_and(Value::truthy);
        // `cop_config.fetch('AllowedNumbers', []).map(&:to_s)`.
        let allowed_numbers = match cop_config.get("AllowedNumbers") {
            None => vec![],
            Some(Value::Array(a)) => a.iter().map(Value::to_s).collect(),
            Some(other) => {
                return Err(format!("unsupported AllowedNumbers {}", other.inspect()));
            }
        };
        // `AllowedPattern#allowed_patterns`, each entry then interpolated
        // into `/\A#{regexp}\z/`.
        let mut deprecated = array(cop_config, "IgnoredMethods");
        deprecated.extend(array(cop_config, "ExcludedMethods"));
        let mut pattern_values = array(cop_config, "AllowedPatterns");
        pattern_values.extend(array(cop_config, "IgnoredPatterns"));
        if deprecated.iter().any(|v| matches!(v, Value::Regexp(_))) {
            pattern_values.extend(deprecated);
        }
        let mut patterns = Vec::with_capacity(pattern_values.len());
        for v in &pattern_values {
            let re = Arc::new(Regexp::new(format!("\\A{}\\z", v.to_s()), 0));
            if re.compiled().is_none() {
                return Err(format!("invalid allowed pattern /{}/", re.source));
            }
            patterns.push(re);
        }
        Ok(Box::new(Configured {
            min_digits,
            strict,
            allowed_numbers,
            patterns,
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cop: self,
            file,
            begins: HashMap::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        // `1i` is a Parser `complex`, with no `int` or `float` child.
        let mut skip_until = 0;
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IntegerNode,
            Kind::FloatNode,
            Kind::ImaginaryNode,
        ]) {
            if id < skip_until {
                continue;
            }
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::CallNode => {
                    if self.whitequark {
                        v.whitequark_call(&node.as_call_node().unwrap());
                    }
                }
                Kind::ImaginaryNode => skip_until = nodes.subtree(id).end,
                _ => v.check(node),
            }
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    cop: &'a Configured,
    file: &'a super::FileContext<'f>,
    /// parser_whitequark: the Parser `int`/`float` begin of the Prism
    /// literal starting at the key.
    begins: HashMap<usize, usize>,
    offenses: Vec<Offense>,
}

fn is_number(node: &Node<'_>) -> bool {
    node.as_integer_node().is_some() || node.as_float_node().is_some()
}

/// A binary `**` call (`a ** b`, not `a.**(b)`).
fn binary_pow(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"**" && call.call_operator_loc().is_none()
}

/// A prefix `-x`/`+x` (`-@`/`+@` with no dot, arguments or block).
fn unary_sign(call: &CallNode<'_>) -> bool {
    matches!(call.name().as_slice(), b"-@" | b"+@")
        && call.call_operator_loc().is_none()
        && call.arguments().is_none()
        && call.block().is_none()
        && call
            .message_loc()
            .is_some_and(|m| matches!(m.as_slice(), b"-" | b"+"))
        && call
            .receiver()
            .is_some_and(|r| call.location().start() < r.location().start())
}

impl Checker<'_, '_> {
    /// parser_whitequark's shapes for a sign before a literal.
    fn whitequark_call(&mut self, call: &CallNode<'_>) {
        let src = &self.file.source.raw;
        if binary_pow(call) {
            // `+12345 ** 2`: the `int` is `12345`.
            if let Some(r) = call.receiver().filter(is_number) {
                let start = r.location().start() as usize;
                if src.get(start) == Some(&b'+') {
                    self.begins.insert(start, start + 1);
                }
            }
        }
        if !unary_sign(call) {
            return;
        }
        // The literal leftmost in the receiver chain, and its parent.
        let mut node = call.receiver().expect("unary receiver");
        let mut parent: Option<CallNode<'_>> = None;
        while !is_number(&node) {
            let Some(c) = node.as_call_node() else {
                return;
            };
            let Some(r) = c.receiver() else {
                return;
            };
            if r.location().start() != c.location().start() {
                return;
            }
            node = r;
            parent = Some(c);
        }
        if parent.as_ref().is_some_and(binary_pow) {
            return; // `- 12345 ** 2`: `(send (send (int 12345) :** ...) :-@)`
        }
        let start = node.location().start() as usize;
        if !src.get(start).is_some_and(u8::is_ascii_digit) {
            return; // `- -1` is a `-@` send
        }
        self.begins.insert(start, call.location().start() as usize);
    }

    fn check(&mut self, node: &Node<'_>) {
        let loc = node.location();
        let end = loc.end() as usize;
        let start = loc.start() as usize;
        let begin = self.begins.get(&start).copied().unwrap_or(start);
        let source = parser_source(&self.file.source.raw[begin..end]);
        let int = integer_part(&source);
        let int = int.as_str();
        let cop = self.cop;
        if int.starts_with('0')
            || cop.allowed_numbers.iter().any(|n| *n == int)
            || cop.patterns.iter().any(|re| re.is_match(int))
            || !cop.min_digits.reached(int.chars().count())
        {
            return;
        }
        let offense = all_digits_line(int) || has_four_digits(int) || short_group(int, cop.strict);
        if !offense {
            return;
        }
        let replacement = match format_number(&source) {
            Ok(r) => r,
            Err(message) => {
                if self.file.enabled_lines(COP_NAME, begin, end) {
                    let src = self.file.source;
                    self.file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: Some(crate::cops::util::line0(src, begin) as u64 + 1),
                        column: Some(crate::cops::util::column(src, begin) as u64),
                        class: "ArgumentError".into(),
                        message,
                    });
                    return;
                }
                // A disabled offense: upstream skips the corrector block.
                self.offenses.push(crate::cops::util::offense(
                    COP_NAME,
                    Severity::Convention,
                    MSG.into(),
                    begin,
                    end,
                    None,
                ));
                return;
            }
        };
        self.offenses.push(crate::cops::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.into(),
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

/// The node's source as Parser's buffer has it (CRLF read as LF).
fn parser_source(raw: &[u8]) -> String {
    String::from_utf8_lossy(raw).replace("\r\n", "\n")
}

/// `IntegerNode#integer_part`:
/// `source.sub(/^[+-]/, '').split(/[eE.]/, 2).first`.
fn integer_part(source: &str) -> String {
    let b = source.as_bytes();
    let sign = (0..b.len()).find(|&i| (i == 0 || b[i - 1] == b'\n') && matches!(b[i], b'+' | b'-'));
    let rest = match sign {
        Some(i) => format!("{}{}", &source[..i], &source[i + 1..]),
        None => source.to_string(),
    };
    match rest.find(['e', 'E', '.']) {
        Some(i) => rest[..i].to_string(),
        None => rest,
    }
}

/// `/^\d+$/`: some line of `s` is all (ASCII) digits.
fn all_digits_line(s: &str) -> bool {
    s.split('\n')
        .any(|l| !l.is_empty() && l.bytes().all(|b| b.is_ascii_digit()))
}

/// `/\d{4}/`.
fn has_four_digits(s: &str) -> bool {
    let mut run = 0;
    for b in s.bytes() {
        run = if b.is_ascii_digit() { run + 1 } else { 0 };
        if run >= 4 {
            return true;
        }
    }
    false
}

/// `short_group_regex`: `/_\d{1,2}_/`, or `/_\d{1,2}(_|$)/` when strict.
fn short_group(s: &str, strict: bool) -> bool {
    let b = s.as_bytes();
    for (i, _) in b.iter().enumerate().filter(|(_, c)| **c == b'_') {
        let digits = b[i + 1..].iter().take_while(|c| c.is_ascii_digit()).count();
        if !(1..=2).contains(&digits) {
            continue;
        }
        match b.get(i + 1 + digits) {
            Some(b'_') => return true,
            None | Some(b'\n') if strict => return true,
            _ => {}
        }
    }
    false
}

/// `format_number`: `Err` holds the `ArgumentError` message `Integer()`
/// raises.
fn format_number(source: &str) -> Result<String, String> {
    let source: String = source
        .chars()
        .filter(|c| !matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
        .collect();
    let (int_part, rest) = match source.find(['e', 'E', '.']) {
        Some(i) => (&source[..i], Some(&source[i..])),
        None => (source.as_str(), None),
    };
    let Some((negative, digits)) = ruby_integer(int_part) else {
        return Err(format!(
            "invalid value for Integer(): {}",
            inspect_str(int_part)
        ));
    };
    // `int_part.abs.to_s.reverse.gsub(/...(?=.)/, '\&_').reverse`
    let mut formatted = String::with_capacity(digits.len() * 4 / 3 + 1);
    if negative {
        formatted.push('-');
    }
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            formatted.push('_');
        }
        formatted.push(c);
    }
    // The delimiter and the rest after it, as `split(DELIMITER_REGEXP, 2)`.
    if let Some(rest) = rest {
        formatted.push_str(rest);
    }
    Ok(formatted)
}

/// `Integer(str)` for a string without whitespace: whether the value is
/// negative, and its absolute value in decimal. `None` where it raises.
fn ruby_integer(s: &str) -> Option<(bool, String)> {
    let (neg, body) = match s.as_bytes().first() {
        Some(b'-') => (true, &s[1..]),
        Some(b'+') => (false, &s[1..]),
        _ => (false, s),
    };
    let lower = body.to_ascii_lowercase();
    let (base, digits) = if let Some(d) = lower.strip_prefix("0x") {
        (16, d)
    } else if let Some(d) = lower.strip_prefix("0b") {
        (2, d)
    } else if let Some(d) = lower.strip_prefix("0o") {
        (8, d)
    } else if let Some(d) = lower.strip_prefix("0d") {
        (10, d)
    } else if lower.starts_with('0') {
        (8, lower.as_str())
    } else {
        (10, lower.as_str())
    };
    // Digits of the base, with single underscores between them.
    let b = digits.as_bytes();
    if b.is_empty() || b[0] == b'_' || b[b.len() - 1] == b'_' || digits.contains("__") {
        return None;
    }
    let mut values = Vec::with_capacity(b.len());
    for &c in b {
        if c == b'_' {
            continue;
        }
        let v = (c as char).to_digit(36)?;
        if v >= base {
            return None;
        }
        values.push(v);
    }
    // Base conversion into little-endian decimal digits.
    let mut dec: Vec<u32> = vec![0];
    for v in values {
        let mut carry = v;
        for d in dec.iter_mut() {
            let x = *d * base + carry;
            *d = x % 10;
            carry = x / 10;
        }
        while carry > 0 {
            dec.push(carry % 10);
            carry /= 10;
        }
    }
    while dec.len() > 1 && dec.last() == Some(&0) {
        dec.pop();
    }
    let zero = dec == [0];
    let text: String = dec
        .iter()
        .rev()
        .map(|d| char::from_digit(*d, 10).unwrap())
        .collect();
    Some((neg && !zero, text))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn regexps() {
        assert!(all_digits_line("12345"));
        assert!(all_digits_line("\\\n12345"));
        assert!(!all_digits_line(" 12345"));
        assert!(has_four_digits("1_0000"));
        assert!(!has_four_digits("1_000"));
        assert!(short_group("1_00_000", false));
        assert!(!short_group("10_000_00", false));
        assert!(short_group("10_000_00", true));
        assert!(!short_group("10_000_000", true));
    }

    #[test]
    fn formatting() {
        assert_eq!(format_number("1000000").unwrap(), "1_000_000");
        assert_eq!(format_number("-1_00_000").unwrap(), "-100_000");
        assert_eq!(format_number("+12345").unwrap(), "12_345");
        assert_eq!(format_number("- 12345.0e3").unwrap(), "-12_345.0e3");
        assert_eq!(format_number("123456E3").unwrap(), "123_456E3");
        assert_eq!(format_number("-0123").unwrap(), "-83");
        assert_eq!(
            format_number("-\\\n12345").unwrap_err(),
            "invalid value for Integer(): \"-\\\\12345\""
        );
        assert_eq!(integer_part("-1_000.5"), "1_000");
        assert_eq!(integer_part("- 12345"), " 12345");
    }
}
