//! `Style/ExponentialNotation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `float` whose source holds
//! an `e` (lowercase only: `1E5` is never checked), splits the source on
//! `e` and matches the first two parts (mantissa, exponent) against the
//! style's regexps. It has no correction. Parser-vs-Prism mapping:
//!
//! * `float` = a Prism FloatNode, except one inside an ImaginaryNode
//!   (`1e5i` is a Parser `complex`). Under `ParserEngine: parser_prism`
//!   (the default from Ruby 3.3) upstream's `float` is Prism's FloatNode
//!   itself, location included; the sign handling below is the Parser gem's
//!   (`parser_whitequark`).
//! * A sign written right before the number (`-1e5`, `+1e5`) is part of the
//!   literal in both ASTs. Parser also folds a sign separated from the number
//!   by whitespace, a comment or a line continuation (`- 1e5`, `-\n1e5`,
//!   `- # c\n1e5`): its lexer emits `tUNARY_NUM` and the `float`'s source
//!   starts at the sign, comment included. Prism keeps those as a unary
//!   `-@`/`+@` CallNode. The operand Prism gives it can be a method chain
//!   (`- 1e5.abs` is `-(1e5.abs)` in Prism, `(- 1e5).abs` in Parser), so the
//!   float is the leftmost receiver of the operand.
//! * Parser does not fold the sign when `**` follows the number
//!   (`tUNARY_NUM simple_numeric tPOW arg`): `-1e5 ** 2` and `+ 1e5 ** 2`
//!   have the float `1e5`. Prism agrees for `-`, but folds `+1e5 ** 2`
//!   into the FloatNode `+1e5`, so that sign is dropped again.
//! * The regexps use Ruby's line anchors, so a mantissa spanning lines
//!   (`-\n1e5`) passes when one line matches. The source is taken with
//!   CRLF normalized, as Parser's buffer does.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, FloatNode, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/ExponentialNotation";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ExponentialNotation),
    notes: "0 diffs: spec corpus, src+default repos, all three styles, parser_whitequark/parser_prism, \
            spaced/commented unary signs, CRLF/multibyte/heredoc scratch dirs; no correction upstream, \
            -a/-A spec and full corpus 0 diffs",
};

pub struct ExponentialNotation;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Style {
    Scientific,
    Engineering,
    Integral,
}

impl Style {
    fn message(self) -> &'static str {
        match self {
            Style::Scientific => "Use a mantissa >= 1 and < 10.",
            Style::Engineering => {
                "Use an exponent divisible by 3 and a mantissa >= 0.1 and < 1000."
            }
            Style::Integral => "Use an integer as mantissa, without trailing zero.",
        }
    }
}

pub struct Cfg {
    style: Style,
    /// `parser_whitequark`: fold spaced unary signs as the Parser gem does.
    parser_gem: bool,
}

impl super::NativeCop for ExponentialNotation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let name = match cop_config.str("EnforcedStyle") {
            Some(s) => s,
            None => return Err("unsupported EnforcedStyle".into()),
        };
        let style = match name {
            "scientific" => Style::Scientific,
            "engineering" => Style::Engineering,
            "integral" => Style::Integral,
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStyles`; let the bridge reproduce that.
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| s == name)
        {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        let parser_gem = match config.parser_engine().as_str() {
            "parser_whitequark" => true,
            "parser_prism" => false,
            other => return Err(format!("unsupported ParserEngine {other}")),
        };
        Ok(Box::new(Cfg { style, parser_gem }))
    }

    /// Upstream has no correction, so there is nothing to keep in the bridge.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            source: file.source,
            style: self.style,
            parser_gem: self.parser_gem,
            sign_starts: HashMap::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        let mut skip_until = 0;
        for id in nodes.ids_of_any(&[Kind::FloatNode, Kind::ImaginaryNode, Kind::CallNode]) {
            if id < skip_until {
                continue;
            }
            let node = nodes.node(id);
            if let Some(f) = node.as_float_node() {
                w.on_float(&f);
            } else if node.as_imaginary_node().is_some() {
                // A Parser `complex`, not a `float`; it has no other children.
                skip_until = nodes.subtree(id).end;
            } else if let Some(c) = node.as_call_node() {
                w.on_unary(&c);
            }
        }
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s [u8],
    source: &'s crate::source::SourceFile,
    style: Style,
    parser_gem: bool,
    /// FloatNode start -> start of the spaced unary sign Parser folds in.
    sign_starts: HashMap<usize, usize>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// Whether `**` (Parser's `tPOW`) follows the number ending at `end`.
    fn pow_follows(&self, mut i: usize) -> bool {
        let s = self.src;
        loop {
            match s.get(i) {
                Some(b' ' | b'\t' | b'\x0b' | b'\x0c') => i += 1,
                Some(b'\\') if s.get(i + 1) == Some(&b'\n') => i += 2,
                Some(b'\\') if s.get(i + 1) == Some(&b'\r') && s.get(i + 2) == Some(&b'\n') => {
                    i += 3
                }
                _ => break,
            }
        }
        s[i.min(s.len())..].starts_with(b"**")
    }

    /// `on_float`.
    fn on_float(&mut self, node: &FloatNode<'_>) {
        let loc = node.location();
        let float_start = loc.start() as usize;
        let end = loc.end() as usize;
        let begin = match self.sign_starts.get(&float_start) {
            Some(&sign) => sign,
            None if self.parser_gem
                && matches!(self.src[float_start], b'+' | b'-')
                && self.pow_follows(end) =>
            {
                float_start + 1
            }
            None => float_start,
        };
        // Upstream's `Range#source`: transcoded to UTF-8 (a comment folded
        // into the range may hold multibyte text), CRLF as LF.
        let text = self.source.text(begin, end);
        if offense_in(&text, self.style) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                self.style.message().to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    /// A unary `-@`/`+@` call whose operand starts with a float that Parser
    /// lexes as `tUNARY_NUM`: records the sign's start for that float.
    fn on_unary(&mut self, call: &CallNode<'_>) {
        if !self.parser_gem {
            return;
        }
        let name = call.name();
        let name = name.as_slice();
        if name != b"-@" && name != b"+@" {
            return;
        }
        if call.call_operator_loc().is_some() || call.arguments().is_some() {
            return;
        }
        let (Some(msg), Some(receiver)) = (call.message_loc(), call.receiver()) else {
            return;
        };
        let start = call.location().start() as usize;
        if msg.start() as usize != start
            || (receiver.location().start() as usize) < (msg.end() as usize)
        {
            return;
        }
        let Some(float) = leftmost_float(receiver) else {
            return;
        };
        // An already signed float (`- -1e5`) keeps its own sign: Parser
        // folds only the inner one.
        let float_start = float.location().start() as usize;
        if matches!(self.src[float_start], b'+' | b'-') {
            return;
        }
        if self.pow_follows(float.location().end() as usize) {
            return;
        }
        self.sign_starts
            .insert(float.location().start() as usize, start);
    }
}

/// The float that begins `node`, through receivers that begin it.
fn leftmost_float(node: Node<'_>) -> Option<FloatNode<'_>> {
    let mut node = node;
    loop {
        if let Some(f) = node.as_float_node() {
            return Some(f);
        }
        let start = node.location().start() as usize;
        let next = if let Some(c) = node.as_call_node() {
            c.receiver()
        } else if let Some(c) = node.as_constant_path_node() {
            c.parent()
        } else {
            None
        }?;
        if next.location().start() as usize != start {
            return None;
        }
        node = next;
    }
}

/// `offense?(node)` on the float's source.
fn offense_in(source: &str, style: Style) -> bool {
    if !source.contains('e') {
        return false;
    }
    let mut parts = source.split('e');
    let mantissa = parts.next().unwrap_or("");
    let exponent = parts.next();
    match style {
        Style::Scientific => !any_line(mantissa, scientific_line),
        Style::Engineering => !engineering(mantissa, exponent),
        Style::Integral => !any_line(mantissa, integral_line),
    }
}

/// Ruby's `^...$` anchors match at line boundaries, and none of the
/// patterns can cross a newline, so a pattern matches when one line does.
fn any_line(s: &str, f: fn(&[char]) -> bool) -> bool {
    s.split('\n').any(|line| {
        let chars: Vec<char> = line.chars().collect();
        f(&chars)
    })
}

/// Strips an optional leading `-` (`-?`).
fn opt_minus(l: &[char]) -> &[char] {
    l.strip_prefix(&['-']).unwrap_or(l)
}

fn is_digit(c: &char) -> bool {
    c.is_ascii_digit()
}

fn nonzero_digit(c: &char) -> bool {
    matches!(c, '1'..='9')
}

/// `/^-?[1-9](\.\d*[0-9])?$/` on one line.
fn scientific_line(l: &[char]) -> bool {
    let l = opt_minus(l);
    match l.split_first() {
        Some((c, rest)) if nonzero_digit(c) => match rest.split_first() {
            None => true,
            // `\d*[0-9]` = one or more digits.
            Some(('.', digits)) => !digits.is_empty() && digits.iter().all(is_digit),
            Some(_) => false,
        },
        _ => false,
    }
}

/// `/^-?[1-9](\d*[1-9])?$/` on one line.
fn integral_line(l: &[char]) -> bool {
    let l = opt_minus(l);
    match l.split_first() {
        Some((c, rest)) if nonzero_digit(c) => {
            rest.is_empty() || (rest.iter().all(is_digit) && nonzero_digit(rest.last().unwrap()))
        }
        _ => false,
    }
}

/// `engineering?(node)`.
fn engineering(mantissa: &str, exponent: Option<&str>) -> bool {
    // `Regexp#match?(nil)` is false.
    let Some(exponent) = exponent else {
        return false;
    };
    let exp_line = |l: &[char]| {
        let l = opt_minus(l);
        !l.is_empty() && l.iter().all(is_digit)
    };
    if !any_line(exponent, exp_line) {
        return false;
    }
    if !ruby_to_i_divisible_by_3(exponent) {
        return false;
    }
    // `/^-?\d{4}/`
    if any_line(mantissa, |l| {
        let l = opt_minus(l);
        l.len() >= 4 && l[..4].iter().all(is_digit)
    }) {
        return false;
    }
    // `/^-?0\d/`
    if any_line(mantissa, |l| {
        let l = opt_minus(l);
        l.len() >= 2 && l[0] == '0' && is_digit(&l[1])
    }) {
        return false;
    }
    // `/^-?0.0/` (`.` is any character but a newline)
    if any_line(mantissa, |l| {
        let l = opt_minus(l);
        l.len() >= 3 && l[0] == '0' && l[2] == '0'
    }) {
        return false;
    }
    true
}

/// `(s.to_i % 3).zero?`, with `String#to_i`'s parse: leading whitespace, an
/// optional sign, then digits with single underscores between them.
fn ruby_to_i_divisible_by_3(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() && matches!(b[i], b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r') {
        i += 1;
    }
    if i < b.len() && matches!(b[i], b'+' | b'-') {
        i += 1;
    }
    let mut rem = 0u32;
    let mut prev_digit = false;
    while i < b.len() {
        match b[i] {
            d @ b'0'..=b'9' => {
                rem = (rem * 10 + u32::from(d - b'0')) % 3;
                prev_digit = true;
            }
            b'_' if prev_digit && b.get(i + 1).is_some_and(u8::is_ascii_digit) => {
                prev_digit = false;
            }
            _ => break,
        }
        i += 1;
    }
    rem == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn off(src: &str, style: Style) -> bool {
        offense_in(src, style)
    }

    #[test]
    fn scientific() {
        for good in ["1e7", "3e3", "1.17e6", "-1.5e3", "-\n1e5", "1.0e5"] {
            assert!(!off(good, Style::Scientific), "{good}");
        }
        for bad in ["10e6", "0.3e4", "11.7e5", "+1e5", "- 1e5", "1_0e5", "1.e5"] {
            assert!(off(bad, Style::Scientific), "{bad}");
        }
        assert!(!off("1E5", Style::Scientific));
        assert!(!off("10.5", Style::Scientific));
    }

    #[test]
    fn engineering_style() {
        for good in ["32e6", "10e3", "1.2e6", "1.232e9", "0.1e3", "-3e-3"] {
            assert!(!off(good, Style::Engineering), "{good}");
        }
        for bad in [
            "3.2e7", "0.1e5", "12e5", "1232e6", "1e+3", "0.01e3", "01e3", "1e1_2",
        ] {
            assert!(off(bad, Style::Engineering), "{bad}");
        }
    }

    #[test]
    fn integral_style() {
        for good in ["32e6", "1e4", "12e5", "-12e5"] {
            assert!(!off(good, Style::Integral), "{good}");
        }
        for bad in ["3.2e7", "0.1e5", "120e4", "+1e4"] {
            assert!(off(bad, Style::Integral), "{bad}");
        }
    }

    #[test]
    fn to_i() {
        assert!(ruby_to_i_divisible_by_3("12"));
        assert!(ruby_to_i_divisible_by_3("x\n12"));
        assert!(!ruby_to_i_divisible_by_3(" -1_0"));
        assert!(!ruby_to_i_divisible_by_3("1__0"));
        assert!(ruby_to_i_divisible_by_3("3_"));
    }
}
