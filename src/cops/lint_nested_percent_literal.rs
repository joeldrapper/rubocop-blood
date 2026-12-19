//! `Lint/NestedPercentLiteral`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `array` whose
//! `loc.begin` starts with `%` and whose type (the begin minus its
//! delimiter) is one of `PERCENT_LITERAL_TYPES`, and flags the whole array
//! when any child's `children.first.to_s.scrub` matches `\A<type>\W` for one
//! of those types without being a whole `sprintf` format sequence
//! (`FormatString::SEQUENCE`). No autocorrection. Parser-vs-Prism mapping:
//!
//! * `array` = a Prism ArrayNode; `loc.begin` = `opening_loc` (`%w[`,
//!   `%I(`, ...; a bracketless array has none).
//! * The children of a `%w`/`%W` array are `str` (Prism StringNode) or
//!   `dstr` (InterpolatedStringNode); of `%i`/`%I`, `sym` (SymbolNode) or
//!   `dsym` (InterpolatedSymbolNode). A `str`/`sym`'s first child is its
//!   value = Prism's `unescaped` bytes (`%w[a\ b]` is `"a b"`, `%W[\x25w(]`
//!   is `"%w("`). A `dstr`/`dsym`'s first child is a node, whose `to_s` is
//!   its S-expression (`(str ...` / `(begin ...`), which starts with `(` and
//!   so never matches.
//! * `\W` is Ruby's ASCII-only negated `\w`: any char but `[A-Za-z0-9_]`,
//!   so any non-ASCII byte (or the U+FFFD `scrub` leaves) counts. The
//!   format-sequence check runs `FormatString::SEQUENCE` on Onigmo over the
//!   lossily decoded value, as `scrub` does.

use super::util::offense;
use crate::config::regex::Lazy;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::ArrayNode;

pub const COP_NAME: &str = "Lint/NestedPercentLiteral";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NestedPercentLiteral),
    notes: "spec corpus, 5 repos own and default config: 0 diffs; no options, no autocorrect",
};

const MSG: &str = "Within percent literals, nested percent literals do not function and may be unwanted in the result.";

/// `PreferredDelimiters::PERCENT_LITERAL_TYPES`.
const PERCENT_LITERAL_TYPES: &[&[u8]] = &[
    b"%", b"%i", b"%I", b"%q", b"%Q", b"%r", b"%s", b"%w", b"%W", b"%x",
];

/// `/\A#{FormatString::SEQUENCE}\z/`, written without the `x` flag.
/// FLAG = `(?:[ #0+-]|\d+\$)`, NUMBER = `(?:\d+|\*(?:\d+\$)?|#\{.*?\})`,
/// PRECISION = `\.NUMBER?`, NAME = `<\w+>`, TYPE = `[bBdiouxXeEfgGaAcps]`,
/// TEMPLATE_NAME = `(?<!#)\{\w+\}`.
static FORMAT_SEQUENCE: Lazy = Lazy::new(concat!(
    r"\A(?:%%",
    r"|%(?:[ #0+-]|\d+\$)*",
    r"(?:",
    r"(?:",
    r"(?:\d+|\*(?:\d+\$)?|#\{.*?\})?(?:\.(?:\d+|\*(?:\d+\$)?|#\{.*?\})?)?(?:<\w+>)?",
    r"|(?:\d+|\*(?:\d+\$)?|#\{.*?\})?<\w+>(?:\.(?:\d+|\*(?:\d+\$)?|#\{.*?\})?)?",
    r"|<\w+>(?:[ #0+-]|\d+\$)*(?:\d+|\*(?:\d+\$)?|#\{.*?\})?(?:\.(?:\d+|\*(?:\d+\$)?|#\{.*?\})?)?",
    r")[bBdiouxXeEfgGaAcps]",
    r"|(?:\d+|\*(?:\d+\$)?|#\{.*?\})?(?:\.(?:\d+|\*(?:\d+\$)?|#\{.*?\})?)?(?<!#)\{\w+\}",
    r"))\z",
));

pub struct NestedPercentLiteral;

pub struct Cfg;

impl super::NativeCop for NestedPercentLiteral {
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
        let mut w = Walker { offenses: vec![] };
        for (_, node) in file.nodes().of(super::nodes::Kind::ArrayNode) {
            w.visit_array_node(&node.as_array_node().unwrap());
        }
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// `PercentLiteral#percent_literal?` and `#type` in `types`.
fn percent_literal(node: &ArrayNode<'_>) -> bool {
    let Some(open) = node.opening_loc() else {
        return false;
    };
    let Ok(begin) = std::str::from_utf8(open.as_slice()) else {
        return false;
    };
    if !begin.starts_with('%') {
        return false;
    }
    // `source[0..-2]`: everything but the last character.
    let ty = match begin.char_indices().last() {
        Some((i, _)) => &begin.as_bytes()[..i],
        None => return false,
    };
    PERCENT_LITERAL_TYPES.contains(&ty)
}

/// Not in `[A-Za-z0-9_]` (Ruby's default `\W`).
fn non_word(b: u8) -> bool {
    !(b.is_ascii_alphanumeric() || b == b'_')
}

/// `REGEXES.any? { |regex| literal.match?(regex) }`.
fn starts_with_percent_literal(lit: &[u8]) -> bool {
    match lit {
        [b'%', c, ..] if non_word(*c) => true,
        [b'%', t, c, ..] => b"iIqQrswWx".contains(t) && non_word(*c),
        _ => false,
    }
}

impl Walker {
    fn contains_percent_literals(node: &ArrayNode<'_>) -> bool {
        node.elements().iter().any(|child| {
            let matches = |lit: &[u8]| {
                starts_with_percent_literal(lit)
                    && !FORMAT_SEQUENCE.is_match(&String::from_utf8_lossy(lit))
            };
            if let Some(s) = child.as_string_node() {
                matches(s.unescaped())
            } else if let Some(s) = child.as_symbol_node() {
                matches(s.unescaped())
            } else {
                false
            }
        })
    }
}

impl Walker {
    fn visit_array_node(&mut self, node: &ArrayNode<'_>) {
        if percent_literal(node) && Self::contains_percent_literals(node) {
            let loc = node.location();
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                loc.start() as usize,
                loc.end() as usize,
                None,
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_sequences() {
        for s in [
            "%%", "%1s", "%2d", "%.3f", "%-1s", "%+d", "%#x", "%<name>s", "%{name}", "%-5s",
        ] {
            assert!(FORMAT_SEQUENCE.is_match(s), "{s}");
        }
        for s in ["%w[", "%+", "%i[", "%[", "#%{a}", "%#{a}"] {
            assert!(!FORMAT_SEQUENCE.is_match(s), "{s}");
        }
    }

    #[test]
    fn prefixes() {
        assert!(starts_with_percent_literal(b"%i["));
        assert!(starts_with_percent_literal(b"%["));
        assert!(starts_with_percent_literal(b"%w\xff"));
        assert!(!starts_with_percent_literal(b"%i"));
        assert!(!starts_with_percent_literal(b"%"));
        assert!(!starts_with_percent_literal(b"%ia"));
        assert!(!starts_with_percent_literal(b"1%+"));
    }
}
