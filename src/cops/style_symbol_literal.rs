//! `Style/SymbolLiteral`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_sym`: a `sym` node whose
//! source matches `/\A:["'][A-Za-z_]\w*["']\z/` (Ruby's `\w` is ASCII-only,
//! so the match is byte-wise) is an offense at the whole node, corrected by
//! replacing it with its source with every `'` and `"` deleted.
//!
//! In Prism every Parser `sym` is a `SymbolNode` with the same location:
//! `:"foo"`, `:'foo'`, `%s(foo)`, `%i[]` elements, `alias`/`undef` names and
//! hash labels (`foo:`, `"foo":`). Only the quoted `:"..."`/`:'...'` forms
//! can match; interpolated symbols are Parser `dsym`s (Prism's
//! `InterpolatedSymbolNode`) and are not checked. The regexp allows mixed
//! quotes (`:"foo'`), which no valid source has.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::SymbolNode;

pub const COP_NAME: &str = "Style/SymbolLiteral";
pub const COP: super::Cop = super::Cop {
    native: Some(&SymbolLiteral),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), -a/-A (corpus + spec mini corpus), fixtures for alias/undef, %i/%s, labels and `\"k\":` keys, pattern matching, dsym, csend, ::Const, heredoc interpolation, disable directive, `it`/`_1` at TargetRubyVersion 2.6/3.4, CRLF, Latin-1 magic encoding, invalid UTF-8, non-ASCII names. No options",
};

const MSG: &str = "Do not use strings for word-like symbol literals.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct SymbolLiteral;

impl super::NativeCop for SymbolLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.source.raw, file.nodes())
    }
}

/// Runs the cop over one parsed file.
pub fn check(src: &[u8], nodes: &super::nodes::NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker {
        src,
        offenses: vec![],
    };
    for (_, n) in nodes.of(super::nodes::Kind::SymbolNode) {
        v.visit_symbol_node(&n.as_symbol_node().unwrap());
    }
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

/// `/\A:["'][A-Za-z_]\w*["']\z/`.
fn word_like(s: &[u8]) -> bool {
    let quote = |b: u8| b == b'"' || b == b'\'';
    let [b':', open, first, rest @ .., close] = s else {
        return false;
    };
    quote(*open)
        && quote(*close)
        && (first.is_ascii_alphabetic() || *first == b'_')
        && rest.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

impl Checker<'_> {
    fn visit_symbol_node(&mut self, node: &SymbolNode<'_>) {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let source = &self.src[begin..end];
        if !word_like(source) {
            return;
        }
        let replacement: Vec<u8> = source
            .iter()
            .copied()
            .filter(|&b| b != b'"' && b != b'\'')
            .collect();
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
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::word_like;

    #[test]
    fn matches_upstream_regexp() {
        for s in [
            &b":\"test\""[..],
            b":'a'",
            b":\"_x1\"",
            b":'Ab_9'",
            b":\"a'",
        ] {
            assert!(word_like(s), "{}", String::from_utf8_lossy(s));
        }
        for s in [
            &b":test"[..],
            b":\"\"",
            b":\"1\"",
            b":\"t o\"",
            b":\"\\tab\"",
            b"\"foo\":",
            b"%s(foo)",
            b":\"a\xc3\xa9\"",
            b":\"a?\"",
            b"::\"a\"",
        ] {
            assert!(!word_like(s), "{}", String::from_utf8_lossy(s));
        }
    }
}
