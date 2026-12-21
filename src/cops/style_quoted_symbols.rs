//! `Style/QuotedSymbols`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `sym` (`on_sym`) whose
//! source is quoted (`:'a'`, `:"a"`, or a quoted label key `'a':`), with
//! `StringLiteralsHelp#wrong_quotes?` plus, for `double_quotes`,
//! `invalid_double_quotes?`, and replaces the symbol's source.
//!
//! Which Prism nodes are Parser `sym`s:
//!
//! * A `SymbolNode`, except when Parser builds a `dsym`: a quoted symbol
//!   whose content spans several physical lines (Parser splits it into one
//!   `str` per line, as for strings; see `style_string_literals::line_chunks`)
//!   or whose value is empty (`:""`, `:"\<newline>"`: no `str` child).
//! * Not the key of a hash pattern pair without a value (`in {"a":}`): Prism
//!   has an `AssocNode` with an `ImplicitNode` value, Parser a `match_var`.
//! * A label's Parser range stops before its `:` (`"a"` of `"a":`).
//!
//! `SymbolHelp#hash_key?` compares nodes structurally
//! (`node == node.parent.child_nodes.first`), so a pair's *value* is a "hash
//! key" too when it is a `sym` equal to the key (`{a: :"a"}`); then
//! `wrong_quotes?` sees its whole source, and with a label key the
//! correction strips one character on each side (`:"a"` becomes `'"a'`).
//! This mirrors upstream exactly.
//!
//! Corrections work on the node's *source* text as Parser's buffer holds it
//! (re-encoded to UTF-8, CRLF as LF), through `Util#to_string_literal` and
//! `String#inspect` (shared with `Style/SymbolArray`'s `percent_array`).

use super::nodes::Kind;
use super::style_string_literals::{EnforcedStyle, line_chunks, wrong_quotes};
use super::style_symbol_array::percent_array::{StrEnc, inspect, to_string_literal};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{AssocNode, SymbolNode};

pub const COP_NAME: &str = "Style/QuotedSymbols";

const MSG_SINGLE: &str =
    "Prefer single-quoted symbols when you don't need string interpolation or special symbols.";
const MSG_DOUBLE: &str = "Prefer double-quoted symbols unless you need single quotes to avoid extra backslashes for escaping.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&QuotedSymbols),
    notes: "0 diffs: spec corpus, 5 repos default config, 3 EnforcedStyles x 3 StringLiterals settings (single/double/disabled) + Preview on 3 repos, -a/-A on spec corpus + 3 repos + 3 variants, edge cases (CRLF, BOM, binary, Shift_JIS, multibyte, labels, patterns, dsym-shaped multi-line, `{a: :\"a\"}` hash_key? quirk)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct QuotedSymbols;

impl super::NativeCop for QuotedSymbols {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style`: raises for a style missing from
        // `SupportedStyles` (left to the bridge).
        let own = cop_config
            .str("EnforcedStyle")
            .ok_or("EnforcedStyle is not a string")?;
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| s == own)
        {
            return Err(format!("unsupported EnforcedStyle {own}"));
        }
        // `QuotedSymbols#style`.
        let style = match own {
            "single_quotes" => EnforcedStyle::SingleQuotes,
            "double_quotes" => EnforcedStyle::DoubleQuotes,
            "same_as_string_literals" => {
                if !config.cop_enabled_in_config("Style/StringLiterals") {
                    EnforcedStyle::SingleQuotes
                } else {
                    // `string_literals_config['EnforcedStyle'].to_sym`.
                    let sl = config.for_cop_owned("Style/StringLiterals");
                    match sl.str("EnforcedStyle") {
                        Some("single_quotes") => EnforcedStyle::SingleQuotes,
                        Some("double_quotes") => EnforcedStyle::DoubleQuotes,
                        other => {
                            return Err(format!(
                                "unsupported Style/StringLiterals EnforcedStyle {other:?}"
                            ));
                        }
                    }
                }
            }
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// `QuotedSymbols#style`, resolved.
    style: EnforcedStyle,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        if !raw.iter().any(|&b| b == b'\'' || b == b'"') {
            return vec![];
        }
        let enc = if file.source.encoding().is_binary() {
            StrEnc::Binary
        } else {
            StrEnc::Utf8
        };
        let mut v = Checker {
            file,
            style: self.style,
            enc,
            pair: None,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for (id, n) in nodes.of(Kind::SymbolNode) {
            // The old walk's `pair`: the innermost enclosing `AssocNode`.
            v.pair = nodes
                .ancestors(id)
                .find_map(|a| nodes.node(a).as_assoc_node())
                .map(|a| v.pair_of(&a));
            v.on_symbol(&n.as_symbol_node().expect("a SymbolNode"));
        }
        v.offenses
    }
}

/// The `AssocNode` (Parser `pair`) whose direct children are being visited.
struct Pair {
    /// Prism ranges of the key and the value.
    key: (usize, usize),
    value: (usize, usize),
    /// The key's value when the key is a Parser `sym`.
    key_sym: Option<Vec<u8>>,
    /// `pair.colon?` (a label key).
    colon: bool,
    /// A hash pattern key without a value: Parser `match_var`, no `sym`.
    implicit: bool,
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    style: EnforcedStyle,
    enc: StrEnc,
    pair: Option<Pair>,
    offenses: Vec<Offense>,
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Whether Parser builds this `SymbolNode` as a `sym` (not a `dsym`).
fn parser_sym(src: &[u8], node: &SymbolNode<'_>) -> bool {
    if node.unescaped().is_empty() {
        return false;
    }
    let value = node.content_loc();
    // `:"`/`"` interpolate; `:'`/`'`/`%s(` don't.
    let interpolating = node
        .opening_loc()
        .is_some_and(|o| o.as_slice().contains(&b'"'));
    line_chunks(
        src,
        value.start() as usize,
        value.end() as usize,
        interpolating,
    )
    .len()
        == 1
}

impl Checker<'_, '_> {
    /// `QuotedSymbols#on_sym`; `hash_key` is `SymbolHelp#hash_key?`,
    /// `colon` the parent pair's `colon?`.
    fn on_sym(&mut self, node: &SymbolNode<'_>, hash_key: bool, colon: bool) {
        let loc = node.location();
        let begin = loc.start() as usize;
        let mut end = loc.end() as usize;
        // A label's `sym` ends before the `:`.
        if node
            .closing_loc()
            .is_some_and(|c| c.as_slice().ends_with(b":"))
        {
            end -= 1;
        }
        let mut source = vec![];
        self.file.source.buffer_bytes(begin, end, &mut source);
        if !quoted(&source) {
            return;
        }
        let message = match self.style {
            EnforcedStyle::SingleQuotes => MSG_SINGLE,
            EnforcedStyle::DoubleQuotes => MSG_DOUBLE,
        };
        // `wrong_quotes?`: the whole source for a hash key, else without `:`.
        let checked = if hash_key { &source[..] } else { &source[1..] };
        if !(wrong_quotes(checked, self.style) || self.invalid_double_quotes(&source)) {
            return;
        }
        // `autocorrect`.
        let mut replacement = vec![];
        if hash_key && colon {
            // Strip quotes.
            replacement.extend(self.correct_quotes(&source[1..source.len() - 1]));
        } else {
            // Strip the leading `:` and quotes.
            replacement.push(b':');
            replacement.extend(self.correct_quotes(&source[2..source.len() - 1]));
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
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

    /// `invalid_double_quotes?`:
    /// `!/" | (?<!\\)\\[aAbcdefkMnprsStuUxzZ0-7] | \#[@{$]/x.match?(source)`.
    fn invalid_double_quotes(&self, s: &[u8]) -> bool {
        if self.style != EnforcedStyle::DoubleQuotes {
            return false;
        }
        !s.iter().enumerate().any(|(i, &b)| {
            let next = s.get(i + 1).copied();
            b == b'"'
                || (b == b'\\'
                    && (i == 0 || s[i - 1] != b'\\')
                    && next.is_some_and(|n| b"aAbcdefkMnprsStuUxzZ01234567".contains(&n)))
                || (b == b'#' && matches!(next, Some(b'@' | b'{' | b'$')))
        })
    }

    /// `correct_quotes`.
    fn correct_quotes(&self, s: &[u8]) -> Vec<u8> {
        match self.style {
            // to_string_literal(str).gsub('\\\\', '\\').gsub('\"', '"')
            EnforcedStyle::SingleQuotes => replace(
                &replace(&to_string_literal(s, self.enc), b"\\\\", b"\\"),
                b"\\\"",
                b"\"",
            ),
            // str.gsub("\\'", "'").inspect.gsub('\\\\', '\\')
            EnforcedStyle::DoubleQuotes => replace(
                &inspect(&replace(s, b"\\'", b"'"), self.enc),
                b"\\\\",
                b"\\",
            ),
        }
    }
}

/// `quoted?`: `/\A:?(['"]).*?\1\z/m`.
fn quoted(s: &[u8]) -> bool {
    let body = s.strip_prefix(b":").unwrap_or(s);
    body.len() >= 2 && matches!(body[0], b'\'' | b'"') && body.last() == Some(&body[0])
}

/// `String#gsub` with a plain pattern and replacement.
fn replace(s: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        if s[i..].starts_with(from) {
            out.extend_from_slice(to);
            i += from.len();
        } else {
            out.push(s[i]);
            i += 1;
        }
    }
    out
}

impl Checker<'_, '_> {
    /// The `Pair` the old walk set on entering `node`.
    fn pair_of(&self, node: &AssocNode<'_>) -> Pair {
        let src = &self.file.source.raw;
        let (key, value) = (node.key(), node.value());
        let implicit = value.as_implicit_node().is_some();
        let key_sym = key
            .as_symbol_node()
            .filter(|k| !implicit && parser_sym(src, k))
            .map(|k| k.unescaped().to_vec());
        Pair {
            key: range(&key.location()),
            value: range(&value.location()),
            key_sym,
            colon: node.operator_loc().is_none(),
            implicit,
        }
    }

    fn on_symbol(&mut self, node: &SymbolNode<'_>) {
        if !parser_sym(&self.file.source.raw, node) {
            return;
        }
        let r = range(&node.location());
        let (hash_key, colon) = match &self.pair {
            Some(p) if p.key == r => {
                if p.implicit {
                    return;
                }
                (true, p.colon)
            }
            Some(p) if p.value == r => (p.key_sym.as_deref() == Some(node.unescaped()), p.colon),
            _ => (false, false),
        };
        self.on_sym(node, hash_key, colon);
    }
}
