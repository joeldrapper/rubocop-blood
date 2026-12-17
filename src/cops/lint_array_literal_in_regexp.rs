//! `Lint/ArrayLiteralInRegexp`, matched on Prism's AST.
//!
//! Upstream (`Interpolation#on_regexp`, i.e. `on_dstr`) looks at every
//! `begin` child of a `regexp` and flags the interpolation when its last
//! statement is an `array` (the `dstr`/`xstr`/`dsym` callbacks never pass
//! the `begin_node.parent.regexp_type?` check).
//!
//! Parser-vs-Prism mapping:
//!
//! * `regexp` = InterpolatedRegularExpressionNode and
//!   InterpolatedMatchLastLineNode (Parser wraps the latter's regexp in
//!   `match_current_line`); a `begin` child is an EmbeddedStatementsNode
//!   part, and its last child the last statement of its body.
//! * `LITERAL_TYPES` (`str sym int float true false nil`): a StringNode is a
//!   `str` unless its content spans physical lines (not counting line
//!   continuations), it is an empty `%q()`/`%()`, or it is a heredoc with
//!   more than one body line (all `dstr`); `__FILE__` is a `str` holding the
//!   file path. A SymbolNode is a `sym` unless it is empty or a quoted one
//!   spanning lines (`dsym`); `%i`/`%I` elements are always `sym`s.
//!   `__LINE__` is an `int`. Everything else (interpolated literals,
//!   rationals, imaginaries, splats, ...) is not a literal.
//!
//! `array_values` takes `value` (`String`, `Symbol`, `Integer`, `Float`) or,
//! for `true`/`false`/`nil`, the source; `to_s.length` counts characters
//! (each invalid byte of a broken UTF-8 string is one, a binary string's
//! bytes are each one); `Regexp.escape` (`rb_reg_quote`) only ever escapes
//! ASCII characters, so escaping the bytes reproduces it for UTF-8, broken
//! and binary strings alike. A value's encoding ([`Enc`]) follows Parser's
//! (see `enc_of`); joining values whose encodings clash raises, which is
//! reported as the cop error upstream's `join` causes.

use super::style_string_literals::{ValueEncoding, line_chunks};
use crate::config::{Config, CopConfig};
use crate::corrector::{Corrector, RubyEncoding};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    ArrayNode, EmbeddedStatementsNode, InterpolatedMatchLastLineNode,
    InterpolatedRegularExpressionNode, Location, Node, NodeList, StringNode, SymbolNode, Visit,
};

pub const COP_NAME: &str = "Lint/ArrayLiteralInRegexp";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArrayLiteralInRegexp),
    notes: "0 diffs: copdiff (spec corpus 28, default/src repos), --only difftest \
            (5 repos x2 configs, rubocop spec suite 29), -a/-A difftests (repos and \
            minicorpus, 18 corrected under -A). Edge cases at 2.7, 3.3 \
            (whitequark and prism) and 3.4: CRLF, BOM, ISO-8859-1, Shift_JIS, binary with \
            raw/escaped high bytes, invalid bytes, heredocs, __END__, &., it/numblocks, \
            match_current_line, directives, comments; stdout, stderr, exit status and file \
            bytes. A binary file mixing a UTF-8 (forced by \\u) replacement with other \
            non-ASCII binary text aborts -A with Encoding::CompatibilityError (exit 2, \
            earlier passes written), via the corrector's encoding tag. No options.",
};

const MSG_CHARACTER_CLASS: &str =
    "Use a character class instead of interpolating an array in a regexp.";
const MSG_ALTERNATION: &str = "Use alternation instead of interpolating an array in a regexp.";
const MSG_UNKNOWN: &str =
    "Use alternation or a character class instead of interpolating an array in a regexp.";

pub struct ArrayLiteralInRegexp;

struct Configured;

impl super::NativeCop for ArrayLiteralInRegexp {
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
        let mut checker = Checker {
            file,
            src: &file.source.raw,
            enc: ValueEncoding::of(file.source),
            whitequark: file.config.parser_engine() == "parser_whitequark",
            error: None,
            offenses: vec![],
        };
        checker.visit(&file.parse.node());
        checker.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    enc: ValueEncoding<'a>,
    /// `ParserEngine: parser_whitequark` (Parser builds the values).
    whitequark: bool,
    /// The message of the exception the current callback raised.
    error: Option<String>,
    offenses: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl Checker<'_, '_> {
    /// `Interpolation#on_node_with_interpolations` for a `regexp`.
    /// An exception ends the callback, so the regexp's later
    /// interpolations go unchecked.
    fn on_regexp(&mut self, regexp: &Location<'_>, parts: &NodeList<'_>) {
        for part in parts.iter() {
            if let Some(emb) = part.as_embedded_statements_node()
                && self.on_interpolation(&emb).is_err()
            {
                let (b, _) = range(regexp);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(super::util::line0(self.file.source, b) as u64 + 1),
                    column: Some(super::util::column(self.file.source, b) as u64),
                    class: "Encoding::CompatibilityError".into(),
                    message: self.error.take().unwrap_or_default(),
                });
                return;
            }
        }
    }

    /// `on_interpolation`.
    /// `Err` where upstream's `join` raises `Encoding::CompatibilityError`
    /// (the message is left in `self.error`).
    fn on_interpolation(&mut self, emb: &EmbeddedStatementsNode<'_>) -> Result<(), ()> {
        let Some(final_node) = emb.statements().and_then(|s| s.body().iter().last()) else {
            return Ok(());
        };
        let Some(array) = final_node.as_array_node() else {
            return Ok(());
        };
        let (begin, end) = range(&emb.location());
        // `array_of_literal_values?` and `array_values` in one pass.
        let values: Option<Vec<(Vec<u8>, Enc)>> = array
            .elements()
            .iter()
            .map(|e| self.literal_value(&e, &array))
            .collect();
        let Some(values) = values else {
            // `register_array_of_nonliteral_values`
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Warning,
                message: MSG_UNKNOWN.to_string(),
                begin,
                end,
                ..Default::default()
            });
            return Ok(());
        };
        // `register_array_of_literal_values`
        if let Some(message) = incompatible(&values) {
            self.error = Some(message);
            return Err(());
        }
        // The replacement's encoding: the joined values' (the first
        // non-ASCII value's), which the ASCII-only `[`/`(?:` around them
        // keep.
        let encoding = values
            .iter()
            .find(|(v, _)| !v.is_ascii())
            .map(|(_, enc)| match enc {
                Enc::Utf8 => RubyEncoding::Utf8,
                Enc::Binary => RubyEncoding::Binary,
            });
        let escaped = values.iter().map(|(v, _)| regexp_escape(v));
        let (message, replacement) = if values.iter().all(|(v, enc)| length(v, *enc) == 1) {
            // `character_class_for`
            let mut s = b"[".to_vec();
            escaped.for_each(|v| s.extend(v));
            s.push(b']');
            (MSG_CHARACTER_CLASS, s)
        } else {
            // `alternation_for`
            let mut s = b"(?:".to_vec();
            for (i, v) in escaped.enumerate() {
                if i > 0 {
                    s.push(b'|');
                }
                s.extend(v);
            }
            s.push(b')');
            (MSG_ALTERNATION, s)
        };
        // `corrector.replace(begin_node, replacement)`, tagged with its
        // encoding where it has non-ASCII text: in a binary file, a UTF-8
        // one makes upstream's `TreeRewriter#process` raise next to other
        // non-ASCII binary text.
        let mut corrector = Corrector::new(self.src.len());
        let replaced = match encoding {
            Some(enc) => corrector.replace_encoded(begin, end, replacement, enc),
            None => corrector.replace(begin, end, replacement),
        };
        debug_assert!(replaced.is_ok());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        });
        Ok(())
    }

    /// `value.to_s` of an element whose type is in `LITERAL_TYPES` (`value`
    /// for `str`/`sym`/`int`/`float`, the source for `true`/`false`/`nil`),
    /// `None` for any other element.
    fn literal_value(&self, node: &Node<'_>, array: &ArrayNode<'_>) -> Option<(Vec<u8>, Enc)> {
        match node {
            Node::StringNode { .. } => {
                let s = node.as_string_node().unwrap();
                self.string_is_str(&s).then(|| {
                    let enc = self.enc_of(s.is_forced_utf8_encoding());
                    (self.value(node, s.unescaped(), array), enc)
                })
            }
            Node::SourceFileNode { .. } => {
                let path = self.file.path.to_string_lossy().into_owned().into_bytes();
                Some((path, Enc::Utf8))
            }
            Node::SymbolNode { .. } => {
                let s = node.as_symbol_node().unwrap();
                if !self.symbol_is_sym(&s) {
                    return None;
                }
                let enc = self.enc_of(s.is_forced_utf8_encoding());
                Some((self.value(node, s.unescaped(), array), enc))
            }
            Node::IntegerNode { .. } => {
                let value = node.as_integer_node().unwrap().value();
                let (negative, digits) = value.to_u32_digits();
                Some((int_to_s(negative, digits).into_bytes(), Enc::Utf8))
            }
            Node::SourceLineNode { .. } => {
                let (b, _) = range(&node.location());
                let line = super::util::line0(self.file.source, b) + 1;
                Some((line.to_string().into_bytes(), Enc::Utf8))
            }
            Node::FloatNode { .. } => {
                let value = node.as_float_node().unwrap().value();
                let text = crate::config::value::ruby_float_to_s(value);
                Some((text.into_bytes(), Enc::Utf8))
            }
            // parser_whitequark lexes `- 1`/`+ 1.5` (a sign, then
            // whitespace, before a numeric literal) as one `int`/`float`
            // (`fold_signed_numeric`); Prism keeps a `-@`/`+@` call.
            Node::CallNode { .. } if self.whitequark => {
                let call = node.as_call_node().unwrap();
                let num = super::util::signed_numeric(&call)?;
                let minus = call.name().as_slice() == b"-@";
                if let Some(i) = num.as_integer_node() {
                    let value = i.value();
                    let (negative, digits) = value.to_u32_digits();
                    let zero = digits.iter().all(|&d| d == 0);
                    let negative = if minus && !zero { !negative } else { negative };
                    Some((int_to_s(negative, digits).into_bytes(), Enc::Utf8))
                } else if let Some(f) = num.as_float_node() {
                    let value = if minus { -f.value() } else { f.value() };
                    let text = crate::config::value::ruby_float_to_s(value);
                    Some((text.into_bytes(), Enc::Utf8))
                } else {
                    None
                }
            }
            Node::TrueNode { .. } => Some((b"true".to_vec(), Enc::Utf8)),
            Node::FalseNode { .. } => Some((b"false".to_vec(), Enc::Utf8)),
            Node::NilNode { .. } => Some((b"nil".to_vec(), Enc::Utf8)),
            _ => None,
        }
    }

    /// Whether a `StringNode` is a Parser `str` (not a `dstr`).
    fn string_is_str(&self, s: &StringNode<'_>) -> bool {
        let Some(open) = s.opening_loc() else {
            // A `%w`/`%W` element, even one continued over lines.
            return true;
        };
        let open = open.as_slice();
        let (cb, ce) = range(&s.content_loc());
        if open.starts_with(b"<<") {
            return self.src[cb..ce].iter().filter(|&&b| b == b'\n').count() == 1;
        }
        if open == b"?" {
            return true;
        }
        let interpolating = !(open == b"'" || open.starts_with(b"%q"));
        if line_chunks(self.src, cb, ce, interpolating).len() > 1 {
            return false;
        }
        !(open.starts_with(b"%") && s.unescaped().is_empty())
    }

    /// Whether a `SymbolNode` is a Parser `sym` (not a `dsym`).
    fn symbol_is_sym(&self, s: &SymbolNode<'_>) -> bool {
        let Some(open) = s.opening_loc() else {
            // A `%i`/`%I` element, even one continued over lines.
            return true;
        };
        if s.unescaped().is_empty() {
            return false;
        }
        let interpolating = open.as_slice().ends_with(b"\"");
        let (vb, ve) = range(&s.content_loc());
        line_chunks(self.src, vb, ve, interpolating).len() == 1
    }

    /// A `str`/`sym` value as upstream's Ruby string holds it: Prism's
    /// value, except in a transcoded source, where Parser lexes the source
    /// re-encoded to UTF-8: literal characters arrive as UTF-8 while escapes
    /// (`\xE9`, `\u00e9`, `\n`) keep the bytes they denote (a string with
    /// an escaped non-ASCII byte is broken UTF-8). The literal's transcoded
    /// source is parsed again to get that value.
    fn value(&self, node: &Node<'_>, value: &[u8], array: &ArrayNode<'_>) -> Vec<u8> {
        let ValueEncoding::Transcoded(source) = self.enc else {
            return value.to_vec();
        };
        if value.is_ascii() {
            return value.to_vec();
        }
        self.transcoded_value(source, node, array)
            .unwrap_or_else(|| String::from_utf8_lossy(value).into_owned().into_bytes())
    }

    /// The value of `node` (a `StringNode` or `SymbolNode` element of
    /// `array`) parsed from its transcoded source: alone, inside its
    /// `%w`/`%i` array's delimiters, or as a heredoc with its body.
    fn transcoded_value(
        &self,
        source: &crate::source::SourceFile,
        node: &Node<'_>,
        array: &ArrayNode<'_>,
    ) -> Option<Vec<u8>> {
        let text = |loc: &Location<'_>| {
            let (b, e) = range(loc);
            source.text(b, e).into_owned()
        };
        let (opening, closing) = match node {
            Node::StringNode { .. } => {
                let s = node.as_string_node().unwrap();
                (s.opening_loc(), s.closing_loc())
            }
            _ => {
                let s = node.as_symbol_node().unwrap();
                (s.opening_loc(), s.closing_loc())
            }
        };
        let literal = match opening {
            // A `%w`/`%W`/`%i`/`%I` element.
            None => format!(
                "{}{}{}",
                text(&array.opening_loc()?),
                text(&node.location()),
                text(&array.closing_loc()?)
            ),
            Some(open) if open.as_slice().starts_with(b"<<") => {
                let s = node.as_string_node()?;
                format!(
                    "{}\n{}{}",
                    text(&open),
                    text(&s.content_loc()),
                    text(&closing?)
                )
            }
            Some(_) => text(&node.location()),
        };
        let result = ruby_prism::parse(literal.as_bytes());
        let mut body = result.node().as_program_node()?.statements().body().iter();
        let first = body.next()?;
        if body.next().is_some() {
            return None;
        }
        let element = match first.as_array_node() {
            Some(a) => {
                let mut elements = a.elements().iter();
                let e = elements.next()?;
                if elements.next().is_some() {
                    return None;
                }
                e
            }
            None => first,
        };
        if let Some(s) = element.as_string_node() {
            Some(s.unescaped().to_vec())
        } else {
            element.as_symbol_node().map(|s| s.unescaped().to_vec())
        }
    }

    /// The encoding of a `str`/`sym` value. Everything is UTF-8 but in a
    /// binary source, where values are ASCII-8BIT, except that Parser
    /// (not Prism's translation, `ParserEngine: parser_prism`) gives a
    /// literal with a non-ASCII `\u` escape (Prism's `forced_utf8` flag) a
    /// UTF-8 value.
    fn enc_of(&self, forced_utf8: bool) -> Enc {
        match self.enc {
            ValueEncoding::Binary if !(forced_utf8 && self.whitequark) => Enc::Binary,
            _ => Enc::Utf8,
        }
    }
}

/// A value's Ruby encoding, as far as `length` and `join` tell them apart.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Enc {
    Utf8,
    Binary,
}

impl Enc {
    fn name(self) -> &'static str {
        match self {
            Enc::Utf8 => "UTF-8",
            Enc::Binary => "ASCII-8BIT",
        }
    }
}

/// `String#length`: characters, each invalid byte counting as one; bytes
/// for an ASCII-8BIT value.
fn length(value: &[u8], enc: Enc) -> usize {
    match enc {
        Enc::Binary => value.len(),
        Enc::Utf8 => value
            .utf8_chunks()
            .map(|c| c.valid().chars().count() + c.invalid().len())
            .sum(),
    }
}

/// The message of the `Encoding::CompatibilityError` `Array#join` raises
/// on the escaped values: the first non-ASCII value sets the result's
/// encoding, and a later non-ASCII one in another encoding cannot be
/// appended (ASCII-only strings always can).
fn incompatible(values: &[(Vec<u8>, Enc)]) -> Option<String> {
    let mut result: Option<Enc> = None;
    for (v, enc) in values {
        if v.is_ascii() {
            continue;
        }
        match result {
            None => result = Some(*enc),
            Some(r) if r != *enc => {
                return Some(format!(
                    "incompatible character encodings: {} and {}",
                    r.name(),
                    enc.name()
                ));
            }
            Some(_) => {}
        }
    }
    None
}

/// `Regexp.escape` (`rb_reg_quote`), byte by byte: only ASCII characters
/// are escaped, so multibyte characters and invalid bytes pass through.
fn regexp_escape(value: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(value.len());
    for &b in value {
        match b {
            b'[' | b']' | b'{' | b'}' | b'(' | b')' | b'|' | b'-' | b'*' | b'.' | b'\\' | b'?'
            | b'+' | b'^' | b'$' | b'#' | b' ' => {
                out.push(b'\\');
                out.push(b);
            }
            b'\t' => out.extend_from_slice(b"\\t"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            0x0c => out.extend_from_slice(b"\\f"),
            0x0b => out.extend_from_slice(b"\\v"),
            _ => out.push(b),
        }
    }
    out
}

/// `Integer#to_s` of a Prism integer (sign and little-endian `u32` digits).
fn int_to_s(negative: bool, digits: &[u32]) -> String {
    let mut d: Vec<u32> = digits.to_vec();
    while d.last() == Some(&0) {
        d.pop();
    }
    if d.is_empty() {
        return "0".to_string();
    }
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
    if negative {
        s.push('-');
    }
    s.push_str(&chunks.pop().unwrap().to_string());
    for c in chunks.iter().rev() {
        s.push_str(&format!("{c:09}"));
    }
    s
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.on_regexp(&node.location(), &node.parts());
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.on_regexp(&node.location(), &node.parts());
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_as_regexp_escape() {
        assert_eq!(
            regexp_escape(b"a b\t\n\r\x0c\x0b-#.$^|/\0"),
            b"a\\ b\\t\\n\\r\\f\\v\\-\\#\\.\\$\\^\\|/\0"
        );
        assert_eq!(
            regexp_escape("é[\u{1F427}]".as_bytes()),
            "é\\[\u{1F427}\\]".as_bytes()
        );
        assert_eq!(regexp_escape(b"\xff("), b"\xff\\(");
    }

    #[test]
    fn integers_print_in_decimal() {
        assert_eq!(int_to_s(true, &[16]), "-16");
        assert_eq!(int_to_s(false, &[0, 1]), "4294967296");
    }
}
