//! `Style/ArrayIntersectWithSingleElement`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` (aliased `on_csend`) on every
//! `intersect?` call matching `(send _ _ $(array $_))`:
//!
//! * The pattern says `send`, so a `csend` (`a&.intersect?([x])`) never
//!   matches despite the alias. Any receiver, none included.
//! * Exactly one Parser argument (a `&blk`, Prism's `BlockArgumentNode`,
//!   counts), an array literal (not parenthesized: `(([x]))` is a `begin`)
//!   with exactly one element, which is not a `splat`. A bare `*` in a
//!   forwarding method is Parser's `forwarded_restarg`, so `[*]` matches.
//! * The offense runs from the selector to the end of the `send` (without
//!   a literal block, which Parser wraps around it).
//! * The correction replaces the selector with `include?` and the array
//!   with the element's source, or, for a percent literal, with
//!   `element.value.inspect`: `String#inspect` of a `%w`/`%W` word (a `dstr`
//!   value joins its `str` values with the other parts' sources: `#{x}`,
//!   `@x`), `Symbol#inspect` of a `%i` word. A `%I` word with interpolation
//!   is a `dsym`, a plain node with no `value`: the corrector block raises
//!   `NoMethodError` (reported as upstream's cop error at the `send`, and no
//!   offense is added), unless a directive disables the offense's lines
//!   (the block is not run then). Likewise `DstrNode#value`'s `join`
//!   raises `Encoding::CompatibilityError` on a binary source's word whose
//!   parts mix a `\u` escape's UTF-8 with other non-ASCII bytes
//!   (`%W[\u{e9}#{x}\xE9]`) under the Parser gem.
//! * A value's bytes and encoding are Parser's: in a source in another
//!   encoding than UTF-8 (Parser lexes the buffer re-encoded to UTF-8),
//!   literal characters come out transcoded while escape bytes (`\xE9`,
//!   `\351`, `\M-a`, and a `\u` escape's UTF-8 bytes) stay as they are in
//!   a UTF-8 string. In a binary source a value is ASCII-8BIT, except that
//!   the Parser gem (not the Prism engine) makes one with a `\u` escape
//!   UTF-8.

use super::style_string_hash_keys::symbol;
use super::style_string_literals::ValueEncoding;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArrayNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/ArrayIntersectWithSingleElement";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArrayIntersectWithSingleElement),
    notes: "Verified 0 diffs: spec corpus, 5 default repos, TargetRubyVersion 2.7/3.0/3.4 \
            and Prism 3.3 variants, -a/-A acdiff (spec, rails, mastodon, sinatra, edge files: \
            CRLF, BOM, multibyte, ISO-8859-1/binary, tabs, heredocs, comments, `&.`, \
            numbered/it blocks, `[*]`, `%w`/`%i`/`%I`, nested clobbering); upstream has no \
            Ruby-version gate, never reports `&.`, raises on an interpolated `%I` word.",
};

const MSG: &str = "Use `include?(element)` instead of `intersect?([element])`.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct ArrayIntersectWithSingleElement;

impl super::NativeCop for ArrayIntersectWithSingleElement {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity`, `AutoCorrect` and `Safe` (the JSON
        // `correction.safe`) are applied by the runner.
        Ok(Box::new(Configured {
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// Upstream parses with the Parser gem (not Prism's translation).
    whitequark: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            source: file.source,
            enc: ValueEncoding::of(file.source),
            whitequark: self.whitequark,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    source: &'a SourceFile,
    enc: ValueEncoding<'a>,
    whitequark: bool,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// A `str`/`sym` value as upstream's Ruby string holds it.
struct Value {
    bytes: Vec<u8>,
    /// ASCII-8BIT (else UTF-8).
    binary: bool,
}

/// What the correction puts in place of the array.
enum Replacement {
    Text(Vec<u8>),
    /// The corrector block raises this (class, message).
    Raise(&'static str, String),
}

impl Checker<'_, '_> {
    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"intersect?" || call.is_safe_navigation() {
            return;
        }
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let Some(array) = args.iter().next().unwrap().as_array_node() else {
            return;
        };
        let elements = array.elements();
        if elements.len() != 1 {
            return;
        }
        let element = elements.iter().next().unwrap();
        if element
            .as_splat_node()
            .is_some_and(|s| s.expression().is_some())
        {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        let begin = selector.start() as usize;
        let (_, end) = super::util::send_range(call);

        let (ab, ae) = (
            array.location().start() as usize,
            array.location().end() as usize,
        );
        let replacement = match self.replacement(&array, &element) {
            Replacement::Text(t) => t,
            Replacement::Raise(..) if !self.file.enabled_lines(COP_NAME, begin, end) => {
                // `:disabled`: the corrector block, which raises, is not run.
                self.push(call, begin, end, Some(vec![]));
                return;
            }
            Replacement::Raise(class, message) => {
                let (line, column) = self
                    .source
                    .line_index()
                    .line_col(call.location().start() as usize);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: class.into(),
                    message,
                });
                return;
            }
        };
        let edits = vec![
            Edit {
                begin,
                end: selector.end() as usize,
                replacement: b"include?".to_vec(),
                replacement_json: None,
            },
            Edit {
                begin: ab,
                end: ae,
                replacement,
                replacement_json: None,
            },
        ];
        self.push(call, begin, end, Some(edits));
    }

    fn push(&mut self, call: &CallNode<'_>, begin: usize, end: usize, edits: Option<Vec<Edit>>) {
        let mut offense = super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.into(),
            begin,
            end,
            edits,
        );
        // A `ClobberingError` from this correction (a nested
        // `intersect?([x.intersect?([y])])`) is reported at the visited
        // `send`, not at the selector the offense starts at.
        offense.visited_at = Some(call.location().start() as usize);
        self.offenses.push(offense);
    }

    /// `array.percent_literal? ? element.value.inspect : element.source`.
    fn replacement(&self, array: &ArrayNode<'_>, element: &Node<'_>) -> Replacement {
        let percent = array
            .opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"%"));
        if !percent {
            let (b, e) = range(&element.location());
            return Replacement::Text(self.buffer_text(b, e));
        }
        if let Some(sym) = element.as_symbol_node() {
            let name = self.value(
                sym.unescaped(),
                sym.is_forced_utf8_encoding(),
                sym.content_loc(),
                (array, element, 0),
            );
            return Replacement::Text(self.symbol_inspect(&name).into_bytes());
        }
        if let Some(s) = element.as_string_node() {
            let value = self.value(
                s.unescaped(),
                s.is_forced_utf8_encoding(),
                s.content_loc(),
                (array, element, 0),
            );
            return Replacement::Text(inspect(&value).into_bytes());
        }
        if let Some(d) = element.as_interpolated_string_node() {
            // `DstrNode#value`: each child's `value` if it has one (`str`),
            // else its source (in the buffer's encoding), `join`ed.
            let mut value: Option<Value> = None;
            let mut index = 0;
            for part in d.parts().iter() {
                let v = if let Some(s) = part.as_string_node() {
                    index += 1;
                    self.value(
                        s.unescaped(),
                        s.is_forced_utf8_encoding(),
                        s.content_loc(),
                        (array, element, index - 1),
                    )
                } else {
                    // Parser's child is the variable itself (`@x`, not `#@x`).
                    let loc = match part.as_embedded_variable_node() {
                        Some(v) => v.variable().location(),
                        None => part.location(),
                    };
                    let (b, e) = range(&loc);
                    Value {
                        bytes: self.buffer_text(b, e),
                        binary: self.binary(),
                    }
                };
                value = Some(match value {
                    None => v,
                    Some(acc) => match join(acc, v) {
                        Ok(joined) => joined,
                        Err(message) => {
                            return Replacement::Raise("Encoding::CompatibilityError", message);
                        }
                    },
                });
            }
            let value = value.unwrap_or(Value {
                bytes: vec![],
                binary: self.binary(),
            });
            return Replacement::Text(inspect(&value).into_bytes());
        }
        // `element.value` on a `dsym`.
        Replacement::Raise(
            "NoMethodError",
            "undefined method `value' for an instance of RuboCop::AST::Node".into(),
        )
    }

    /// `Range#source` as upstream's buffer holds it.
    fn buffer_text(&self, begin: usize, end: usize) -> Vec<u8> {
        let mut out = vec![];
        self.source.buffer_bytes(begin, end, &mut out);
        out
    }

    /// A `str`/`sym` value (Prism's `unescaped`, from `content`) as
    /// upstream's Ruby string holds it. `word` is the array, its element
    /// and which of the element's `str` parts this is (0 for a plain word).
    fn value(
        &self,
        unescaped: &[u8],
        forced_utf8: bool,
        content: ruby_prism::Location<'_>,
        word: (&ArrayNode<'_>, &Node<'_>, usize),
    ) -> Value {
        let bytes = unescaped.to_vec();
        if unescaped.is_ascii() {
            let binary = self.binary();
            return Value { bytes, binary };
        }
        let source = match self.enc {
            ValueEncoding::Utf8 => {
                return Value {
                    bytes,
                    binary: false,
                };
            }
            ValueEncoding::Binary => {
                // The Parser gem's `\u` escape appends a UTF-8 string to
                // the (so far ASCII-only) binary buffer.
                let binary = !(self.whitequark && forced_utf8);
                return Value { bytes, binary };
            }
            ValueEncoding::Transcoded(source) => source,
        };
        let (cb, ce) = range(&content);
        let raw = &self.source.raw[cb..ce];
        let bytes = if raw == unescaped {
            // No escapes: the characters, transcoded.
            source.text(cb, ce).into_owned().into_bytes()
        } else if forced_utf8 || raw.is_ascii() {
            // Every non-ASCII byte is an escape's (Ruby allows a `\u`
            // escape only beside ASCII characters here).
            bytes
        } else {
            let (array, element, index) = word;
            self.reparse(source, array, element, index)
                .unwrap_or_else(|| source.decode_bytes(unescaped).into_owned().into_bytes())
        };
        Value {
            bytes,
            binary: false,
        }
    }

    /// The value of a word's `index`th `str` part with both literal
    /// non-ASCII characters and byte escapes (`%W[é\xE9]` in ISO-8859-1):
    /// Parser unescapes the word's UTF-8 buffer text, as Prism does when it
    /// parses (as UTF-8) the whole word, each interpolation emptied to
    /// `#{}`, in the array's delimiters. A part alone would not do: nested
    /// delimiters pair up across the word (`%W[[#{x}]é\xE9]`).
    fn reparse(
        &self,
        source: &SourceFile,
        array: &ArrayNode<'_>,
        element: &Node<'_>,
        index: usize,
    ) -> Option<Vec<u8>> {
        let text = |loc: ruby_prism::Location<'_>| {
            let (b, e) = range(&loc);
            source.text(b, e).into_owned().into_bytes()
        };
        let mut src = array.opening_loc()?.as_slice().to_vec();
        if let Some(d) = element.as_interpolated_string_node() {
            for part in d.parts().iter() {
                match part.as_string_node() {
                    Some(s) => src.extend(text(s.content_loc())),
                    None => src.extend_from_slice(b"#{}"),
                }
            }
        } else if let Some(s) = element.as_string_node() {
            src.extend(text(s.content_loc()));
        } else {
            src.extend(text(element.as_symbol_node()?.content_loc()));
        }
        src.extend_from_slice(array.closing_loc()?.as_slice());
        let result = ruby_prism::parse(&src);
        if result.errors().next().is_some() {
            return None;
        }
        let program = result.node();
        let statements = program.as_program_node()?.statements();
        let node = statements.body().iter().next()?;
        let elements = node.as_array_node()?.elements();
        if elements.len() != 1 {
            return None;
        }
        let reparsed = elements.iter().next()?;
        if let Some(d) = reparsed.as_interpolated_string_node() {
            let mut strs = d.parts().iter().filter_map(|p| p.as_string_node());
            return strs.nth(index).map(|s| s.unescaped().to_vec());
        }
        if index != 0 {
            return None;
        }
        if let Some(s) = reparsed.as_string_node() {
            return Some(s.unescaped().to_vec());
        }
        reparsed.as_symbol_node().map(|s| s.unescaped().to_vec())
    }

    /// `Symbol#inspect`.
    fn symbol_inspect(&self, name: &Value) -> String {
        if symbol::symname(&name.bytes, name.binary) {
            format!(":{}", String::from_utf8_lossy(&name.bytes))
        } else {
            format!(":{}", inspect(name))
        }
    }

    fn binary(&self) -> bool {
        matches!(self.enc, ValueEncoding::Binary)
    }
}

/// `acc << v` as `Array#join` appends: the result keeps `acc`'s encoding
/// unless only `v` has non-ASCII bytes; both having them in different
/// encodings raises.
fn join(mut acc: Value, v: Value) -> Result<Value, String> {
    if acc.binary != v.binary && !v.bytes.is_ascii() {
        if !acc.bytes.is_ascii() {
            let name = |binary| if binary { "ASCII-8BIT" } else { "UTF-8" };
            return Err(format!(
                "incompatible character encodings: {} and {}",
                name(acc.binary),
                name(v.binary)
            ));
        }
        acc.binary = v.binary;
    }
    acc.bytes.extend(v.bytes);
    Ok(acc)
}

/// `String#inspect`.
fn inspect(value: &Value) -> String {
    if value.binary {
        symbol::binary_inspect(&value.bytes)
    } else {
        symbol::utf8_inspect(&value.bytes, symbol::utf8_external())
    }
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}
