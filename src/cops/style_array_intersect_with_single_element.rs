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
//!   (the block is not run then).

use super::style_string_hash_keys::symbol;
use super::style_string_literals::ValueEncoding;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArrayNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/ArrayIntersectWithSingleElement";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&ArrayIntersectWithSingleElement),
    notes: "Reproduces upstream quirks: `&.intersect?` is never reported (the \
            pattern says `send`); `[*]` (a forwarded rest argument) counts as a single \
            element; a `%I` word with interpolation (a `dsym`, no `value`) raises \
            `NoMethodError` in the corrector block, reported as upstream's cop error \
            with no offense.",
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
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity`, `AutoCorrect` and `Safe` (the JSON
        // `correction.safe`) are applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            source: file.source,
            enc: ValueEncoding::of(file.source),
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
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// What the correction puts in place of the array.
enum Replacement {
    Text(Vec<u8>),
    /// `element.value` on a `dsym`.
    NoMethod,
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
            Replacement::NoMethod if !self.file.enabled_lines(COP_NAME, begin, end) => {
                // `:disabled`: the corrector block, which raises, is not run.
                self.push(begin, end, Some(vec![]));
                return;
            }
            Replacement::NoMethod => {
                let (line, column) = self
                    .source
                    .line_index()
                    .line_col(call.location().start() as usize);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "NoMethodError".into(),
                    message: "undefined method `value' for an instance of RuboCop::AST::Node"
                        .into(),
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
        self.push(begin, end, Some(edits));
    }

    fn push(&mut self, begin: usize, end: usize, edits: Option<Vec<Edit>>) {
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.into(),
            begin,
            end,
            edits,
        ));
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
            let name = self.value_bytes(sym.unescaped(), Some(sym.content_loc()));
            return Replacement::Text(self.symbol_inspect(&name).into_bytes());
        }
        if let Some(s) = element.as_string_node() {
            let value = self.value_bytes(s.unescaped(), Some(s.content_loc()));
            return Replacement::Text(self.inspect(&value).into_bytes());
        }
        if let Some(d) = element.as_interpolated_string_node() {
            // `DstrNode#value`: each child's `value` if it has one (`str`),
            // else its source.
            let mut value = vec![];
            for part in d.parts().iter() {
                if let Some(s) = part.as_string_node() {
                    value.extend(self.value_bytes(s.unescaped(), Some(s.content_loc())));
                } else if let Some(v) = part.as_embedded_variable_node() {
                    // Parser's child is the variable itself (`@x`, not `#@x`).
                    let (b, e) = range(&v.variable().location());
                    value.extend(self.buffer_text(b, e));
                } else {
                    let (b, e) = range(&part.location());
                    value.extend(self.buffer_text(b, e));
                }
            }
            return Replacement::Text(self.inspect(&value).into_bytes());
        }
        Replacement::NoMethod
    }

    /// `Range#source` as upstream's buffer holds it.
    fn buffer_text(&self, begin: usize, end: usize) -> Vec<u8> {
        let mut out = vec![];
        self.source.buffer_bytes(begin, end, &mut out);
        out
    }

    /// A `str`/`sym` value as upstream's Ruby string holds it: re-encoded to
    /// UTF-8 for a source in another encoding (bytes as they are for UTF-8
    /// and binary sources).
    fn value_bytes(&self, value: &[u8], content: Option<ruby_prism::Location<'_>>) -> Vec<u8> {
        if let ValueEncoding::Transcoded(source) = self.enc
            && !value.is_ascii()
        {
            if let Some(c) = content {
                let (cb, ce) = range(&c);
                if &self.source.raw[cb..ce] == value {
                    return source.text(cb, ce).into_owned().into_bytes();
                }
            }
            return source.decode_bytes(value).into_owned().into_bytes();
        }
        value.to_vec()
    }

    /// `String#inspect`. In a binary source every value is ASCII-8BIT,
    /// `\u` escapes included (Parser's `str`/`sym` values keep the source
    /// encoding).
    fn inspect(&self, value: &[u8]) -> String {
        if self.binary() {
            symbol::binary_inspect(value)
        } else {
            symbol::utf8_inspect(value, symbol::utf8_external())
        }
    }

    /// `Symbol#inspect`.
    fn symbol_inspect(&self, name: &[u8]) -> String {
        if symbol::symname(name, self.binary()) {
            format!(":{}", String::from_utf8_lossy(name))
        } else {
            format!(":{}", self.inspect(name))
        }
    }

    fn binary(&self) -> bool {
        matches!(self.enc, ValueEncoding::Binary)
    }
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}
