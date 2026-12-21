//! `Style/SymbolArray`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `array`: a `[...]` array
//! whose elements are all `sym` nodes (`ArraySyntax#bracketed_array_of?`)
//! is reported under `EnforcedStyle: percent`, and a `%i`/`%I` array is
//! reported under `brackets`, or under either style when its contents
//! cannot be written as a percent array (`complex_content?`). In Prism
//! terms:
//!
//! * A `SymbolNode` is a `sym`, except that a quoted or `%s` symbol whose
//!   value is empty (`:""`, `%s()`) or whose content spans several physical
//!   lines (a `\`-newline continuation in `:"..."` does not split) is a
//!   `dsym` in Parser. An `InterpolatedSymbolNode` is a `dsym`; its
//!   `EmbeddedVariableNode` parts (`#@a`) are bare `ivar`/`gvar`/`cvar`
//!   children whose source has no `#`, while Prism's element location
//!   already starts at the `#` (upstream's `element_begin` adjustment).
//! * `PercentArray#invalid_percent_array_context?` asks for an array whose
//!   parent is a `send` (not `csend`) without `)` that has a literal block,
//!   among whose arguments the array is (`Array#include?`, structural
//!   equality): the arguments of such a `CallNode`, plus a receiver array
//!   that equals one of them.
//! * Parser values are UTF-8 (the buffer is re-encoded) or binary; a value
//!   in another source encoding comes from parsing the array's re-encoded
//!   source again.
//!
//! Both corrections are a single `corrector.replace(node, ...)`, so they
//! are plain edits. `--auto-gen-config` (`array_style_detected`) is not
//! supported by the runner at all.

use super::nodes::{Kind, NodeIndex};
use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use percent_array::{Part, StrEnc, ValueEnc, Word};
use ruby_prism::{ArrayNode, CallNode, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/SymbolArray";

const PERCENT_MSG: &str = "Use `%i` or `%I` for an array of symbols.";

/// `SymbolArray::DELIMITERS`.
const DELIMITERS: [&[u8]; 4] = [b"[", b"]", b"(", b")"];

/// `SymbolArray::SPECIAL_GVARS`.
const SPECIAL_GVARS: [&str; 33] = [
    "$!", "$\"", "$$", "$&", "$'", "$*", "$+", "$,", "$/", "$;", "$:", "$.", "$<", "$=", "$>",
    "$?", "$@", "$\\", "$_", "$`", "$~", "$0", "$-0", "$-F", "$-I", "$-K", "$-W", "$-a", "$-d",
    "$-i", "$-l", "$-p", "$-v",
];
const SPECIAL_GVARS_2: [&str; 1] = ["$-w"];

/// `SymbolArray::REDEFINABLE_OPERATORS`.
const REDEFINABLE_OPERATORS: [&str; 28] = [
    "|", "^", "&", "<=>", "==", "===", "=~", ">", ">=", "<", "<=", "<<", ">>", "+", "-", "*", "/",
    "%", "**", "~", "+@", "-@", "[]", "[]=", "`", "!", "!=", "!~",
];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SymbolArray),
    notes: "0 diffs: spec corpus (copdiff), 10 corpus variants (copdiff + difftest), -a/-A difftests on 10 corpus variants and the spec mini corpus; fixtures (offenses + -a/-A) for EnforcedStyle percent/brackets x MinSize 0/2/3, Preview (brackets), TargetRubyVersion 2.6/3.4, PreferredDelimiters %i/%I, default and 1-char pairs, bad configs (MinSize x/2.5, unknown style, bad/nil PreferredDelimiters); shapes: ambiguous block contexts (send/csend/receiver array), comments, disable directives, multi-line, CRLF, heredocs, _1/it, dsym/%I interpolation and #@ivar, escaped spaces/brackets, operator and gvar symbols, quotes, Latin-1, Shift_JIS, binary. Re-verified 12-05 on byte-capable messages (#181): `encoding: binary`/ascii-8bit edges whose brackets message quotes raw bytes (%i values, #{} and #@var sources, valid and invalid UTF-8, CRLF, multi-line), plus ISO-8859-1, Shift_JIS and UTF-8, percent/brackets x Parser (2.7) and Prism (3.4) paths, byte for byte in the default and json formatters and -a/-A: 0 diffs, including upstream's formatter crashes on such messages (progress `invalid byte sequence in UTF-8`, json `source sequence is illegal/malformed utf-8` or `partial character in source, but hit end`, exit 2, output so far kept; the runner omits upstream's backtrace lines). The message is a `format`ted binary string (FORMATTED_BINARY) built from the bracketed code's bytes. A MinSize that is not an Integer (nil, string, float) or an unusable PreferredDelimiters fails `configure`, so that config runs in the bridge, which raises as upstream does: the spec corpus's lint/redundant_cop_disable_directive g22/g23 (`MinSize: ~`, cop excluded on every file) need difftest's `--allow-bridged`.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SymbolArray;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Percent,
    Brackets,
}

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Config {
    style: Style,
    min_size: i64,
    /// The `%i` and `%I` delimiters (`PreferredDelimiters#delimiters`),
    /// needed by the `percent` style's correction only.
    delimiters: [Vec<char>; 2],
}

impl super::NativeCop for SymbolArray {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "percent" => Style::Percent,
            Some(Value::Str(s)) if s == "brackets" => Style::Brackets,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let name = if style == Style::Percent {
            "percent"
        } else {
            "brackets"
        };
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| s == name)
        {
            return Err("EnforcedStyle not in SupportedStyles".into());
        }
        let min_size = cop_config
            .int("MinSize")
            .ok_or_else(|| "MinSize is not an integer".to_string())?;
        // The corrector block runs (and raises on a bad configuration) for
        // every offense, corrections or not; brackets style never builds it.
        let delimiters = if style == Style::Percent {
            [
                percent_array::preferred_delimiters(config, "%i")?,
                percent_array::preferred_delimiters(config, "%I")?,
            ]
        } else {
            [vec![], vec![]]
        };
        Ok(Box::new(Config {
            style,
            min_size,
            delimiters,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.parse, file.nodes(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    source: &SourceFile,
    parse: &ruby_prism::ParseResult<'_>,
    nodes: &NodeIndex<'_>,
    cfg: &Config,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        cfg,
        enc: ValueEnc::of(source),
        comment_lines: percent_array::comment_lines(parse, source),
        invalid_context: HashSet::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[Kind::CallNode, Kind::ArrayNode]) {
        let node = nodes.node(id);
        if let Some(n) = node.as_call_node() {
            v.visit_call_node(&n);
        } else if let Some(n) = node.as_array_node() {
            v.on_array(&n);
        }
    }
    v.offenses
}

/// A Parser `array` element.
#[derive(Debug, Clone)]
struct Elem {
    begin: usize,
    end: usize,
    kind: ElemKind,
    /// A `sym` whose value Parser makes UTF-8 (see
    /// [`StrEnc::of_literal`]).
    utf8: bool,
}

#[derive(Debug, Clone)]
enum ElemKind {
    /// A `sym` and its value.
    Sym(Vec<u8>),
    /// A `dsym` and its children.
    Dsym(Vec<Part>),
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: &'a Config,
    enc: ValueEnc,
    comment_lines: Vec<usize>,
    /// Arrays (by range) in `invalid_percent_array_context?`.
    invalid_context: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// Whether a Prism element is a Parser `sym` (see the module docs).
fn parser_sym(n: &Node<'_>, src: &[u8]) -> bool {
    let Some(s) = n.as_symbol_node() else {
        return false;
    };
    let Some(open) = s.opening_loc() else {
        // A `%i`/`%I` element.
        return true;
    };
    let open = open.as_slice();
    if open == b":" {
        return true;
    }
    if s.unescaped().is_empty() {
        return false;
    }
    let content = s.content_loc();
    let (b, e) = (content.start() as usize, content.end() as usize);
    let interpolating = open == b":\"";
    crate::cops::style_percent_literal_delimiters::percent_literal::line_chunks(
        src,
        b,
        e,
        interpolating,
    )
    .len()
        == 1
}

/// The Parser elements of an array of `sym`/`dsym` nodes (Prism's
/// `SymbolNode` and `InterpolatedSymbolNode`), without values re-encoded.
fn elems_of(node: &ArrayNode<'_>) -> Option<Vec<Elem>> {
    node.elements()
        .iter()
        .map(|e| {
            let (begin, end) = range(&e);
            let mut utf8 = false;
            let kind = if let Some(s) = e.as_symbol_node() {
                utf8 = s.is_forced_utf8_encoding();
                ElemKind::Sym(s.unescaped().to_vec())
            } else {
                let d = e.as_interpolated_symbol_node()?;
                let mut parts: Vec<Part> = vec![];
                for p in d.parts().iter() {
                    let (b, e) = range(&p);
                    if let Some(s) = p.as_string_node() {
                        // Parser has one `str` where Prism may have several.
                        let forced = percent_array::forced_utf8(&s);
                        if let Some(Part::Str {
                            end, value, utf8, ..
                        }) = parts.last_mut()
                            && *end == b
                        {
                            *end = e;
                            value.extend_from_slice(s.unescaped());
                            *utf8 |= forced;
                            continue;
                        }
                        parts.push(Part::Str {
                            begin: b,
                            end: e,
                            value: s.unescaped().to_vec(),
                            utf8: forced,
                        });
                    } else if p.as_embedded_statements_node().is_some() {
                        parts.push(Part::Begin { begin: b, end: e });
                    } else {
                        let v = p.as_embedded_variable_node()?;
                        let (b, e) = range(&v.variable());
                        parts.push(Part::Var { begin: b, end: e });
                    }
                }
                ElemKind::Dsym(parts)
            };
            Some(Elem {
                begin,
                end,
                kind,
                utf8,
            })
        })
        .collect()
}

fn values_ascii(elems: &[Elem]) -> bool {
    elems.iter().all(|e| match &e.kind {
        ElemKind::Sym(v) => v.is_ascii(),
        ElemKind::Dsym(parts) => parts.iter().all(|p| match p {
            Part::Str { value, .. } => value.is_ascii(),
            _ => true,
        }),
    })
}

impl Checker<'_> {
    fn bytes(&self, begin: usize, end: usize) -> Vec<u8> {
        percent_array::buffer_bytes(self.source, begin, end)
    }

    /// The elements with Parser's (UTF-8) values: a source in another
    /// encoding has the array's re-encoded source parsed again.
    fn elems(&self, node: &ArrayNode<'_>) -> Option<Vec<Elem>> {
        let mut elems = elems_of(node)?;
        if self.enc != ValueEnc::Transcoded || values_ascii(&elems) {
            return Some(elems);
        }
        let (b, e) = range(&node.as_node());
        let text = self.bytes(b, e);
        let result = ruby_prism::parse(&text);
        let reparsed = result
            .node()
            .as_program_node()
            .and_then(|p| p.statements().body().iter().next())
            .and_then(|n| n.as_array_node().and_then(|a| elems_of(&a)));
        let Some(reparsed) = reparsed.filter(|_| result.errors().next().is_none()) else {
            return Some(elems);
        };
        if reparsed.len() != elems.len() {
            return Some(elems);
        }
        for (orig, new) in elems.iter_mut().zip(reparsed) {
            match (&mut orig.kind, new.kind) {
                (ElemKind::Sym(v), ElemKind::Sym(nv)) => *v = nv,
                (ElemKind::Dsym(parts), ElemKind::Dsym(nparts)) if parts.len() == nparts.len() => {
                    for (p, np) in parts.iter_mut().zip(nparts) {
                        if let (Part::Str { value, .. }, Part::Str { value: nv, .. }) = (p, np) {
                            *value = nv;
                        }
                    }
                }
                _ => {}
            }
        }
        Some(elems)
    }

    /// `complex_content?`.
    fn complex_content(&self, elems: &[Elem]) -> bool {
        for e in elems {
            let source = self.bytes(e.begin, e.end);
            if DELIMITERS.contains(&source.as_slice()) {
                return false;
            }
            let content = match &e.kind {
                ElemKind::Sym(v) => v.clone(),
                ElemKind::Dsym(parts) => parts
                    .iter()
                    .flat_map(|p| {
                        let (b, e) = p.range();
                        self.bytes(b, e)
                    })
                    .collect(),
            };
            if content.contains(&b' ') {
                return true;
            }
            let stripped = strip_delimiter_pairs(&content);
            if stripped.iter().any(|b| b"[]()".contains(b)) {
                return true;
            }
        }
        false
    }

    fn on_array(&mut self, node: &ArrayNode<'_>) {
        let src = &self.source.raw;
        let Some(open) = node.opening_loc() else {
            return;
        };
        let open = open.as_slice();
        let elements = node.elements();
        if open == b"[" && !elements.is_empty() && elements.iter().all(|e| parser_sym(&e, src)) {
            let Some(elems) = self.elems(node) else {
                return;
            };
            if self.complex_content(&elems) {
                return;
            }
            self.check_bracketed_array(node, &elems);
        } else if open.starts_with(b"%i") || open.starts_with(b"%I") {
            let Some(elems) = self.elems(node) else {
                return;
            };
            self.check_percent_array(node, &elems);
        }
    }

    /// `PercentArray#check_bracketed_array(node, 'i')`.
    fn check_bracketed_array(&mut self, node: &ArrayNode<'_>, elems: &[Elem]) {
        let (begin, end) = range(&node.as_node());
        let lines = self.source.line_index();
        // allowed_bracket_array?
        if percent_array::comments_in_array(
            &self.comment_lines,
            lines.line_of(begin),
            lines.line_of(end),
        ) || (elems.len() as i64) < self.cfg.min_size
            || self.invalid_context.contains(&(begin, end))
        {
            return;
        }
        if self.cfg.style != Style::Percent {
            return;
        }
        let words: Vec<Word> = elems
            .iter()
            .map(|e| Word {
                begin: e.begin,
                end: e.end,
                value: match &e.kind {
                    ElemKind::Sym(v) => v.clone(),
                    ElemKind::Dsym(_) => unreachable!("bracketed arrays of sym only"),
                },
                enc: match &e.kind {
                    ElemKind::Sym(v) => StrEnc::of_sym(v, self.enc, e.utf8),
                    ElemKind::Dsym(_) => unreachable!(),
                },
            })
            .collect();
        let replacement = percent_array::percent_literal_correction(
            self.source,
            (begin, end),
            &words,
            b'i',
            &self.cfg.delimiters,
        );
        self.add(begin, end, PERCENT_MSG.to_string(), replacement);
    }

    /// `PercentArray#check_percent_array`.
    fn check_percent_array(&mut self, node: &ArrayNode<'_>, elems: &[Elem]) {
        let brackets_required = self.complex_content(elems);
        if !(self.cfg.style == Style::Brackets || brackets_required) {
            return;
        }
        let bracketed = self.build_bracketed_array(node, elems);
        let (prefer, state) = percent_array::preferred_array_code(&bracketed, self.enc);
        let message = format!("Use {prefer} for an array of symbols.");
        let (begin, end) = range(&node.as_node());
        self.add(begin, end, message, bracketed);
        if let Some(o) = self.offenses.last_mut() {
            o.message_state = state;
        }
    }

    /// `SymbolArray#build_bracketed_array`.
    fn build_bracketed_array(&self, node: &ArrayNode<'_>, elems: &[Elem]) -> Vec<u8> {
        if elems.is_empty() {
            return b"[]".to_vec();
        }
        let syms: Vec<Vec<u8>> = elems
            .iter()
            .map(|e| match &e.kind {
                ElemKind::Dsym(parts) => {
                    let mut s = b":".to_vec();
                    s.extend(percent_array::build_interpolated_string_literal(
                        self.source,
                        parts,
                        self.enc,
                    ));
                    s
                }
                ElemKind::Sym(v) => to_symbol_literal(v, StrEnc::of_sym(v, self.enc, e.utf8)),
            })
            .collect();
        let open_end = node.opening_loc().map_or(0, |l| l.end() as usize);
        let close_start = node.closing_loc().map_or(0, |l| l.start() as usize);
        let ranges: Vec<(usize, usize)> = elems.iter().map(|e| (e.begin, e.end)).collect();
        percent_array::build_bracketed_array_with_appropriate_whitespace(
            self.source,
            &syms,
            &ranges,
            open_end,
            close_start,
        )
    }

    fn add(&mut self, begin: usize, end: usize, message: String, replacement: Vec<u8>) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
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

/// `content.gsub(/(\[[^\s\[\]]*\])|(\([^\s()]*\))/, '')`.
fn strip_delimiter_pairs(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        let close = match s[i] {
            b'[' => Some(b']'),
            b'(' => Some(b')'),
            _ => None,
        };
        if let Some(close) = close {
            let open = s[i];
            let mut j = i + 1;
            while j < s.len() && !percent_array::is_space(s[j]) && s[j] != open && s[j] != close {
                j += 1;
            }
            if j < s.len() && s[j] == close {
                i = j + 1;
                continue;
            }
        }
        out.push(s[i]);
        i += 1;
    }
    out
}

/// `SymbolArray#to_symbol_literal`.
fn to_symbol_literal(value: &[u8], enc: StrEnc) -> Vec<u8> {
    let mut out = b":".to_vec();
    if symbol_without_quote(value) {
        out.extend_from_slice(value);
    } else {
        out.extend(percent_array::to_string_literal(value, enc));
    }
    out
}

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

/// `SymbolArray#symbol_without_quote?`.
fn symbol_without_quote(s: &[u8]) -> bool {
    // /\A[a-zA-Z_]\w*[!?]?\z/
    let method = || {
        let body = match s.last() {
            Some(b'!' | b'?') => &s[..s.len() - 1],
            _ => s,
        };
        body.first().is_some_and(|&b| is_ident_start(b)) && body[1..].iter().all(|&b| is_word(b))
    };
    // /\A@@?[a-zA-Z_]\w*\z/
    let ivar = || {
        let rest = s.strip_prefix(b"@@").or_else(|| s.strip_prefix(b"@"));
        rest.is_some_and(|r| {
            r.first().is_some_and(|&b| is_ident_start(b)) && r[1..].iter().all(|&b| is_word(b))
        })
    };
    // /\A\$[1-9]\d*\z/ and /\A\$[a-zA-Z_]\w*\z/
    let gvar = || {
        s.strip_prefix(b"$").is_some_and(|r| {
            (r.first().is_some_and(|b| (b'1'..=b'9').contains(b))
                && r[1..].iter().all(u8::is_ascii_digit))
                || (r.first().is_some_and(|&b| is_ident_start(b))
                    && r[1..].iter().all(|&b| is_word(b)))
        })
    };
    let listed = || {
        SPECIAL_GVARS
            .iter()
            .chain(SPECIAL_GVARS_2.iter())
            .chain(REDEFINABLE_OPERATORS.iter())
            .any(|g| g.as_bytes() == s)
    };
    !s.is_empty() && (method() || ivar() || gvar() || listed())
}

/// Parser's structural equality of two arrays of `sym` (`Node#==`).
fn same_sym_array(a: &Node<'_>, b: &Node<'_>, src: &[u8]) -> bool {
    let (Some(a), Some(b)) = (a.as_array_node(), b.as_array_node()) else {
        return false;
    };
    let (ea, eb) = (a.elements(), b.elements());
    ea.len() == eb.len()
        && ea.iter().zip(eb.iter()).all(|(x, y)| {
            parser_sym(&x, src)
                && parser_sym(&y, src)
                && x.as_symbol_node().map(|s| s.unescaped().to_vec())
                    == y.as_symbol_node().map(|s| s.unescaped().to_vec())
        })
}

impl<'pr> Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if percent_array::ambiguous_block_call(node)
            && let Some(args) = node.arguments()
        {
            let args: Vec<Node<'pr>> = args.arguments().iter().collect();
            for a in &args {
                if a.as_array_node().is_some() {
                    self.invalid_context.insert(range(a));
                }
            }
            // `parent.arguments.include?(node)` compares structurally.
            if let Some(r) = node.receiver()
                && r.as_array_node().is_some()
                && args.iter().any(|a| same_sym_array(&r, a, &self.source.raw))
            {
                self.invalid_context.insert(range(&r));
            }
        }
    }
}

pub mod percent_array {
    //! Upstream's `PercentArray` mixin (with the `PercentLiteralCorrector`,
    //! `PreferredDelimiters` and the `Util` string helpers it uses), shared
    //! by `Style/SymbolArray` and `Style/WordArray`.
    //!
    //! Values are the Parser node values: UTF-8 bytes ([`ValueEnc::Utf8`],
    //! also after re-encoding a source in another encoding) or the raw bytes
    //! of a binary source. Source text comes as Parser's buffer holds it
    //! (re-encoded, CRLF as LF).

    use crate::config::{Config, Value};
    use crate::source::SourceFile;
    use ruby_prism::CallNode;

    /// What upstream's Ruby strings for node values are.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum ValueEnc {
        /// UTF-8 (the source is UTF-8 or US-ASCII).
        Utf8,
        /// UTF-8 once the source is re-encoded: values come from parsing
        /// re-encoded text again (Prism's are in the source's encoding).
        Transcoded,
        /// ASCII-8BIT: values keep their bytes.
        Binary,
    }

    /// The encoding of a Ruby string upstream inspects.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum StrEnc {
        Utf8,
        /// An ASCII-only `Symbol#to_s` (Ruby interns those as US-ASCII).
        UsAscii,
        Binary,
    }

    impl StrEnc {
        /// A `str` value's, where `forced_utf8` is Prism's flag for a
        /// literal with a `\u` escape: in a binary source Parser makes
        /// those values UTF-8, as Ruby does.
        pub fn of_literal(enc: ValueEnc, forced_utf8: bool) -> StrEnc {
            if enc == ValueEnc::Binary && !forced_utf8 {
                StrEnc::Binary
            } else {
                StrEnc::Utf8
            }
        }

        /// A `sym` value's `to_s`.
        pub fn of_sym(value: &[u8], enc: ValueEnc, forced_utf8: bool) -> StrEnc {
            if value.is_ascii() {
                StrEnc::UsAscii
            } else {
                StrEnc::of_literal(enc, forced_utf8)
            }
        }
    }

    impl ValueEnc {
        pub fn of(source: &SourceFile) -> ValueEnc {
            let enc = source.encoding();
            if enc.is_binary() {
                ValueEnc::Binary
            } else if matches!(enc.name, "UTF-8" | "US-ASCII") {
                ValueEnc::Utf8
            } else {
                ValueEnc::Transcoded
            }
        }
    }

    /// Whether Parser makes `s`'s value UTF-8 in a binary source: it has
    /// a `\u` escape of a non-ASCII character. Prism's flag for it is
    /// missing on the parts of an interpolated symbol (ruby-prism 2.1), so
    /// a part without its own quotes (an interpolated part) also has its
    /// source scanned.
    pub fn forced_utf8(s: &ruby_prism::StringNode<'_>) -> bool {
        if s.is_forced_utf8_encoding() {
            return true;
        }
        if s.opening_loc().is_some() {
            return false;
        }
        let src = s.content_loc().as_slice();
        let hex = |b: &[u8]| {
            std::str::from_utf8(b)
                .ok()
                .and_then(|h| u32::from_str_radix(h, 16).ok())
        };
        let mut i = 0;
        while i < src.len() {
            if src[i] != b'\\' {
                i += 1;
                continue;
            }
            if src.get(i + 1) == Some(&b'u') {
                let rest = &src[i + 2..];
                let points: Vec<u32> = if rest.first() == Some(&b'{') {
                    let close = rest.iter().position(|&b| b == b'}').unwrap_or(rest.len());
                    rest[1..close]
                        .split(|b| is_space(*b))
                        .filter(|h| !h.is_empty())
                        .filter_map(hex)
                        .collect()
                } else {
                    rest.get(..4).and_then(hex).into_iter().collect()
                };
                if points.iter().any(|&c| c > 0x7f) {
                    return true;
                }
            }
            i += 2;
        }
        false
    }

    /// `raw[begin..end]` as Parser's buffer holds it.
    pub fn buffer_bytes(source: &SourceFile, begin: usize, end: usize) -> Vec<u8> {
        let mut out = vec![];
        source.buffer_bytes(begin, end, &mut out);
        out
    }

    /// Ruby's `\s`.
    pub fn is_space(b: u8) -> bool {
        matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
    }

    /// `PreferredDelimiters.new(type, config, nil).delimiters`: the `chars`
    /// of `Style/PercentLiteralDelimiters`' `PreferredDelimiters` for
    /// `ty`. `Err` where upstream raises (an invalid key, no string for the
    /// type).
    pub fn preferred_delimiters(config: &Config, ty: &str) -> Result<Vec<char>, String> {
        const TYPES: [&str; 11] = [
            "%", "%i", "%I", "%q", "%Q", "%r", "%s", "%w", "%W", "%x", "default",
        ];
        let own = config.for_cop_owned("Style/PercentLiteralDelimiters");
        let Some(Value::Hash(h)) = own.get("PreferredDelimiters") else {
            return Err("PreferredDelimiters is not a hash".into());
        };
        for key in h.keys() {
            match key {
                Value::Str(k) if TYPES.contains(&k.as_str()) => {}
                _ => return Err(format!("Invalid preferred delimiter config key: {key:?}")),
            }
        }
        let get = |k: &str| h.get(&Value::Str(k.to_string()));
        let v = match get("default") {
            Some(d) => match get(ty) {
                Some(v) if v.truthy() => v,
                _ => d,
            },
            None => get(ty).unwrap_or(&Value::Nil),
        };
        match v {
            Value::Str(s) => Ok(s.chars().collect()),
            _ => Err(format!("PreferredDelimiters for {ty} is not a string")),
        }
    }

    /// Whether `call` is a Parser `send` (not `csend`) without `)` and with
    /// a literal block: its array arguments are in
    /// `invalid_percent_array_context?`.
    pub fn ambiguous_block_call(call: &CallNode<'_>) -> bool {
        !call
            .call_operator_loc()
            .is_some_and(|l| l.as_slice() == b"&.")
            && !call.closing_loc().is_some_and(|l| l.as_slice() == b")")
            && call.block().is_some_and(|b| b.as_block_node().is_some())
    }

    /// The 0-based lines of the file's comments, sorted.
    pub fn comment_lines(parse: &ruby_prism::ParseResult<'_>, source: &SourceFile) -> Vec<usize> {
        let idx = source.line_index();
        let mut v: Vec<usize> = parse
            .comments()
            .map(|c| idx.line_of(c.location().start() as usize))
            .collect();
        v.sort_unstable();
        v
    }

    /// `comments_in_array?`: a comment on the array's first line up to,
    /// but not including, its last.
    pub fn comments_in_array(comment_lines: &[usize], first_line: usize, last_line: usize) -> bool {
        let i = comment_lines.partition_point(|&l| l < first_line);
        comment_lines.get(i).is_some_and(|&l| l < last_line)
    }

    /// The `%<prefer>s` of `build_message_for_bracketed_array`, and the
    /// state of the message `format` makes with it: a binary source's
    /// code is a binary string.
    pub fn preferred_array_code(
        code: &[u8],
        enc: ValueEnc,
    ) -> (String, Option<crate::rstring::State>) {
        if code.contains(&b'\n') {
            return ("an array literal `[...]`".to_string(), None);
        }
        let q = crate::source::Quote::of_bytes(code, enc == ValueEnc::Binary);
        (
            format!("`{}`", q.text),
            q.state(crate::rstring::State::FORMATTED_BINARY),
        )
    }

    /// A `dstr`/`dsym` child.
    #[derive(Debug, Clone)]
    pub enum Part {
        /// A `str` with its value; `utf8` for a value Parser makes UTF-8
        /// whatever the source's encoding (see [`StrEnc::of_literal`]).
        Str {
            begin: usize,
            end: usize,
            value: Vec<u8>,
            utf8: bool,
        },
        /// A `#{}`.
        Begin { begin: usize, end: usize },
        /// A variable interpolated without braces, without its `#`.
        Var { begin: usize, end: usize },
    }

    impl Part {
        pub fn range(&self) -> (usize, usize) {
            match *self {
                Part::Str { begin, end, .. }
                | Part::Begin { begin, end }
                | Part::Var { begin, end } => (begin, end),
            }
        }
    }

    /// `build_interpolated_string_literal`.
    pub fn build_interpolated_string_literal(
        source: &SourceFile,
        parts: &[Part],
        enc: ValueEnc,
    ) -> Vec<u8> {
        let mut out = b"\"".to_vec();
        for p in parts {
            match p {
                Part::Str { value, utf8, .. } => {
                    let s = inspect(value, StrEnc::of_literal(enc, *utf8));
                    out.extend_from_slice(&s[1..s.len() - 1]);
                }
                Part::Begin { begin, end } => out.extend(buffer_bytes(source, *begin, *end)),
                Part::Var { begin, end } => {
                    out.extend_from_slice(b"#{");
                    out.extend(buffer_bytes(source, *begin, *end));
                    out.push(b'}');
                }
            }
        }
        out.push(b'"');
        out
    }

    /// `build_bracketed_array_with_appropriate_whitespace`: `elements`
    /// joined as upstream does, with the whitespace of the percent array
    /// whose elements span `ranges` (Prism's ranges, which start at the `#`
    /// of a `#@var`, as `element_begin` does), between `open_end` (after
    /// `%i[`) and `close_start`.
    pub fn build_bracketed_array_with_appropriate_whitespace(
        source: &SourceFile,
        elements: &[Vec<u8>],
        ranges: &[(usize, usize)],
        open_end: usize,
        close_start: usize,
    ) -> Vec<u8> {
        let leading = buffer_bytes(source, open_end, ranges[0].0);
        let between = if ranges.len() >= 2 {
            buffer_bytes(source, ranges[0].1, ranges[1].0)
        } else {
            b" ".to_vec()
        };
        let trailing = buffer_bytes(source, ranges[ranges.len() - 1].1, close_start);
        let mut out = b"[".to_vec();
        out.extend(leading);
        for (i, e) in elements.iter().enumerate() {
            if i > 0 {
                out.push(b',');
                out.extend_from_slice(&between);
            }
            out.extend_from_slice(e);
        }
        out.extend(trailing);
        out.push(b']');
        out
    }

    /// A word of `PercentLiteralCorrector`: its range and the value of its
    /// `str`/`sym` node (`children.first.to_s`).
    #[derive(Debug, Clone)]
    pub struct Word {
        pub begin: usize,
        pub end: usize,
        pub value: Vec<u8>,
        /// The value's encoding.
        pub enc: StrEnc,
    }

    /// `PercentLiteralCorrector#correct(corrector, node, char)`: the text
    /// that replaces the bracketed array at `node`. `delimiters` are those
    /// of `%<char>` and `%<CHAR>`.
    pub fn percent_literal_correction(
        source: &SourceFile,
        node: (usize, usize),
        words: &[Word],
        char: u8,
        delimiters: &[Vec<char>; 2],
    ) -> Vec<u8> {
        let escape = words.iter().any(|w| needs_escaping(&w.value, w.enc));
        let (char, delims) = if escape {
            (char.to_ascii_uppercase(), &delimiters[1])
        } else {
            (char, &delimiters[0])
        };
        let lines = source.line_index();
        let multiline = lines.line_of(node.0) != lines.line_of(node.1);
        let contents = if multiline {
            let node_source = buffer_bytes(source, node.0, node.1);
            let source_in_lines: Vec<&[u8]> = node_source.split(|&b| b == b'\n').collect();
            let base = lines.line_of(node.0);
            let mut prev = base;
            let mut out = vec![];
            for (index, w) in words.iter().enumerate() {
                let first = lines.line_of(w.begin);
                // line_breaks
                if first == prev {
                    if !(index == 0 && first == base) {
                        out.push(b' ');
                    }
                } else {
                    let b = prev - base + 1;
                    let e = (first - base + 1).min(source_in_lines.len());
                    let joined = source_in_lines.get(b..e).unwrap_or(&[]).join(&b'\n');
                    let word_source = buffer_bytes(source, w.begin, w.end);
                    let before = match find(&joined, &word_source) {
                        Some(i) => &joined[..i],
                        None => &joined[..],
                    };
                    out.push(b'\n');
                    out.extend_from_slice(before);
                }
                prev = lines.line_of(w.end);
                out.extend(fix_escaped_content(&w.value, escape, delims, w.enc));
            }
            // end_content
            let last = source_in_lines.last().copied().unwrap_or(&[]);
            let ws = last.iter().take_while(|&&b| is_space(b)).count();
            if last.get(ws) == Some(&b']') {
                out.push(b'\n');
                out.extend_from_slice(&last[..ws]);
            }
            out
        } else {
            let mut out = vec![];
            for (i, w) in words.iter().enumerate() {
                if i > 0 {
                    out.push(b' ');
                }
                out.extend(fix_escaped_content(&w.value, escape, delims, w.enc));
            }
            out
        };
        let mut out = vec![b'%', char];
        let mut buf = [0u8; 4];
        if let Some(d) = delims.first() {
            out.extend_from_slice(d.encode_utf8(&mut buf).as_bytes());
        }
        out.extend(contents);
        if let Some(d) = delims.get(1) {
            out.extend_from_slice(d.encode_utf8(&mut buf).as_bytes());
        }
        out
    }

    fn find(hay: &[u8], needle: &[u8]) -> Option<usize> {
        if needle.is_empty() {
            return Some(0);
        }
        hay.windows(needle.len()).position(|w| w == needle)
    }

    fn replace(s: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(s.len());
        let mut i = 0;
        while i < s.len() {
            if !from.is_empty() && s[i..].starts_with(from) {
                out.extend_from_slice(to);
                i += from.len();
            } else {
                out.push(s[i]);
                i += 1;
            }
        }
        out
    }

    fn count(s: &[u8], needle: &[u8]) -> usize {
        let mut n = 0;
        let mut i = 0;
        while i < s.len() {
            if s[i..].starts_with(needle) {
                n += 1;
                i += needle.len();
            } else {
                i += 1;
            }
        }
        n
    }

    /// `fix_escaped_content` with `substitute_escaped_delimiters`.
    fn fix_escaped_content(value: &[u8], escape: bool, delims: &[char], enc: StrEnc) -> Vec<u8> {
        let mut content = if escape {
            escape_string(value, enc)
        } else {
            value.to_vec()
        };
        let enc_char = |c: &char| c.to_string().into_bytes();
        if delims.first() != delims.last() {
            let first = enc_char(&delims[0]);
            let last = enc_char(&delims[delims.len() - 1]);
            if count(&content, &first) == count(&content, &last) {
                return content;
            }
        }
        for d in delims {
            let d = enc_char(d);
            let mut esc = b"\\".to_vec();
            esc.extend_from_slice(&d);
            content = replace(&content, &d, &esc);
        }
        content
    }

    /// `Util#escape_string`: `inspect[1..-2]` with `\"` as `"`.
    pub fn escape_string(value: &[u8], enc: StrEnc) -> Vec<u8> {
        let s = inspect(value, enc);
        replace(&s[1..s.len() - 1], b"\\\"", b"\"")
    }

    /// `Util#needs_escaping?`.
    pub fn needs_escaping(value: &[u8], enc: StrEnc) -> bool {
        crate::cops::style_string_literals::double_quotes_required(&escape_string(value, enc))
    }

    /// `Util#to_string_literal`.
    pub fn to_string_literal(value: &[u8], enc: StrEnc) -> Vec<u8> {
        let utf8 = std::str::from_utf8(value).is_ok();
        if enc == StrEnc::Utf8 && !utf8 {
            return inspect(value, enc);
        }
        // compatible_external_encoding_for? (on a copy).
        let compatible = if utf8_external() {
            utf8
        } else {
            value.is_ascii()
        };
        if needs_escaping(value, enc) && compatible {
            return inspect(value, enc);
        }
        let mut out = b"'".to_vec();
        out.extend(replace(&replace(value, b"\\", b"\\\\"), b"\\\"", b"\""));
        out.push(b'\'');
        out
    }

    /// Whether Ruby's `Encoding.default_external` (the locale's charmap) is
    /// UTF-8; otherwise it is US-ASCII, and `String#inspect` escapes every
    /// non-ASCII character.
    pub fn utf8_external() -> bool {
        static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *UTF8.get_or_init(|| {
            matches!(
                crate::source::encodings::Encoding::find("external"),
                Ok(Some(e)) if e.name == "UTF-8"
            )
        })
    }

    /// Ruby's `String#inspect` of a value.
    pub fn inspect(value: &[u8], enc: StrEnc) -> Vec<u8> {
        if enc != StrEnc::Utf8 {
            return binary_inspect(value);
        }
        let utf8_external = utf8_external();
        let mut out = String::with_capacity(value.len() + 2);
        out.push('"');
        for chunk in value.utf8_chunks() {
            let valid = chunk.valid();
            let mut chars = valid.chars().peekable();
            while let Some(c) = chars.next() {
                match c {
                    '"' => out.push_str("\\\""),
                    '\\' => out.push_str("\\\\"),
                    '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
                    '\n' => out.push_str("\\n"),
                    '\t' => out.push_str("\\t"),
                    '\r' => out.push_str("\\r"),
                    '\x0c' => out.push_str("\\f"),
                    '\x0b' => out.push_str("\\v"),
                    '\x08' => out.push_str("\\b"),
                    '\x07' => out.push_str("\\a"),
                    '\x1b' => out.push_str("\\e"),
                    c if !utf8_external && (c as u32) > 0xffff => {
                        out.push_str(&format!("\\u{{{:X}}}", c as u32));
                    }
                    c if (c as u32) < 0x20
                        || (0x7f..=0x9f).contains(&(c as u32))
                        || (!utf8_external && !c.is_ascii())
                        || c == '\u{2028}'
                        || c == '\u{2029}' =>
                    {
                        out.push_str(&format!("\\u{:04X}", c as u32));
                    }
                    c => out.push(c),
                }
            }
            for b in chunk.invalid() {
                out.push_str(&format!("\\x{b:02X}"));
            }
        }
        out.push('"');
        out.into_bytes()
    }

    /// Ruby's `String#inspect` for an ASCII-8BIT (or ASCII-only US-ASCII)
    /// string.
    fn binary_inspect(s: &[u8]) -> Vec<u8> {
        let mut out = String::with_capacity(s.len() + 2);
        out.push('"');
        for (i, &b) in s.iter().enumerate() {
            match b {
                b'"' => out.push_str("\\\""),
                b'\\' => out.push_str("\\\\"),
                b'#' if matches!(s.get(i + 1), Some(b'{' | b'$' | b'@')) => out.push_str("\\#"),
                b'\n' => out.push_str("\\n"),
                b'\t' => out.push_str("\\t"),
                b'\r' => out.push_str("\\r"),
                0x0c => out.push_str("\\f"),
                0x0b => out.push_str("\\v"),
                0x08 => out.push_str("\\b"),
                0x07 => out.push_str("\\a"),
                0x1b => out.push_str("\\e"),
                0x20..=0x7e => out.push(b as char),
                _ => out.push_str(&format!("\\x{b:02X}")),
            }
        }
        out.push('"');
        out.into_bytes()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn cfg(style: Style, min_size: i64) -> Config {
        Config {
            style,
            min_size,
            delimiters: [vec!['(', ')'], vec!['(', ')']],
        }
    }

    /// (source, message) of each offense, and the corrected source.
    fn run(src: &str, cfg: &Config) -> (Vec<(String, String)>, String) {
        let file = SourceFile::from_bytes(PathBuf::from("x.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&file, &result, &NodeIndex::build(&result.node()), cfg);
        offs.sort_by_key(|o| o.begin);
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = offs.iter().flat_map(|o| o.edits.clone()).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        let offs = offs
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect();
        (offs, out)
    }

    /// A `\u` escape makes the value UTF-8 in a binary source, as in
    /// Parser: the correction escapes it as `String#inspect` does.
    #[test]
    fn binary_source_unicode_escape() {
        let ascii = !percent_array::utf8_external();
        let src = "# encoding: binary\n[:\"a\\u00e9\", :b]\n";
        let want = if ascii {
            "%I(a\\u00E9 b)"
        } else {
            "%i(a\u{e9} b)"
        };
        assert_eq!(
            run(src, &cfg(Style::Percent, 0)).1,
            format!("# encoding: binary\n{want}\n")
        );
        // An ASCII `\u` escape leaves the value binary.
        let src = "# encoding: binary\n%I(a#{x}\\u0061\\xC3\\xA9 b)\n";
        assert_eq!(
            run(src, &cfg(Style::Brackets, 0)).1,
            "# encoding: binary\n[:\"a#{x}a\\xC3\\xA9\", :b]\n"
        );
        let src = "# encoding: binary\n%I(a#{x}\\u{61 e9} b)\n";
        let want = if ascii { "a\\u00E9" } else { "a\u{e9}" };
        assert_eq!(
            run(src, &cfg(Style::Brackets, 0)).1,
            format!("# encoding: binary\n[:\"a#{{x}}{want}\", :b]\n")
        );
        let src = "# encoding: binary\n%I(a#{x}\\u00e9 b)\n";
        let want = if ascii { "\\u00E9" } else { "\u{e9}" };
        assert_eq!(
            run(src, &cfg(Style::Brackets, 0)).1,
            format!("# encoding: binary\n[:\"a#{{x}}{want}\", :b]\n")
        );
    }

    #[test]
    fn percent_style() {
        let c = cfg(Style::Percent, 0);
        let (offs, out) = run(
            "[:a, :b]\n[:\"a b\"]\nfoo [:x] do end\n[:\"it's\", :c]\n",
            &c,
        );
        assert_eq!(offs.len(), 2);
        assert_eq!(out, "%i(a b)\n[:\"a b\"]\nfoo [:x] do end\n%I(it's c)\n");
        let (_, out) = run("x = [\n  :a,\n  :b\n]\n", &c);
        assert_eq!(out, "x = %i(\n  a\n  b\n)\n");
        // Comments inside, and Parser dsyms, keep the brackets.
        assert_eq!(run("[:a, # c\n :b]\n[:\"\", :a]\n", &c).0.len(), 0);
    }

    #[test]
    fn brackets_style() {
        let c = cfg(Style::Brackets, 0);
        let (offs, out) = run("%i[a b]\n%I[a#{b} #@c d]\n%i[]\n", &c);
        assert_eq!(
            offs[0],
            (
                "%i[a b]".into(),
                "Use `[:a, :b]` for an array of symbols.".into()
            )
        );
        assert_eq!(out, "[:a, :b]\n[:\"a#{b}\", :\"#{@c}\", :d]\n[]\n");
        let (_, out) = run("%i[a\\ b == [] $1 @@x $-w x=]\n", &c);
        assert_eq!(out, "[:'a b', :==, :[], :$1, :@@x, :$-w, :'x=']\n");
    }

    #[test]
    fn strip_pairs() {
        assert_eq!(strip_delimiter_pairs(b"a[b](c)d[(]"), b"ad");
        assert_eq!(strip_delimiter_pairs(b"a[ ](b"), b"a[ ](b");
        assert_eq!(strip_delimiter_pairs(b"[[]]"), b"[]");
    }
}
