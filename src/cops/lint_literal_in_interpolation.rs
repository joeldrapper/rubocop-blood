//! `Lint/LiteralInInterpolation`, matched on Prism's AST.
//!
//! Upstream (`Interpolation#on_dstr`, also for `xstr`, `dsym` and `regexp`)
//! looks at every `begin` child of an interpolated literal, i.e. every
//! `EmbeddedStatementsNode` part of an `InterpolatedString`/`Symbol`/
//! `XString`/`RegularExpression`/`MatchLastLine` node (Prism nests adjacent
//! literals as Parser does, so a part's literal is its Parser parent). The
//! work is rebuilding the Parser types `prints_as_self?` asks about:
//!
//! * a `'`/`"`/`%` string whose content spans several physical lines, an
//!   empty `%q()`/`%()`, and a heredoc with more than one body line are
//!   `dstr`s; a one-line heredoc and `__FILE__` are `str`s without
//!   `loc.begin`;
//! * an empty or multi-line `:"..."`/`%s()`/label symbol is a `dsym`;
//! * `__LINE__` is an `int`, a `KeywordHashNode` a `hash`, an `AssocNode` a
//!   `pair`.
//! * Under parser_whitequark a spaced sign folds into the numeric literal
//!   (`- 1` is `(int -1)` with source `- 1`), where Prism has a `-@`/`+@`
//!   CallNode (`util::signed_numeric`); `- 1.abs` stays a send.
//!
//! The expanded value is built as upstream builds it, including Ruby's
//! `Integer#to_s`, `Float#to_s`, `String#inspect` and `Symbol#inspect` for
//! hash and `%w`/`%i` contents. `String#inspect` prints a character as is
//! when it is `[[:print:]]` ([`crate::unicode::is_print`]), and only ASCII
//! ones when the external encoding is not UTF-8.

use super::nodes::Kind;
use super::style_string_literals::{ValueEncoding, line_chunks};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    ArrayNode, EmbeddedStatementsNode, InterpolatedMatchLastLineNode,
    InterpolatedRegularExpressionNode, InterpolatedStringNode, InterpolatedSymbolNode,
    InterpolatedXStringNode, Location, Node, NodeList, StringNode, SymbolNode,
};

pub const COP_NAME: &str = "Lint/LiteralInInterpolation";

const MSG: &str = "Literal interpolation detected.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&LiteralInInterpolation),
    notes: "zero diffs: spec corpus, real-world corpus and edge cases",
};

pub struct LiteralInInterpolation;

struct Configured {
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for LiteralInInterpolation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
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
            whitequark: self.whitequark,
            offenses: vec![],
        };
        let nodes = file.nodes();
        let ids = nodes.ids_of_any(&[
            Kind::InterpolatedStringNode,
            Kind::InterpolatedSymbolNode,
            Kind::InterpolatedXStringNode,
            Kind::InterpolatedRegularExpressionNode,
            Kind::InterpolatedMatchLastLineNode,
        ]);
        for id in ids {
            let node = nodes.node(id);
            // An element of a `%W`/`%I` array: the array gives its delimiters.
            if matches!(
                node,
                Node::InterpolatedStringNode { .. } | Node::InterpolatedSymbolNode { .. }
            ) && let Some(array) = nodes.parent_node(id).and_then(|p| p.as_array_node())
                && let Some(lit) = percent_array_lit(&array)
            {
                if let Some(s) = node.as_interpolated_string_node() {
                    checker.on_literal(
                        &s.parts(),
                        Lit {
                            kind: LitKind::Dstr,
                            ..lit
                        },
                    );
                } else if let Some(s) = node.as_interpolated_symbol_node() {
                    checker.on_literal(
                        &s.parts(),
                        Lit {
                            kind: LitKind::Dsym,
                            ..lit
                        },
                    );
                }
                continue;
            }
            match node {
                Node::InterpolatedStringNode { .. } => {
                    checker.on_interpolated_string(&node.as_interpolated_string_node().unwrap())
                }
                Node::InterpolatedSymbolNode { .. } => {
                    checker.on_interpolated_symbol(&node.as_interpolated_symbol_node().unwrap())
                }
                Node::InterpolatedXStringNode { .. } => {
                    checker.on_interpolated_x_string(&node.as_interpolated_x_string_node().unwrap())
                }
                Node::InterpolatedRegularExpressionNode { .. } => checker.on_interpolated_regexp(
                    &node.as_interpolated_regular_expression_node().unwrap(),
                ),
                Node::InterpolatedMatchLastLineNode { .. } => checker
                    .on_interpolated_match_last_line(
                        &node.as_interpolated_match_last_line_node().unwrap(),
                    ),
                _ => {}
            }
        }
        checker.offenses
    }
}

/// The Parser type of the literal holding an interpolation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LitKind {
    Dstr,
    Dsym,
    Xstr,
    Regexp,
}

/// The parent of an interpolation's `begin`, as upstream inspects it.
#[derive(Clone, Copy)]
struct Lit {
    kind: LitKind,
    /// A heredoc `dstr`.
    heredoc: bool,
    /// A `/.../` regexp.
    slash: bool,
    /// `delimited_literal`'s last opening and first closing character
    /// (the array's for a `%W`/`%I` element).
    delims: Option<(u8, u8)>,
    /// An element of a `%W`/`%I` array (`in_array_percent_literal?`).
    percent_array: bool,
}

/// A node's Parser type, as far as this cop distinguishes them.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    Int,
    Float,
    /// `rational` or `complex`: basic literals printed as their source.
    OtherNumeric,
    Str,
    Sym,
    Nil,
    True,
    False,
    Array,
    Hash,
    Pair,
    Range,
    Other,
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    enc: ValueEncoding<'a>,
    whitequark: bool,
    offenses: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn delims(open: &Location<'_>, close: &Location<'_>) -> Option<(u8, u8)> {
    Some((*open.as_slice().last()?, *close.as_slice().first()?))
}

fn final_node<'pr>(emb: &EmbeddedStatementsNode<'pr>) -> Option<Node<'pr>> {
    emb.statements()?.body().iter().last()
}

impl Checker<'_, '_> {
    // ---- Parser shapes ------------------------------------------------

    /// Under parser_whitequark, the literal a spaced sign call folds into
    /// and whether the sign negates it.
    fn folded<'pr>(&self, node: &Node<'pr>) -> Option<(Node<'pr>, bool)> {
        if !self.whitequark {
            return None;
        }
        let call = node.as_call_node()?;
        let lit = super::util::signed_numeric(&call)?;
        Some((lit, call.name().as_slice() == b"-@"))
    }

    fn ty(&self, node: &Node<'_>) -> Ty {
        if let Some((lit, _)) = self.folded(node) {
            return self.ty(&lit);
        }
        match node {
            Node::IntegerNode { .. } | Node::SourceLineNode { .. } => Ty::Int,
            Node::FloatNode { .. } => Ty::Float,
            Node::RationalNode { .. } | Node::ImaginaryNode { .. } => Ty::OtherNumeric,
            Node::SourceFileNode { .. } => Ty::Str,
            Node::StringNode { .. } => {
                if self.string_is_str(&node.as_string_node().unwrap()) {
                    Ty::Str
                } else {
                    Ty::Other
                }
            }
            Node::SymbolNode { .. } => {
                if self.symbol_is_sym(&node.as_symbol_node().unwrap()) {
                    Ty::Sym
                } else {
                    Ty::Other
                }
            }
            Node::NilNode { .. } => Ty::Nil,
            Node::TrueNode { .. } => Ty::True,
            Node::FalseNode { .. } => Ty::False,
            Node::ArrayNode { .. } => Ty::Array,
            Node::HashNode { .. } | Node::KeywordHashNode { .. } => Ty::Hash,
            Node::AssocNode { .. } => Ty::Pair,
            Node::RangeNode { .. } => Ty::Range,
            _ => Ty::Other,
        }
    }

    /// Whether a `StringNode` is a Parser `str` (not a `dstr`).
    fn string_is_str(&self, s: &StringNode<'_>) -> bool {
        let Some(open) = s.opening_loc() else {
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
        if s.unescaped().is_empty() {
            return false;
        }
        let interpolating = s
            .opening_loc()
            .is_some_and(|o| o.as_slice().ends_with(b"\""));
        let (vb, ve) = range(&s.content_loc());
        line_chunks(self.src, vb, ve, interpolating).len() == 1
    }

    /// `str` without `loc.begin`: a heredoc or `__FILE__`.
    fn str_without_begin(&self, node: &Node<'_>) -> bool {
        match node {
            Node::SourceFileNode { .. } => true,
            Node::StringNode { .. } => node
                .as_string_node()
                .unwrap()
                .opening_loc()
                .is_none_or(|o| o.as_slice().starts_with(b"<<")),
            _ => false,
        }
    }

    // ---- source and values -------------------------------------------

    /// `Range#source` as upstream's Ruby string holds it: UTF-8 (raw bytes
    /// in a binary source), CRLF as LF.
    fn text(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.enc {
            ValueEncoding::Binary => {
                let raw = &self.src[begin..end];
                let mut out = Vec::with_capacity(raw.len());
                for (i, &b) in raw.iter().enumerate() {
                    if b == b'\r' && raw.get(i + 1) == Some(&b'\n') {
                        continue;
                    }
                    out.push(b);
                }
                out
            }
            _ => self.file.source.text(begin, end).into_owned().into_bytes(),
        }
    }

    fn source(&self, node: &Node<'_>) -> Vec<u8> {
        let (b, e) = range(&node.location());
        self.text(b, e)
    }

    /// The value of a Parser `str` (a `StringNode` or `__FILE__`).
    fn str_value(&self, node: &Node<'_>) -> Vec<u8> {
        if let Some(s) = node.as_string_node() {
            let value = s.unescaped();
            if let ValueEncoding::Transcoded(source) = self.enc
                && !value.is_ascii()
            {
                let (cb, ce) = range(&s.content_loc());
                if &self.src[cb..ce] == value {
                    return source.text(cb, ce).into_owned().into_bytes();
                }
                return String::from_utf8_lossy(value).into_owned().into_bytes();
            }
            return value.to_vec();
        }
        self.file.path.to_string_lossy().into_owned().into_bytes()
    }

    /// `String#valid_encoding?` of a `str` value.
    fn valid_value(&self, node: &Node<'_>) -> bool {
        match self.enc {
            ValueEncoding::Utf8 => std::str::from_utf8(&self.str_value(node)).is_ok(),
            _ => true,
        }
    }

    fn int_value(&self, node: &Node<'_>) -> String {
        if let Some((lit, neg)) = self.folded(node) {
            let value = lit.as_integer_node().expect("an int").value();
            let (negative, digits) = value.to_u32_digits();
            return int_to_s(negative != neg, digits);
        }
        if let Some(i) = node.as_integer_node() {
            let value = i.value();
            let (negative, digits) = value.to_u32_digits();
            return int_to_s(negative, digits);
        }
        let (b, _) = range(&node.location());
        (super::util::line0(self.file.source, b) + 1).to_string()
    }

    fn float_value(&self, node: &Node<'_>) -> String {
        if let Some((lit, neg)) = self.folded(node) {
            let v = lit.as_float_node().expect("a float").value();
            return float_to_s(if neg { -v } else { v });
        }
        float_to_s(node.as_float_node().unwrap().value())
    }

    fn inspect(&self, value: &[u8]) -> Vec<u8> {
        match self.enc {
            ValueEncoding::Binary => binary_inspect(value).into_bytes(),
            _ => utf8_inspect(value, utf8_external()).into_bytes(),
        }
    }

    // ---- prints_as_self? and offending? ------------------------------

    fn prints_as_self(&self, node: &Node<'_>) -> bool {
        match self.ty(node) {
            Ty::Int
            | Ty::Float
            | Ty::OtherNumeric
            | Ty::Str
            | Ty::Sym
            | Ty::Nil
            | Ty::True
            | Ty::False => true,
            Ty::Array => node
                .as_array_node()
                .unwrap()
                .elements()
                .iter()
                .all(|e| self.prints_as_self(&e)),
            Ty::Hash => hash_elements(node).iter().all(|e| self.prints_as_self(e)),
            Ty::Pair => {
                let pair = node.as_assoc_node().unwrap();
                self.prints_as_self(&pair.key()) && self.prints_as_self(&pair.value())
            }
            Ty::Range => {
                let r = node.as_range_node().unwrap();
                match (r.left(), r.right()) {
                    (Some(l), Some(r)) => self.prints_as_self(&l) && self.prints_as_self(&r),
                    (l, r) => l
                        .iter()
                        .chain(r.iter())
                        .all(|c| matches!(self.ty(c), Ty::Int | Ty::Float)),
                }
            }
            Ty::Other => false,
        }
    }

    fn offending(&self, node: &Node<'_>, emb: &EmbeddedStatementsNode<'_>, lit: Lit) -> bool {
        !self.special_keyword(node)
            && self.prints_as_self(node)
            && !(self.space_literal(node) && self.ends_heredoc_line(node, emb, lit))
            && !(self.ty(node) == Ty::Array && lit.kind == LitKind::Regexp)
    }

    fn special_keyword(&self, node: &Node<'_>) -> bool {
        (self.ty(node) == Ty::Str && self.str_without_begin(node))
            || node.location().as_slice() == b"__LINE__"
    }

    /// `\A[[:space:]]*\z` on a valid `str` value.
    fn space_literal(&self, node: &Node<'_>) -> bool {
        if self.ty(node) != Ty::Str || !self.valid_value(node) {
            return false;
        }
        let value = self.str_value(node);
        match self.enc {
            ValueEncoding::Binary => value.iter().all(|&b| super::util::is_space(b)),
            _ => String::from_utf8_lossy(&value)
                .chars()
                .all(char::is_whitespace),
        }
    }

    fn ends_heredoc_line(
        &self,
        node: &Node<'_>,
        emb: &EmbeddedStatementsNode<'_>,
        lit: Lit,
    ) -> bool {
        if lit.kind != LitKind::Dstr || !lit.heredoc {
            return false;
        }
        let (_, end) = range(&node.location());
        let line_end = super::util::line_end_of(self.src, end);
        let (_, emb_end) = range(&emb.location());
        super::util::column(self.file.source, line_end)
            == super::util::column(self.file.source, emb_end)
    }

    // ---- the expanded value ------------------------------------------

    fn autocorrected_value(&self, node: &Node<'_>) -> Vec<u8> {
        match self.ty(node) {
            Ty::Int => self.int_value(node).into_bytes(),
            Ty::Float => self.float_value(node).into_bytes(),
            Ty::Str => {
                if self.valid_value(node) {
                    escape_string_content(&self.str_value(node))
                } else {
                    strip_quotes(&self.source(node))
                }
            }
            Ty::Sym => {
                let sym = node.as_symbol_node().unwrap();
                let (_, end) = range(&node.location());
                let begin = sym
                    .opening_loc()
                    .map_or(range(&node.location()).0, |o| range(&o).1);
                let end = sym.closing_loc().map_or(end, |c| range(&c).0);
                escape_quotes(&self.text(begin, end))
            }
            Ty::Array => self.array_value(node),
            Ty::Hash => self.hash_value(node),
            Ty::Nil => vec![],
            _ => escape_quotes(&self.source(node)),
        }
    }

    fn array_value(&self, node: &Node<'_>) -> Vec<u8> {
        let array = node.as_array_node().unwrap();
        if !percent_literal(&array) {
            return escape_string_content(&self.source(node));
        }
        let mut s = vec![b'['];
        for (i, e) in array.elements().iter().enumerate() {
            if i > 0 {
                s.extend_from_slice(b", ");
            }
            let value = match &e {
                Node::SymbolNode { .. } => e.as_symbol_node().unwrap().unescaped().to_vec(),
                _ => self.str_value(&e),
            };
            s.extend(self.inspect(&value));
        }
        s.push(b']');
        escape_string_content(&s)
    }

    fn hash_value(&self, node: &Node<'_>) -> Vec<u8> {
        let mut s = vec![b'{'];
        for (i, e) in hash_elements(node).iter().enumerate() {
            if i > 0 {
                s.extend_from_slice(b", ");
            }
            let pair = e.as_assoc_node().unwrap();
            s.extend(self.value_in_hash(&pair.key()));
            s.extend_from_slice(b"=>");
            s.extend(self.value_in_hash(&pair.value()));
        }
        s.push(b'}');
        s
    }

    fn value_in_hash(&self, node: &Node<'_>) -> Vec<u8> {
        match self.ty(node) {
            Ty::Int => self.int_value(node).into_bytes(),
            Ty::Float => self.float_value(node).into_bytes(),
            Ty::Str => escape_string_content(&self.inspect(&self.str_value(node))),
            Ty::Sym => {
                let sym = node.as_symbol_node().unwrap();
                let name = sym.unescaped();
                let inspected = if symname(name, self.enc) {
                    let mut s = vec![b':'];
                    s.extend_from_slice(name);
                    s
                } else {
                    let mut s = vec![b':'];
                    s.extend(self.inspect(name));
                    s
                };
                escape_string_content(&inspected)
            }
            Ty::Array => self.array_value(node),
            Ty::Hash => self.hash_value(node),
            _ => escape_quotes(&self.source(node)),
        }
    }

    // ---- correctable_value -------------------------------------------

    fn correctable_value(
        &self,
        emb: &EmbeddedStatementsNode<'_>,
        node: &Node<'_>,
        lit: Lit,
    ) -> Option<Vec<u8>> {
        let mut value = self.autocorrected_value(node);
        if lit.kind == LitKind::Regexp && lit.slash && value.contains(&b'/') {
            value = special_regexp_chars(&value);
        }
        let (begin, end) = range(&emb.location());
        if self.starts_interpolation_after_hash_sign(begin, end, &value) {
            return None;
        }
        if matches!(self.src.get(end), Some(b'{' | b'@' | b'$')) && unescaped_hash_sign(&value) {
            value.pop();
            value.extend_from_slice(b"\\#");
        }
        if lit.percent_array
            && (value.is_empty() || value.iter().any(|&b| super::util::is_space(b)))
        {
            return None;
        }
        if breaks_delimiters(lit, &value) {
            return None;
        }
        Some(value)
    }

    fn starts_interpolation_after_hash_sign(&self, begin: usize, end: usize, value: &[u8]) -> bool {
        let first = value.first().or_else(|| self.src.get(end));
        if !matches!(first, Some(b'{' | b'@' | b'$')) {
            return false;
        }
        if begin == 0 || self.src[begin - 1] != b'#' {
            return false;
        }
        unescaped_hash_sign(&self.src[..begin])
    }

    // ---- the cop -------------------------------------------------------

    fn on_literal(&mut self, parts: &NodeList<'_>, lit: Lit) {
        let parts: Vec<Node<'_>> = parts.iter().collect();
        for (i, part) in parts.iter().enumerate() {
            if let Some(emb) = part.as_embedded_statements_node() {
                self.on_interpolation(&parts, i, &emb, lit);
            }
        }
    }

    fn on_interpolation(
        &mut self,
        parts: &[Node<'_>],
        i: usize,
        emb: &EmbeddedStatementsNode<'_>,
        lit: Lit,
    ) {
        let Some(node) = final_node(emb) else {
            return;
        };
        if !self.offending(&node, emb, lit) {
            return;
        }
        let Some(value) = self.correctable_value(emb, &node, lit) else {
            return;
        };
        let correct = !self.follows_literal_interpolation(parts, i, lit);
        let (begin, end) = range(&node.location());
        let edits = if correct {
            let (eb, ee) = range(&emb.location());
            let replacement = if self.ty(&node) == Ty::Str && !self.valid_value(&node) {
                strip_quotes(&self.source(&node))
            } else {
                value
            };
            vec![Edit {
                begin: eb,
                end: ee,
                replacement,
                replacement_json: None,
            }]
        } else {
            vec![]
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message: MSG.to_string(),
            begin,
            end,
            correctable: correct,
            edits,
            ..Default::default()
        });
    }

    fn follows_literal_interpolation(&self, parts: &[Node<'_>], i: usize, lit: Lit) -> bool {
        let Some(prev) = i
            .checked_sub(1)
            .and_then(|j| parts[j].as_embedded_statements_node())
        else {
            return false;
        };
        let Some(node) = final_node(&prev) else {
            return false;
        };
        if !self.offending(&node, &prev, lit) {
            return false;
        }
        self.correctable_value(&prev, &node, lit)
            .is_some_and(|v| v.is_empty() || v.ends_with(b"#"))
    }
}

fn hash_elements<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    if let Some(h) = node.as_hash_node() {
        h.elements().iter().collect()
    } else if let Some(h) = node.as_keyword_hash_node() {
        h.elements().iter().collect()
    } else {
        vec![]
    }
}

fn percent_literal(array: &ArrayNode<'_>) -> bool {
    array
        .opening_loc()
        .is_some_and(|o| o.as_slice().starts_with(b"%"))
}

/// `escape_string_content`: `gsub(/[\\"]|#(?=[@{$])/, '\\\\\&')`.
fn escape_string_content(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    for (i, &b) in s.iter().enumerate() {
        let escape = match b {
            b'\\' | b'"' => true,
            b'#' => matches!(s.get(i + 1), Some(b'@' | b'{' | b'$')),
            _ => false,
        };
        if escape {
            out.push(b'\\');
        }
        out.push(b);
    }
    out
}

/// `gsub('"', '\"')`.
fn escape_quotes(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    for &b in s {
        if b == b'"' {
            out.push(b'\\');
        }
        out.push(b);
    }
    out
}

/// `delete_prefix('"').delete_suffix('"')`.
fn strip_quotes(s: &[u8]) -> Vec<u8> {
    let s = s.strip_prefix(b"\"").unwrap_or(s);
    s.strip_suffix(b"\"").unwrap_or(s).to_vec()
}

/// `handle_special_regexp_chars`: `gsub(%r{(\\*)/})` with
/// `2 * ((n + 1) / 4) + 1` backslashes.
fn special_regexp_chars(value: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(value.len());
    let mut last = 0;
    for (j, &b) in value.iter().enumerate() {
        if b != b'/' {
            continue;
        }
        let run = value[last..j]
            .iter()
            .rev()
            .take_while(|&&c| c == b'\\')
            .count();
        out.extend_from_slice(&value[last..j - run]);
        let needed = 2 * ((run + 1) / 4) + 1;
        out.extend(std::iter::repeat_n(b'\\', needed));
        out.push(b'/');
        last = j + 1;
    }
    out.extend_from_slice(&value[last..]);
    out
}

/// `unescaped_hash_sign?`: ends with a `#` preceded by an even number of
/// backslashes.
fn unescaped_hash_sign(text: &[u8]) -> bool {
    let Some(rest) = text.strip_suffix(b"#") else {
        return false;
    };
    rest.iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 0
}

fn breaks_delimiters(lit: Lit, value: &[u8]) -> bool {
    let Some((opening, closing)) = lit.delims else {
        return false;
    };
    if opening != closing {
        let mut depth: i64 = 0;
        for &b in value {
            if b == opening {
                depth += 1;
            }
            if b == closing {
                depth -= 1;
            }
            if depth < 0 {
                return true;
            }
        }
        return depth != 0;
    }
    let escaped = closing == b'"'
        || (closing == b'/' && !lit.percent_array && lit.kind == LitKind::Regexp && lit.slash);
    !escaped && value.contains(&closing)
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

/// Ruby's `Float#to_s`.
fn float_to_s(v: f64) -> String {
    if v.is_nan() {
        return "NaN".to_string();
    }
    let sign = if v.is_sign_negative() { "-" } else { "" };
    if v.is_infinite() {
        return format!("{sign}Infinity");
    }
    let e = format!("{:e}", v.abs());
    let (mant, exp) = e.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let decpt = exp + 1;
    let body = if decpt > 0 && decpt < 16 {
        let decpt = decpt as usize;
        if decpt >= digits.len() {
            format!("{digits}{}.0", "0".repeat(decpt - digits.len()))
        } else {
            format!("{}.{}", &digits[..decpt], &digits[decpt..])
        }
    } else if decpt <= 0 && decpt > -4 {
        format!("0.{}{digits}", "0".repeat((-decpt) as usize))
    } else {
        let rest = if digits.len() > 1 { &digits[1..] } else { "0" };
        format!("{}.{rest}e{:+03}", &digits[..1], decpt - 1)
    };
    format!("{sign}{body}")
}

/// Whether Ruby's `Encoding.default_external` is UTF-8 (otherwise
/// US-ASCII); a private copy of `Style/StringLiterals`' helper.
fn utf8_external() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("external"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

/// Whether `String#inspect` prints the character as is: `[[:print:]]`,
/// and only ASCII when the external encoding is not UTF-8.
fn printable(c: char, utf8_external: bool) -> bool {
    (utf8_external || c.is_ascii()) && crate::unicode::is_print(c)
}

/// Ruby's `String#inspect` for a UTF-8 string, invalid bytes as `\xNN`.
fn utf8_inspect(s: &[u8], utf8_external: bool) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for chunk in s.utf8_chunks() {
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
                c if printable(c, utf8_external) => out.push(c),
                c if (c as u32) > 0xffff => out.push_str(&format!("\\u{{{:X}}}", c as u32)),
                c => out.push_str(&format!("\\u{:04X}", c as u32)),
            }
        }
        for b in chunk.invalid() {
            out.push_str(&format!("\\x{b:02X}"));
        }
    }
    out.push('"');
    out
}

/// Ruby's `String#inspect` for an ASCII-8BIT string.
fn binary_inspect(s: &[u8]) -> String {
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
    out
}

/// `rb_str_symname_p`: whether `Symbol#inspect` prints the name bare.
fn symname(name: &[u8], enc: ValueEncoding<'_>) -> bool {
    let utf8 = utf8_external();
    if name.contains(&0) {
        return false;
    }
    match enc {
        ValueEncoding::Binary => {
            if !name.iter().all(|&b| (0x20..=0x7e).contains(&b)) {
                return false;
            }
        }
        _ => {
            let Ok(s) = std::str::from_utf8(name) else {
                return false;
            };
            if !s.chars().all(|c| printable(c, utf8)) {
                return false;
            }
        }
    }
    symname_type(name)
}

/// `rb_enc_symname_type(..., IDSET_ATTRSET_FOR_SYNTAX) != -1`.
fn symname_type(name: &[u8]) -> bool {
    #[derive(PartialEq)]
    enum Id {
        Local,
        Global,
        Instance,
        Class,
    }
    let Some(&first) = name.first() else {
        return false;
    };
    let at = |i: usize| name.get(i).copied();
    let (ty, start) = match first {
        b'$' => {
            if special_global_name(&name[1..]) {
                return true;
            }
            (Id::Global, 1)
        }
        b'@' => {
            if at(1) == Some(b'@') {
                (Id::Class, 2)
            } else {
                (Id::Instance, 1)
            }
        }
        b'<' => {
            let m = match (at(1), at(2)) {
                (Some(b'<'), _) => 2,
                (Some(b'='), Some(b'>')) => 3,
                (Some(b'='), _) => 2,
                _ => 1,
            };
            return m == name.len();
        }
        b'>' => {
            let m = if matches!(at(1), Some(b'>' | b'=')) {
                2
            } else {
                1
            };
            return m == name.len();
        }
        b'=' => {
            let m = match (at(1), at(2)) {
                (Some(b'~'), _) => 2,
                (Some(b'='), Some(b'=')) => 3,
                (Some(b'='), _) => 2,
                _ => return false,
            };
            return m == name.len();
        }
        b'*' => {
            let m = if at(1) == Some(b'*') { 2 } else { 1 };
            return m == name.len();
        }
        b'+' | b'-' => {
            let m = if at(1) == Some(b'@') { 2 } else { 1 };
            return m == name.len();
        }
        b'|' | b'^' | b'&' | b'/' | b'%' | b'~' | b'`' => return name.len() == 1,
        b'[' if at(1) == Some(b']') => {
            let m = if at(2) == Some(b'=') { 3 } else { 2 };
            return m == name.len();
        }
        b'!' => {
            if name.len() == 1 {
                return true;
            }
            return matches!(at(1), Some(b'=' | b'~')) && name.len() == 2;
        }
        _ => (Id::Local, 0),
    };
    let ident = |b: u8| b == b'_' || b.is_ascii_alphanumeric() || !b.is_ascii();
    let mut m = start;
    match at(m) {
        Some(b) if b == b'_' || b.is_ascii_alphabetic() || !b.is_ascii() => {}
        _ => return false,
    }
    while m < name.len() && ident(name[m]) {
        m += 1;
    }
    if m == name.len() {
        return true;
    }
    match name[m] {
        b'?' | b'!' => ty == Id::Local && m + 1 == name.len(),
        b'=' => ty == Id::Local && m + 1 == name.len(),
        _ => false,
    }
}

/// `is_special_global_name` on the name after `$`.
fn special_global_name(rest: &[u8]) -> bool {
    let Some(&first) = rest.first() else {
        return false;
    };
    if b"~*$?!@/\\;,.=:<>\"&`'+0".contains(&first) {
        return rest.len() == 1;
    }
    if first == b'-' {
        let Some(&next) = rest.get(1) else {
            return false;
        };
        if next == b'_' || next.is_ascii_alphanumeric() {
            return rest.len() == 2;
        }
        if !next.is_ascii() {
            let len = std::str::from_utf8(&rest[1..])
                .ok()
                .and_then(|s| s.chars().next())
                .map_or(1, char::len_utf8);
            return rest.len() == 1 + len;
        }
        return rest.len() == 1;
    }
    first.is_ascii_digit() && rest.iter().all(u8::is_ascii_digit)
}

/// The `Lit` of an element of a `%W`/`%I` array (`kind` set by the caller),
/// if `node` is such an array.
fn percent_array_lit(node: &ArrayNode<'_>) -> Option<Lit> {
    let (Some(open), Some(close)) = (node.opening_loc(), node.closing_loc()) else {
        return None;
    };
    if !open.as_slice().starts_with(b"%") {
        return None;
    }
    Some(Lit {
        kind: LitKind::Dstr,
        heredoc: false,
        slash: false,
        delims: delims(&open, &close),
        percent_array: true,
    })
}

impl Checker<'_, '_> {
    fn on_interpolated_string(&mut self, node: &InterpolatedStringNode<'_>) {
        let heredoc = node
            .opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"<<"));
        let d = match (node.opening_loc(), node.closing_loc()) {
            (Some(o), Some(c)) if !heredoc => delims(&o, &c),
            _ => None,
        };
        let lit = Lit {
            kind: LitKind::Dstr,
            heredoc,
            slash: false,
            delims: d,
            percent_array: false,
        };
        self.on_literal(&node.parts(), lit);
    }

    fn on_interpolated_symbol(&mut self, node: &InterpolatedSymbolNode<'_>) {
        let d = match (node.opening_loc(), node.closing_loc()) {
            (Some(o), Some(c)) => delims(&o, &c),
            _ => None,
        };
        let lit = Lit {
            kind: LitKind::Dsym,
            heredoc: false,
            slash: false,
            delims: d,
            percent_array: false,
        };
        self.on_literal(&node.parts(), lit);
    }

    fn on_interpolated_x_string(&mut self, node: &InterpolatedXStringNode<'_>) {
        let open = node.opening_loc();
        let d = if open.as_slice().starts_with(b"<<") {
            None
        } else {
            delims(&open, &node.closing_loc())
        };
        let lit = Lit {
            kind: LitKind::Xstr,
            heredoc: false,
            slash: false,
            delims: d,
            percent_array: false,
        };
        self.on_literal(&node.parts(), lit);
    }

    fn on_interpolated_regexp(&mut self, node: &InterpolatedRegularExpressionNode<'_>) {
        let open = node.opening_loc();
        let lit = Lit {
            kind: LitKind::Regexp,
            heredoc: false,
            slash: open.as_slice() == b"/",
            delims: delims(&open, &node.closing_loc()),
            percent_array: false,
        };
        self.on_literal(&node.parts(), lit);
    }

    fn on_interpolated_match_last_line(&mut self, node: &InterpolatedMatchLastLineNode<'_>) {
        let open = node.opening_loc();
        let lit = Lit {
            kind: LitKind::Regexp,
            heredoc: false,
            slash: open.as_slice() == b"/",
            delims: delims(&open, &node.closing_loc()),
            percent_array: false,
        };
        self.on_literal(&node.parts(), lit);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floats_print_as_ruby() {
        let cases = [
            (1e20, "1.0e+20"),
            (1e16, "1.0e+16"),
            (1e15, "1.0e+15"),
            (1e14, "100000000000000.0"),
            (123456789012345.6, "123456789012345.6"),
            (0.0001, "0.0001"),
            (0.00001, "1.0e-05"),
            (1.5e-5, "1.5e-05"),
            (-0.0, "-0.0"),
            (0.0, "0.0"),
            (f64::INFINITY, "Infinity"),
            (2.5, "2.5"),
            (100.0, "100.0"),
            (0.1 + 0.2, "0.30000000000000004"),
            (5e-324, "5.0e-324"),
            (1.7976931348623157e308, "1.7976931348623157e+308"),
            (0.00125, "0.00125"),
            (-12.0, "-12.0"),
        ];
        for (v, s) in cases {
            assert_eq!(float_to_s(v), s, "{v:e}");
        }
    }

    #[test]
    fn integers_print_in_decimal() {
        assert_eq!(int_to_s(false, &[0]), "0");
        assert_eq!(int_to_s(true, &[16]), "-16");
        assert_eq!(int_to_s(false, &[0, 1]), "4294967296");
        assert_eq!(
            int_to_s(false, &[0, 0, 0, 1]),
            "79228162514264337593543950336"
        );
        assert_eq!(int_to_s(false, &[1_000_000_000]), "1000000000");
    }

    #[test]
    fn symbols_inspect_as_ruby() {
        let bare = [
            "a?", "A=", "@a", "@@a", "$a", "$1", "$-w", "$~", "[]=", "!", "a=", "+@", "<=>", "===",
            "A?", "_", "!=", "!~", "=~", "**", "<<", ">=", "[]", "`", "a_1",
        ];
        for s in bare {
            assert!(symname_type(s.as_bytes()), "{s}");
        }
        let quoted = [
            "a b", "a?=", "@1", "!a", "=", "@a=", "$a=", "9a", "a-b", "&&", "=>", "$-", "$12a",
            "a!=", "[]?", "", "$-ab", "@", "@@", "$", "a\nb", "@a?",
        ];
        for s in quoted {
            assert!(!symname_type(s.as_bytes()), "{s}");
        }
    }

    #[test]
    fn strings_inspect_as_ruby() {
        assert_eq!(utf8_inspect(b"\x7f", false), "\"\\u007F\"");
        assert_eq!(utf8_inspect(b"\xff\xfea", false), "\"\\xFF\\xFEa\"");
        assert_eq!(utf8_inspect(b"\x1b\x00", false), "\"\\e\\u0000\"");
        assert_eq!(utf8_inspect("é#{".as_bytes(), false), "\"\\u00E9\\#{\"");
        assert_eq!(utf8_inspect("é".as_bytes(), true), "\"é\"");
    }

    #[test]
    fn regexp_slashes() {
        assert_eq!(special_regexp_chars(b"a/b"), b"a\\/b");
        assert_eq!(special_regexp_chars(b"\\\\\\/"), b"\\\\\\/");
        assert_eq!(special_regexp_chars(b"\\\\/"), b"\\/");
    }
}
