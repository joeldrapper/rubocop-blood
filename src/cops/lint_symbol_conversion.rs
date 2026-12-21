//! `Lint/SymbolConversion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has three callbacks:
//!
//! * `on_send` (no `on_csend`) for `to_sym`/`intern` with a receiver that is
//!   a `str`/`sym` (correction `value.to_sym.inspect`) or a non-heredoc `dstr`
//!   (`:"<source inside the quotes>"` when `loc.begin` is `"`, else
//!   `:"<value>"`). The offense covers the `send`.
//! * `on_sym` for every symbol: unless properly quoted, in an `alias`, in a
//!   `%i`/`%I` array, it flags it; a hash key (`SymbolHelp#hash_key?`) goes
//!   through `correct_hash_key` instead.
//! * `on_hash` (`EnforcedStyle: consistent` only), which may `ignore_node`
//!   every symbol key and flag unquoted ones.
//!
//! Parser-vs-Prism mapping:
//!
//! * `send` = a CallNode without `&.`; its range is `util::send_range` (no
//!   literal block). Parser also visits the `send` an operator assignment
//!   wraps (`"a".to_sym += 1`, `||=`, `&&=`): Prism's `Call*WriteNode`, whose
//!   `send` runs from the receiver to the selector.
//! * `str` = a StringNode on one physical line (a line continuation in an
//!   interpolating literal stays one line), a `?a` character, a heredoc with
//!   exactly one body line, and `__FILE__` (SourceFileNode, value the file
//!   path). Any other StringNode (several lines, an empty `%()`, a heredoc
//!   with zero or several lines) is a `dstr`, as is every
//!   InterpolatedStringNode (adjacent literals included: no `loc.begin`).
//!   `heredoc?` = the opening starts with `<<`. A `dstr`'s `value` joins its
//!   children's values, an interpolation (`#{}`) by its source and `#@a`
//!   by the variable's source (`@a`).
//! * `sym` = a SymbolNode with a non-empty value on one physical line; an
//!   empty or multi-line one is a `dsym` (never seen by `on_sym`, never a
//!   `sym` key). A label's `sym` excludes the label's `:` (Prism's closing
//!   `:`/`":`).
//! * `pair` = an AssocNode of a HashNode/KeywordHashNode (Parser `hash`) or
//!   of a HashPatternNode; in a hash pattern, `foo:` without a value is a
//!   `match_var`, so its symbol does not exist in Parser. `colon?` = no
//!   `=>` operator; `value_omission?` = the pair's source ends with `:`.
//! * `hash_key?` compares with `==` (structural equality), so a value equal
//!   to its key (`{ :'a' => :'a' }`) is treated as a key too, as upstream
//!   does.
//! * `alias` = AliasMethodNode; `%i`/`%I` = an ArrayNode opened by `%`.
//!
//! `Symbol#inspect` is Ruby's: bare when `rb_str_symname_p` holds, else
//! `:` and `String#inspect` (which escapes non-ASCII characters when the
//! external encoding is not UTF-8). `to_sym` of an invalid UTF-8 value
//! raises `EncodingError` in upstream; that is reported as a cop error.

use super::nodes::Kind;
use super::style_string_literals::{ValueEncoding, line_chunks};
use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use ruby_prism::{AssocNode, Location, Node, NodeList, StringNode, SymbolNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/SymbolConversion";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SymbolConversion),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), EnforcedStyle consistent, edge cases (encodings, CRLF, heredocs, percent literals), autocorrect -a/-A",
};

const MSG_CONSISTENCY_PREFIX: &str = "Symbol hash key should be quoted for consistency; use `";

pub struct SymbolConversion;

struct Configured {
    consistent: bool,
}

impl super::NativeCop for SymbolConversion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let consistent = match cop_config.str("EnforcedStyle") {
            None | Some("strict") => false,
            Some("consistent") => true,
            Some(other) => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        Ok(Box::new(Configured { consistent }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            file,
            src: &file.source.raw,
            enc: ValueEncoding::of(file.source),
            consistent: self.consistent,
            ignored: HashSet::new(),
            seen: HashSet::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        let mut skip_until = 0;
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::SymbolNode,
            Kind::HashNode,
            Kind::KeywordHashNode,
            Kind::AssocNode,
        ]) {
            if id < skip_until {
                continue;
            }
            if let Some(end) = c.on_node(nodes, id) {
                skip_until = end;
            }
        }
        c.offenses
    }
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// A `to_sym`/`intern` receiver, as Parser types it.
enum Receiver {
    /// `str` or `sym`, with its value.
    Value(Vec<u8>),
    /// A non-heredoc `dstr`: whether `loc.begin` is `"`, and the node.
    Dstr(bool),
}

/// The Parser parent of a `sym`, as far as `on_sym` asks.
#[derive(Clone, Copy)]
enum Parent {
    Other,
    /// A `pair`: whether the symbol is `==` to the pair's first child,
    /// `colon?`, and the pair's range.
    Pair {
        first_child: bool,
        colon: bool,
    },
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    enc: ValueEncoding<'a>,
    consistent: bool,
    /// Start offsets of symbols `ignore_node`d by `on_hash`.
    ignored: HashSet<usize>,
    /// Upstream drops a second offense at an already reported range.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    // ---- Parser shapes --------------------------------------------------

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

    /// The Parser `sym`'s range: a label's excludes its `:`.
    fn sym_range(s: &SymbolNode<'_>) -> (usize, usize) {
        let (b, mut e) = range(&s.location());
        if s.closing_loc()
            .is_some_and(|c| c.as_slice().ends_with(b":"))
        {
            e -= 1;
        }
        (b, e)
    }

    // ---- source and values ----------------------------------------------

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

    /// A literal's value as upstream's Ruby string holds it.
    fn value(&self, unescaped: &[u8], content: &Location<'_>) -> Vec<u8> {
        if let ValueEncoding::Transcoded(source) = self.enc
            && !unescaped.is_ascii()
        {
            let (cb, ce) = range(content);
            if &self.src[cb..ce] == unescaped {
                return source.text(cb, ce).into_owned().into_bytes();
            }
            // Parser unescapes the buffer's UTF-8 text: literal characters
            // arrive transcoded, while escape bytes (`\x81`, `\202`) stay raw
            // in the UTF-8 string, which `to_sym` may then reject.
            if let Some(v) = segment_value(source, &self.src[cb..ce], unescaped) {
                return v;
            }
            return String::from_utf8_lossy(unescaped).into_owned().into_bytes();
        }
        unescaped.to_vec()
    }

    fn sym_value(&self, s: &SymbolNode<'_>) -> Vec<u8> {
        self.value(s.unescaped(), &s.content_loc())
    }

    /// `DstrNode#value` (and `StrNode#value` of its `str` children).
    fn dstr_value(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        match node {
            Node::StringNode { .. } => {
                let s = node.as_string_node().unwrap();
                out.extend(self.value(s.unescaped(), &s.content_loc()));
            }
            Node::InterpolatedStringNode { .. } => {
                for part in node.as_interpolated_string_node().unwrap().parts().iter() {
                    self.dstr_value(&part, out);
                }
            }
            Node::EmbeddedVariableNode { .. } => {
                let v = node.as_embedded_variable_node().unwrap().variable();
                let (b, e) = range(&v.location());
                out.extend(self.text(b, e));
            }
            _ => {
                let (b, e) = range(&node.location());
                out.extend(self.text(b, e));
            }
        }
    }

    /// `Symbol#inspect` of a symbol named `name`. `forced_utf8`: the literal
    /// has a `\u` escape, which makes its value UTF-8 even in a binary source.
    fn sym_inspect(&self, name: &[u8], forced_utf8: bool) -> Vec<u8> {
        let enc = if forced_utf8 && matches!(self.enc, ValueEncoding::Binary) {
            ValueEncoding::Utf8
        } else {
            self.enc
        };
        let mut s = vec![b':'];
        if symname(name, enc) {
            s.extend_from_slice(name);
        } else {
            match enc {
                // An ASCII-only symbol is US-ASCII, whose inspect escapes
                // control bytes as `\xNN`, as ASCII-8BIT's does.
                _ if name.is_ascii() => s.extend(binary_inspect(name).into_bytes()),
                ValueEncoding::Binary => s.extend(binary_inspect(name).into_bytes()),
                _ => s.extend(utf8_inspect(name, utf8_external()).into_bytes()),
            }
        }
        s
    }

    // ---- offenses ---------------------------------------------------------

    /// Text for the message, and its state: a binary source's bytes (unless
    /// a `\u` escape made the value UTF-8) as upstream's `format` quotes
    /// them.
    fn shown(&self, bytes: &[u8], forced_utf8: bool) -> (String, Option<State>) {
        if matches!(self.enc, ValueEncoding::Binary) && !forced_utf8 && !bytes.is_ascii() {
            return (crate::rstring::spell(bytes), Some(State::FORMATTED_BINARY));
        }
        (String::from_utf8_lossy(bytes).into_owned(), None)
    }

    fn add(
        &mut self,
        begin: usize,
        end: usize,
        (message, message_state): (String, Option<State>),
        correction: Vec<u8>,
    ) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        let edit = Edit {
            begin,
            end,
            replacement: correction,
            replacement_json: None,
        };
        self.offenses.push(
            offense(
                COP_NAME,
                Severity::Warning,
                message,
                begin,
                end,
                Some(vec![edit]),
            )
            .with_message_state(message_state),
        );
    }

    fn register(
        &mut self,
        begin: usize,
        end: usize,
        correction: Vec<u8>,
        shown: &[u8],
        forced_utf8: bool,
    ) {
        let (shown, state) = self.shown(shown, forced_utf8);
        let message = format!("Unnecessary symbol conversion; use `{shown}` instead.");
        self.add(begin, end, (message, state), correction);
    }

    // ---- on_send ------------------------------------------------------------

    fn receiver(&self, node: &Node<'_>) -> Option<Receiver> {
        match node {
            Node::StringNode { .. } => {
                let s = node.as_string_node().unwrap();
                if self.string_is_str(&s) {
                    return Some(Receiver::Value(self.value(s.unescaped(), &s.content_loc())));
                }
                let open = s.opening_loc().map(|o| o.as_slice());
                if open.is_some_and(|o| o.starts_with(b"<<")) {
                    return None;
                }
                Some(Receiver::Dstr(open == Some(b"\"")))
            }
            Node::SourceFileNode { .. } => Some(Receiver::Value(
                self.file.path.to_string_lossy().into_owned().into_bytes(),
            )),
            Node::SymbolNode { .. } => {
                let s = node.as_symbol_node().unwrap();
                self.symbol_is_sym(&s)
                    .then(|| Receiver::Value(self.sym_value(&s)))
            }
            Node::InterpolatedStringNode { .. } => {
                let open = node
                    .as_interpolated_string_node()
                    .unwrap()
                    .opening_loc()
                    .map(|o| o.as_slice());
                if open.is_some_and(|o| o.starts_with(b"<<")) {
                    return None;
                }
                Some(Receiver::Dstr(open == Some(b"\"")))
            }
            _ => None,
        }
    }

    /// `to_sym` of `value`: `Err` where Ruby raises `EncodingError`.
    fn to_sym_ok(&self, value: &[u8], send_begin: usize) -> bool {
        if matches!(self.enc, ValueEncoding::Binary) || std::str::from_utf8(value).is_ok() {
            return true;
        }
        let (line, col) = self.file.source.line_index().line_col(send_begin);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(col as u64),
            class: "EncodingError".to_string(),
            message: format!(
                "invalid symbol in encoding UTF-8 :{}",
                utf8_inspect(value, utf8_external())
            ),
        });
        false
    }

    fn on_send(&mut self, name: &[u8], receiver: Option<Node<'_>>, begin: usize, end: usize) {
        if name != b"to_sym" && name != b"intern" {
            return;
        }
        let Some(receiver) = receiver else {
            return;
        };
        let mut forced = false;
        let correction = match self.receiver(&receiver) {
            None => return,
            Some(Receiver::Value(value)) => {
                if !self.to_sym_ok(&value, begin) {
                    return;
                }
                forced = receiver
                    .as_string_node()
                    .is_some_and(|s| s.is_forced_utf8_encoding())
                    || receiver
                        .as_symbol_node()
                        .is_some_and(|s| s.is_forced_utf8_encoding());
                self.sym_inspect(&value, forced)
            }
            Some(Receiver::Dstr(true)) => {
                let (b, e) = range(&receiver.location());
                let source = self.text(b, e);
                let mut s = b":\"".to_vec();
                s.extend_from_slice(&source[1..source.len() - 1]);
                s.push(b'"');
                s
            }
            Some(Receiver::Dstr(false)) => {
                let mut value = vec![];
                self.dstr_value(&receiver, &mut value);
                if !self.to_sym_ok(&value, begin) {
                    return;
                }
                let mut s = b":\"".to_vec();
                s.extend(value);
                s.push(b'"');
                s
            }
        };
        self.register(begin, end, correction.clone(), &correction, forced);
    }

    // ---- on_sym ---------------------------------------------------------------

    /// `properly_quoted?(source, value)`.
    fn properly_quoted(&self, source: &[u8], value: &[u8]) -> bool {
        if !self.consistent
            && (!source.iter().any(|&b| b == b'\'' || b == b'"') || value.ends_with(b"="))
        {
            return true;
        }
        if source == value {
            return true;
        }
        let mut alt = Vec::with_capacity(source.len());
        for &b in source {
            match b {
                b'"' => alt.extend_from_slice(b"\\\""),
                b'\'' => alt.push(b'"'),
                b => alt.push(b),
            }
        }
        alt == value
    }

    /// `requires_quotes?`: the inspected name matches `/^:".*?"|=$/`.
    fn requires_quotes(&self, s: &SymbolNode<'_>) -> bool {
        let inspected = self.sym_inspect(&self.sym_value(s), s.is_forced_utf8_encoding());
        (inspected.starts_with(b":\"") && inspected[2..].contains(&b'"'))
            || inspected.ends_with(b"=")
    }

    fn on_sym(&mut self, s: &SymbolNode<'_>, parent: Parent) {
        if !self.symbol_is_sym(s) {
            return;
        }
        let (b, e) = Self::sym_range(s);
        if self.ignored.contains(&b) {
            return;
        }
        let value = self.sym_value(s);
        let inspected = self.sym_inspect(&value, s.is_forced_utf8_encoding());
        let source = self.text(b, e);
        if self.properly_quoted(&source, &inspected) {
            return;
        }
        match parent {
            Parent::Pair {
                first_child: true,
                colon,
            } => self.correct_hash_key(s, colon),
            _ => self.register(
                b,
                e,
                inspected.clone(),
                &inspected,
                s.is_forced_utf8_encoding(),
            ),
        }
    }

    fn correct_hash_key(&mut self, s: &SymbolNode<'_>, colon: bool) {
        let value = self.sym_value(s);
        if !starts_alnum(&value) {
            return;
        }
        let mut correction = self.sym_inspect(&value, s.is_forced_utf8_encoding());
        if colon {
            correction.remove(0);
        }
        let (b, e) = Self::sym_range(s);
        let source = self.text(b, e);
        if self.properly_quoted(&source, &correction) {
            return;
        }
        let mut shown = correction.clone();
        if colon {
            shown.push(b':');
        }
        self.register(b, e, correction, &shown, s.is_forced_utf8_encoding());
    }

    // ---- on_hash --------------------------------------------------------------

    fn on_hash(&mut self, elements: &NodeList<'_>) {
        if !self.consistent {
            return;
        }
        let pairs: Vec<AssocNode<'_>> = elements.iter().filter_map(|e| e.as_assoc_node()).collect();
        let keys: Vec<(SymbolNode<'_>, &AssocNode<'_>)> = pairs
            .iter()
            .filter_map(|p| {
                p.key()
                    .as_symbol_node()
                    .filter(|s| self.symbol_is_sym(s))
                    .map(|s| (s, p))
            })
            .collect();
        if keys.iter().any(|(k, _)| self.requires_quotes(k)) {
            for (key, pair) in &keys {
                let (b, e) = Self::sym_range(key);
                self.ignored.insert(b);
                if self.requires_quotes(key) {
                    continue;
                }
                if pair.location().as_slice().ends_with(b":") {
                    continue;
                }
                let mut correction = b"\"".to_vec();
                correction.extend(self.sym_value(key));
                correction.push(b'"');
                let source = self.text(b, e);
                if self.properly_quoted(&source, &correction) {
                    continue;
                }
                let (shown, state) = self.shown(&correction, key.is_forced_utf8_encoding());
                let message = format!("{MSG_CONSISTENCY_PREFIX}{shown}:` instead.");
                self.add(b, e, (message, state), correction);
            }
        } else {
            for (key, pair) in &keys {
                self.correct_hash_key(key, pair.operator_loc().is_none());
            }
        }
    }

    /// A symbol that is the key or the value of `pair`.
    fn on_pair_sym(&mut self, pair: &AssocNode<'_>, sym: &SymbolNode<'_>, is_key: bool) {
        let colon = pair.operator_loc().is_none();
        if is_key {
            self.on_sym(
                sym,
                Parent::Pair {
                    first_child: true,
                    colon,
                },
            );
            return;
        }
        let key = pair.key();
        let key_sym = key.as_symbol_node().filter(|k| self.symbol_is_sym(k));
        let first_child = key_sym
            .is_some_and(|k| self.symbol_is_sym(sym) && self.sym_value(&k) == self.sym_value(sym));
        self.on_sym(sym, Parent::Pair { first_child, colon });
    }

    /// The old walk's callbacks, at one node of the shared walk. Returns
    /// the end of a subtree it skipped (a `match_var` pair of a hash pattern).
    fn on_node(&mut self, nodes: &super::nodes::NodeIndex<'_>, id: u32) -> Option<u32> {
        let node = nodes.node(id);
        match node {
            Node::CallNode { .. } => {
                let node = node.as_call_node().unwrap();
                if !node.is_safe_navigation() {
                    let (b, e) = send_range(&node);
                    self.on_send(node.name().as_slice(), node.receiver(), b, e);
                }
            }
            Node::CallOperatorWriteNode { .. } => {
                let node = node.as_call_operator_write_node().unwrap();
                if !node.is_safe_navigation()
                    && let Some(m) = node.message_loc()
                {
                    let b = node.location().start() as usize;
                    self.on_send(
                        node.read_name().as_slice(),
                        node.receiver(),
                        b,
                        m.end() as usize,
                    );
                }
            }
            Node::CallOrWriteNode { .. } => {
                let node = node.as_call_or_write_node().unwrap();
                if !node.is_safe_navigation()
                    && let Some(m) = node.message_loc()
                {
                    let b = node.location().start() as usize;
                    self.on_send(
                        node.read_name().as_slice(),
                        node.receiver(),
                        b,
                        m.end() as usize,
                    );
                }
            }
            Node::CallAndWriteNode { .. } => {
                let node = node.as_call_and_write_node().unwrap();
                if !node.is_safe_navigation()
                    && let Some(m) = node.message_loc()
                {
                    let b = node.location().start() as usize;
                    self.on_send(
                        node.read_name().as_slice(),
                        node.receiver(),
                        b,
                        m.end() as usize,
                    );
                }
            }
            Node::SymbolNode { .. } => {
                let sym = node.as_symbol_node().unwrap();
                match nodes.parent_node(id) {
                    // `alias` arguments are skipped; interpolated ones hold
                    // no `sym` Parser would visit outside their
                    // interpolations.
                    Some(Node::AliasMethodNode { .. }) => {}
                    // So are the symbols of `%i[]`.
                    Some(p @ Node::ArrayNode { .. })
                        if p.as_array_node()
                            .unwrap()
                            .opening_loc()
                            .is_some_and(|o| o.as_slice().starts_with(b"%")) => {}
                    Some(p @ Node::AssocNode { .. }) => {
                        // The key is the pair's first child.
                        let is_key = nodes.parent(id) == Some(id - 1);
                        self.on_pair_sym(&p.as_assoc_node().unwrap(), &sym, is_key);
                    }
                    _ => self.on_sym(&sym, Parent::Other),
                }
            }
            Node::HashNode { .. } => {
                self.on_hash(&node.as_hash_node().unwrap().elements());
            }
            Node::KeywordHashNode { .. } => {
                self.on_hash(&node.as_keyword_hash_node().unwrap().elements());
            }
            Node::AssocNode { .. } => {
                // `in {foo:}` is a `match_var` in Parser: no `sym`.
                if matches!(nodes.parent_node(id), Some(Node::HashPatternNode { .. }))
                    && node
                        .as_assoc_node()
                        .unwrap()
                        .value()
                        .as_implicit_node()
                        .is_some()
                {
                    return Some(nodes.subtree(id).end);
                }
            }
            _ => {}
        }
        None
    }
}

/// `value.to_s.match?(/\A[a-z0-9_]/i)`; Onigmo's case folding also maps
/// the Kelvin sign and the long s onto `k`/`s`.
fn starts_alnum(value: &[u8]) -> bool {
    match value.first() {
        Some(&b) if b.is_ascii_alphanumeric() || b == b'_' => true,
        _ => value.starts_with("\u{212A}".as_bytes()) || value.starts_with("\u{017F}".as_bytes()),
    }
}

// ---- Ruby's `Symbol#inspect` ---------------------------------------------
//
// Private copies of `Lint/LiteralInInterpolation`'s helpers.

/// Whether Ruby's `Encoding.default_external` is UTF-8 (otherwise
/// US-ASCII).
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

/// The value Parser gives a literal with escapes in a transcoded source:
/// literal runs of `src` decoded from the source encoding, escape output
/// bytes (taken from Prism's `unescaped`) kept as they are. `None` when the
/// escapes can't be lined up with `unescaped`.
pub(crate) fn segment_value(
    source: &crate::source::SourceFile,
    src: &[u8],
    unescaped: &[u8],
) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(unescaped.len());
    let (mut i, mut u) = (0, 0);
    while i < src.len() {
        if src[i] != b'\\' {
            let start = i;
            while i < src.len() && src[i] != b'\\' {
                i += source.char_len_at(src, i);
            }
            i = i.min(src.len());
            // Prism's value (like Parser's buffer) has every CRLF as LF.
            let raw = &src[start..i];
            let mut run = Vec::with_capacity(raw.len());
            for (k, &b) in raw.iter().enumerate() {
                if !(b == b'\r' && raw.get(k + 1) == Some(&b'\n')) {
                    run.push(b);
                }
            }
            if unescaped.get(u..u + run.len())? != run.as_slice() {
                return None;
            }
            out.extend_from_slice(source.decode_bytes(&run).as_bytes());
            u += run.len();
            continue;
        }
        // `\` before a non-ASCII character escapes that character itself.
        if src.get(i + 1).is_some_and(|b| !b.is_ascii()) {
            let len = source.char_len_at(src, i + 1);
            let ch = src.get(i + 1..i + 1 + len)?;
            if unescaped.get(u..u + len)? != ch {
                return None;
            }
            out.extend_from_slice(source.decode_bytes(ch).as_bytes());
            i += 1 + len;
            u += len;
            continue;
        }
        let (src_len, out_len) = escape_lengths(&src[i..])?;
        out.extend_from_slice(unescaped.get(u..u + out_len)?);
        i += src_len;
        u += out_len;
    }
    (u == unescaped.len()).then_some(out)
}

/// Source length of a control/meta escape (`\\cx`, `\\C-x`, `\\M-x`, and
/// nestings such as `\\M-\\C-x`) at the start of `s`; its value is one byte.
fn ctrl_meta_len(s: &[u8]) -> Option<usize> {
    let prefix = match s.get(1)? {
        b'c' => 2,
        b'C' | b'M' if s.get(2) == Some(&b'-') => 3,
        _ => return None,
    };
    let rest = &s[prefix..];
    match *rest.first()? {
        b'\\' if matches!(rest.get(1), Some(b'c' | b'C' | b'M')) => {
            Some(prefix + ctrl_meta_len(rest)?)
        }
        b'\\'
            if rest
                .get(1)
                .is_some_and(|b| b.is_ascii() && !matches!(b, b'x' | b'u' | b'0'..=b'7')) =>
        {
            Some(prefix + 2)
        }
        b'\\' => None,
        c if c.is_ascii() => Some(prefix + 1),
        _ => None,
    }
}

/// Source length and output byte length of the escape at the start of `s`
/// (which begins with a backslash), for the escapes whose output is known.
fn escape_lengths(s: &[u8]) -> Option<(usize, usize)> {
    let c = *s.get(1)?;
    let hex = |b: &u8| b.is_ascii_hexdigit();
    match c {
        b'x' => {
            let n = s[2..].iter().take(2).take_while(|b| hex(b)).count();
            (n > 0).then_some((2 + n, 1))
        }
        b'0'..=b'7' => {
            let n = s[1..]
                .iter()
                .take(3)
                .take_while(|b| (b'0'..=b'7').contains(b))
                .count();
            Some((1 + n, 1))
        }
        b'u' if s.get(2) == Some(&b'{') => {
            let close = s.iter().position(|&b| b == b'}')?;
            let body = std::str::from_utf8(&s[3..close]).ok()?;
            let mut len = 0;
            for cp in body.split_ascii_whitespace() {
                len += char::from_u32(u32::from_str_radix(cp, 16).ok()?)?.len_utf8();
            }
            Some((close + 1, len))
        }
        b'u' => {
            let digits = s.get(2..6)?;
            if !digits.iter().all(hex) {
                return None;
            }
            let cp = u32::from_str_radix(std::str::from_utf8(digits).ok()?, 16).ok()?;
            Some((6, char::from_u32(cp)?.len_utf8()))
        }
        b'\n' => Some((2, 0)),
        b'\r' if s.get(2) == Some(&b'\n') => Some((3, 0)),
        b'c' | b'C' | b'M' => Some((ctrl_meta_len(s)?, 1)),
        c if c.is_ascii() => Some((2, 1)),
        _ => None,
    }
}
