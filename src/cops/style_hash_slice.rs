//! `Style/HashSlice`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) is the `HashSubset` mixin (shared with
//! `Style/HashExcept`) with `semantically_slice_method?` and `slice`. Its
//! `on_send`/`on_csend` (`reject`/`select`/`filter`) looks at the node's
//! parent `block`. Parser-vs-Prism mapping:
//!
//! * `(block (call _ _) (args $(arg _key) $(arg _)) body)`: a `CallNode`
//!   (`.` or `&.`) without arguments whose `block` is a `BlockNode` whose
//!   parameters are exactly two `RequiredParameterNode`s (an
//!   `ImplicitRestNode` from `|k, v,|` is allowed: Parser gives the same
//!   `args`), no block-locals. `_key` unifies: `(lvar _key)` is a
//!   `LocalVariableReadNode` named like the first parameter. A body is a
//!   `StatementsNode` with one statement (anything else is a Parser
//!   `begin`/`rescue`/...).
//! * `(send ...)` in the body: a `CallNode` without `&.` or literal block,
//!   with exactly one Parser argument (a `&blk` counts). `!x`, `x.!` and
//!   `not x` are `(send x :!)`; `!(...)` has a `begin` receiver.
//! * `range_include?`: a `RangeNode` first argument, or a receiver that is
//!   one under `ParenthesesNode`s (Parser `begin`, first child). A missing
//!   receiver (`include?(k)`) or empty parentheses raise `NoMethodError`
//!   (`nil.begin_type?`), reproduced as a cop error at the `select` node.
//! * `except_key.type?(:sym, :str)` (only when the unnegated body is
//!   `==`/`!=`): a one-line `SymbolNode`/`StringNode`, a `?a`, a heredoc with
//!   one body line, `__FILE__`. Multi-line literals are `dstr`/`dsym`.
//! * `literal?`: Parser's `LITERALS` (str/dstr/xstr/int/float/rational/
//!   complex/sym/dsym/array/hash/regexp/true/false/nil/ranges, plus
//!   `__FILE__`/`__LINE__`); anything else is splatted (`*key`).
//! * Quirk kept: `not k == x` is a negated `==`, which upstream treats as
//!   a slice and does not restrict to sym/str keys.
//! * Correction: `replace` of `selector..block end`.
//! * Encoding (binary source): the replacement and message hold raw bytes
//!   (a `FORMATTED_BINARY` message), but under `parser_whitequark` a `%W`
//!   `str` element with a non-ASCII `\u` escape has a UTF-8 value, so the
//!   replacement and message are UTF-8 (`utf8` in `on_send`); `join` with
//!   a raw non-ASCII part raises `Encoding::CompatibilityError`. The
//!   replacement is tagged with that encoding (`replace_encoded`), so the
//!   runner reproduces upstream's `TreeRewriter#process` raising when a
//!   UTF-8 replacement meets raw high bytes (issue #397).

use super::util::{literal_block, offense, parser_args};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::{Corrector, RubyEncoding};
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use crate::source::Quote;
use ruby_prism::{BlockNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/HashSlice";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashSlice),
    notes: "zero diffs (offenses, -a, -A; default, json, emacs formatters byte for byte): spec corpus, 5 repos src/default, rubocop spec suite, -a/-A on the repos and the spec mini corpus; fixtures with ActiveSupportExtensionsEnabled true/false x TargetRubyVersion 2.4/2.7/3.2/3.3 (Prism and parser_whitequark)/3.4: select/filter/reject, include?/exclude?/in?, ==/!=/eql?, negation (`!`, `not`), ranges, value-variable guards, %w/%i/%W/%I keys (\\u/\\x escapes, quotes, backslashes, interpolation), csend, numblock/itblock, heredocs, multi-line literals, comments, directives, CRLF, BOM, Latin-1, Shift_JIS, binary; upstream's NoMethodError, invalid-byte-sequence ArgumentError and %W join Encoding::CompatibilityError reproduced. Binary sources: the message is a formatted binary string with the raw bytes (#181), except that under parser_whitequark a %W element with a non-ASCII \\u escape gives a UTF-8 value, message and replacement; the replacement is encoding-tagged, so -a/-A reproduce upstream's corrector `incompatible character encodings` crash (exit 2, file unchanged) where it meets raw high bytes in the source (code or comment) or another replacement (#397)",
};

pub struct HashSlice;

struct Cfg {
    active_support: bool,
}

impl super::NativeCop for HashSlice {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            active_support: config
                .all_cops("ActiveSupportExtensionsEnabled")
                .is_some_and(Value::truthy),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            cfg: self,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    /// `ParserEngine: parser_whitequark` (Parser builds the values).
    whitequark: bool,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// The block body's subset `send`, its method name, and whether it was
/// wrapped in `!` (`block_with_first_arg_check?` with its captures).
struct Matched<'pr> {
    key_name: Vec<u8>,
    value_name: Vec<u8>,
    send: CallNode<'pr>,
    /// The block body (the `!` send when negated).
    body: CallNode<'pr>,
}

/// A Parser `send` (no `&.`, no literal block) with exactly one argument.
fn one_arg_send<'pr>(n: &Node<'pr>) -> Option<(CallNode<'pr>, Node<'pr>)> {
    let c = n.as_call_node()?;
    if c.is_safe_navigation() || literal_block(&c).is_some() {
        return None;
    }
    let args = parser_args(c.arguments(), c.block());
    if args.len() != 1 {
        return None;
    }
    let arg = args.into_iter().next()?;
    Some((c, arg))
}

fn is_lvar(n: &Node<'_>, name: &[u8]) -> bool {
    n.as_local_variable_read_node()
        .is_some_and(|l| l.name().as_slice() == name)
}

/// `{(lvar _key) $_ _ | _ $_ (lvar _key)}` on a one-argument send.
fn key_send<'pr>(n: &Node<'pr>, key: &[u8]) -> Option<CallNode<'pr>> {
    let (c, arg) = one_arg_send(n)?;
    if c.receiver().is_some_and(|r| is_lvar(&r, key)) || is_lvar(&arg, key) {
        Some(c)
    } else {
        None
    }
}

fn block_with_first_arg_check<'pr>(block: &BlockNode<'pr>) -> Option<Matched<'pr>> {
    let bp = block.parameters()?.as_block_parameters_node()?;
    if bp.locals().iter().next().is_some() {
        return None;
    }
    let ps = bp.parameters()?;
    if ps.optionals().iter().next().is_some()
        || ps.posts().iter().next().is_some()
        || ps.keywords().iter().next().is_some()
        || ps.keyword_rest().is_some()
        || ps.block().is_some()
        || ps
            .rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
    {
        return None;
    }
    let reqs: Vec<_> = ps.requireds().iter().collect();
    if reqs.len() != 2 {
        return None;
    }
    let key_name = reqs[0]
        .as_required_parameter_node()?
        .name()
        .as_slice()
        .to_vec();
    let value_name = reqs[1]
        .as_required_parameter_node()?
        .name()
        .as_slice()
        .to_vec();
    let stmts = block.body()?.as_statements_node()?.body();
    if stmts.len() != 1 {
        return None;
    }
    let stmt = stmts.iter().next()?;
    if let Some(send) = key_send(&stmt, &key_name) {
        let body = stmt.as_call_node()?;
        return Some(Matched {
            key_name,
            value_name,
            send,
            body,
        });
    }
    // (send $(send ...) :!)
    let bang = stmt.as_call_node()?;
    if bang.name().as_slice() != b"!"
        || bang.is_safe_navigation()
        || literal_block(&bang).is_some()
        || !parser_args(bang.arguments(), bang.block()).is_empty()
    {
        return None;
    }
    let send = key_send(&bang.receiver()?, &key_name)?;
    Some(Matched {
        key_name,
        value_name,
        send,
        body: bang,
    })
}

const SUBSET_METHODS: &[&[u8]] = &[b"==", b"!=", b"eql?", b"include?"];
const AS_SUBSET_METHODS: &[&[u8]] = &[b"==", b"!=", b"eql?", b"include?", b"in?", b"exclude?"];

fn first_arg<'pr>(c: &CallNode<'pr>) -> Node<'pr> {
    parser_args(c.arguments(), c.block())
        .into_iter()
        .next()
        .expect("one argument")
}

/// Parser `begin` (`(...)`): its first child node, `None` for `()`.
fn begin_first_child<'pr>(n: &Node<'pr>) -> Option<Option<Node<'pr>>> {
    let p = n.as_parentheses_node()?;
    Some(p.body().and_then(|b| match b.as_statements_node() {
        Some(s) => s.body().iter().next(),
        None => Some(b),
    }))
}

impl Walker<'_, '_> {
    fn on_send<'pr>(&mut self, node: &CallNode<'pr>) {
        if !matches!(node.name().as_slice(), b"reject" | b"select" | b"filter") {
            return;
        }
        let Some(block) = literal_block(node) else {
            return;
        };
        // `(call _ _)`: no arguments (a literal block excludes a `&blk`).
        if node.arguments().is_some() {
            return;
        }
        let Some(m) = block_with_first_arg_check(&block) else {
            return;
        };
        let Some(ok) = self.extracts_hash_subset(node, &m) else {
            return; // cop error recorded
        };
        if !ok {
            return;
        }
        let key = self.except_key(&m);
        if !safe_to_register_offense(&m, &key, self.file.source.raw.as_slice()) {
            return;
        }
        // `except_key_source` runs before `semantically_subset_method?`.
        let Some((key_source, utf8)) = self.except_key_source(node, &key) else {
            return; // cop error recorded
        };
        if !semantically_slice_method(node, &m) {
            return;
        }
        // Bytes, as Parser's buffer holds them (raw in a binary source).
        let mut preferred = b"slice(".to_vec();
        preferred.extend_from_slice(&key_source);
        preferred.push(b')');
        let begin = node.message_loc().expect("selector").start() as usize;
        let end = block.closing_loc().end() as usize;
        // `format(MSG, prefer:)`: a binary string with raw bytes in a binary
        // source, unless its non-ASCII text is a Parser UTF-8 value.
        let binary = self.file.source.encoding().is_binary() && !utf8;
        let quote = Quote::of_bytes(&preferred, binary);
        let message = format!("Use `{}` instead.", quote.text);
        // `corrector.replace(offense_range, preferred)`, tagged with the
        // replacement's encoding where it has non-ASCII text: a UTF-8 one
        // makes upstream's `TreeRewriter#process` raise next to raw high
        // bytes of a binary source.
        let encoding = if utf8 {
            Some(RubyEncoding::Utf8)
        } else if binary && !preferred.is_ascii() {
            Some(RubyEncoding::Binary)
        } else {
            None
        };
        let mut corrector = Corrector::new(self.file.source.raw.len());
        let replaced = match encoding {
            Some(enc) => corrector.replace_encoded(begin, end, preferred, enc),
            None => corrector.replace(begin, end, preferred),
        };
        debug_assert!(replaced.is_ok());
        let offense = Offense {
            correctable: true,
            corrector: Some(corrector),
            ..offense(COP_NAME, Severity::Convention, message, begin, end, None)
        }
        .with_message_state(quote.state(State::FORMATTED_BINARY));
        self.offenses.push(offense);
    }

    /// `extracts_hash_subset?`; `None` when upstream raises.
    fn extracts_hash_subset(&self, node: &CallNode<'_>, m: &Matched<'_>) -> Option<bool> {
        let method = m.send.name();
        let method = method.as_slice();
        let supported = if self.cfg.active_support {
            AS_SUBSET_METHODS
        } else {
            SUBSET_METHODS
        };
        if !supported.contains(&method) {
            return Some(false);
        }
        match self.range_include(&m.send) {
            None => {
                self.no_method_error(node);
                return None;
            }
            Some(true) => return Some(false),
            Some(false) => {}
        }
        Some(match method {
            b"include?" | b"exclude?" => self.slices_key(m, false),
            b"in?" => self.slices_key(m, true),
            _ => true,
        })
    }

    /// `range_include?`; `None` for `nil.begin_type?`.
    fn range_include(&self, send: &CallNode<'_>) -> Option<bool> {
        if first_arg(send).as_range_node().is_some() {
            return Some(true);
        }
        let mut receiver = send.receiver();
        loop {
            let r = receiver?;
            match begin_first_child(&r) {
                Some(child) => receiver = child,
                None => return Some(r.as_range_node().is_some()),
            }
        }
    }

    fn no_method_error(&self, node: &CallNode<'_>) {
        self.error_at(
            node,
            "NoMethodError",
            "undefined method `begin_type?' for nil",
        );
    }

    /// `to_single_quoted`'s `gsub` on a `str` value that is invalid UTF-8.
    fn invalid_byte_sequence(&self, node: &CallNode<'_>) {
        self.error_at(node, "ArgumentError", "invalid byte sequence in UTF-8");
    }

    fn error_at(&self, node: &CallNode<'_>, class: &str, message: &str) {
        let src = self.file.source;
        let begin = node.location().start() as usize;
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(super::util::line0(src, begin) as u64 + 1),
            column: Some(super::util::column(src, begin) as u64),
            class: class.into(),
            message: message.into(),
        });
    }

    /// `n.source` as bytes of Parser's buffer (raw in a binary source).
    fn source_bytes(&self, n: &Node<'_>) -> Vec<u8> {
        let (b, e) = range(n);
        let mut out = Vec::new();
        self.file.source.buffer_bytes(b, e, &mut out);
        out
    }

    fn source(&self, n: &Node<'_>) -> String {
        let (b, e) = range(n);
        self.file.source.text(b, e).into_owned()
    }

    fn slices_key(&self, m: &Matched<'_>, receiver: bool) -> bool {
        let recv = m.send.receiver().expect("receiver checked");
        let arg = first_arg(&m.send);
        if is_lvar(&recv, &m.value_name) || is_lvar(&arg, &m.value_name) {
            return false;
        }
        let n = if receiver { recv } else { arg };
        self.source(&n).as_bytes() == m.key_name.as_slice()
    }

    fn except_key<'pr>(&self, m: &Matched<'pr>) -> Node<'pr> {
        let lhs = m.send.receiver().expect("receiver checked");
        if self.source(&lhs).as_bytes() == m.key_name.as_slice() {
            first_arg(&m.send)
        } else {
            lhs
        }
    }

    /// The key source, and whether it is a UTF-8 string with non-ASCII
    /// text (else it is in the source's encoding: binary in a binary
    /// source). `None` when upstream raises (a cop error is recorded).
    fn except_key_source(&self, node: &CallNode<'_>, key: &Node<'_>) -> Option<(Vec<u8>, bool)> {
        if let Some(a) = key.as_array_node() {
            let open = a.opening_loc().map_or(&b""[..], |o| o.as_slice());
            let percent = open.starts_with(b"%");
            let interpolating = open.starts_with(b"%W");
            let parts: Vec<(Vec<u8>, bool)> = a
                .elements()
                .iter()
                .map(|e| {
                    if percent {
                        self.decorate_source(node, &e, interpolating)
                    } else {
                        Some((self.source_bytes(&e), false))
                    }
                })
                .collect::<Option<_>>()?;
            return self.join(node, &parts);
        }
        let mut out = Vec::new();
        if !is_literal(key) {
            out.push(b'*');
        }
        out.extend_from_slice(&self.source_bytes(key));
        Some((out, false))
    }

    /// `Array#join(', ')` of the parts: in a binary source, a UTF-8 part
    /// and a binary part that both have non-ASCII bytes are incompatible
    /// (`Encoding::CompatibilityError`, naming the first non-ASCII part's
    /// encoding, then the other's).
    fn join(&self, node: &CallNode<'_>, parts: &[(Vec<u8>, bool)]) -> Option<(Vec<u8>, bool)> {
        let mut first: Option<bool> = None;
        for (bytes, utf8) in parts {
            if bytes.is_ascii() {
                continue;
            }
            match first {
                None => first = Some(*utf8),
                Some(f) if f != *utf8 => {
                    let name = |u: bool| if u { "UTF-8" } else { "ASCII-8BIT" };
                    let message = format!(
                        "incompatible character encodings: {} and {}",
                        name(f),
                        name(*utf8)
                    );
                    self.error_at(node, "Encoding::CompatibilityError", &message);
                    return None;
                }
                Some(_) => {}
            }
        }
        let bytes: Vec<&[u8]> = parts.iter().map(|(b, _)| b.as_slice()).collect();
        Some((bytes.join(&b", "[..]), first == Some(true)))
    }

    fn decorate_source(
        &self,
        node: &CallNode<'_>,
        v: &Node<'_>,
        interpolating: bool,
    ) -> Option<(Vec<u8>, bool)> {
        let src = self.file.source.raw.as_slice();
        let s = self.source_bytes(v);
        let wrap = |pre: &[u8], post: &[u8]| Some(([pre, &s, post].concat(), false));
        if let Some(sym) = v.as_symbol_node() {
            if symbol_is_sym(src, &sym) {
                return wrap(b":", b"");
            }
            return wrap(b":\"", b"\"");
        }
        if v.as_interpolated_symbol_node().is_some() {
            return wrap(b":\"", b"\"");
        }
        if let Some(st) = v.as_string_node() {
            if string_is_str(src, &st) {
                let Some(value) = self.parser_str_value(&st, interpolating) else {
                    self.invalid_byte_sequence(node);
                    return None;
                };
                // `to_single_quoted`: `'` and `\` are ASCII, so a bytewise
                // escape is the same as Ruby's per-character `gsub`.
                let mut out = vec![b'\''];
                for &b in &value {
                    if b == b'\'' || b == b'\\' {
                        out.push(b'\\');
                    }
                    out.push(b);
                }
                out.push(b'\'');
                // Only `%W` reads `\u` as an escape; `%w` keeps it literally.
                let utf8 = interpolating && !value.is_ascii() && self.parser_utf8_value(&st);
                return Some((out, utf8));
            }
            return wrap(b"\"", b"\"");
        }
        if v.as_interpolated_string_node().is_some() {
            return wrap(b"\"", b"\"");
        }
        wrap(b"'", b"'")
    }

    /// Whether Parser (`parser_whitequark`) gives a binary source's `str`
    /// a UTF-8 value: when a `\u` escape in it is non-ASCII (with a raw or
    /// `\x` high byte too, Parser fails to lex the file). Prism's
    /// translation keeps every value binary.
    fn parser_utf8_value(&self, st: &ruby_prism::StringNode<'_>) -> bool {
        self.whitequark
            && self.file.source.encoding().is_binary()
            && non_ascii_u_escape(st.content_loc().as_slice())
    }

    /// The value of a `%w`/`%W` element `str` as Parser gives it: Parser
    /// transcodes the source to UTF-8 before lexing, so literal characters
    /// come out in UTF-8 while escapes (`\xE9`, `\u00E9`) keep their bytes.
    /// A binary source keeps every byte. `None` when a UTF-8 value is
    /// invalid (`gsub` raises on it).
    fn parser_str_value(
        &self,
        st: &ruby_prism::StringNode<'_>,
        interpolating: bool,
    ) -> Option<Vec<u8>> {
        let source = self.file.source;
        let enc = source.encoding();
        let raw = st.unescaped();
        if enc.is_binary() {
            // An `ASCII-8BIT` value: `gsub` never raises on it.
            return Some(raw.to_vec());
        }
        if enc.name.eq_ignore_ascii_case("UTF-8") {
            return std::str::from_utf8(raw).ok().map(|_| raw.to_vec());
        }
        let content = st.content_loc().as_slice();
        // Without escapes the value is the literal characters; `%w` escapes
        // only yield ASCII.
        if !interpolating || !content.contains(&b'\\') {
            return Some(source.decode_bytes(raw).into_owned().into_bytes());
        }
        // Rebuild the element as a double-quoted literal from the transcoded
        // source (CRLF as LF, as Parser's buffer holds it) and let Prism
        // unescape it. In `%W` an escaped newline stays in the word, where a
        // double-quoted string drops it as a line continuation: spell it `\n`.
        let (cb, ce) = (st.content_loc().start(), st.content_loc().end());
        let mut decoded = Vec::new();
        source.buffer_bytes(cb as usize, ce as usize, &mut decoded);
        let mut lit = b"\"".to_vec();
        let mut bytes = decoded.iter();
        while let Some(&b) = bytes.next() {
            match b {
                b'\\' => {
                    lit.push(b);
                    match bytes.next() {
                        Some(b'\n') => lit.push(b'n'),
                        Some(&n) => lit.push(n),
                        None => {}
                    }
                }
                b'"' => lit.extend_from_slice(b"\\\""),
                _ => lit.push(b),
            }
        }
        lit.push(b'"');
        let parsed = ruby_prism::parse(&lit);
        let value = parsed
            .node()
            .as_program_node()
            .and_then(|p| p.statements().body().iter().next())
            .and_then(|n| n.as_string_node().map(|s| s.unescaped().to_vec()))?;
        std::str::from_utf8(&value).ok()?;
        Some(value)
    }
}

/// Whether `content` (a literal's source) has a `\u` escape of a
/// non-ASCII character (`\u00e9`, `\u{41 e9}`).
fn non_ascii_u_escape(content: &[u8]) -> bool {
    let mut i = 0;
    while i < content.len() {
        if content[i] != b'\\' {
            i += 1;
            continue;
        }
        if content.get(i + 1) != Some(&b'u') {
            i += 2;
            continue;
        }
        i += 2;
        let hex = |b: &[u8]| u32::from_str_radix(std::str::from_utf8(b).ok()?, 16).ok();
        if content.get(i) == Some(&b'{') {
            let end = content[i..]
                .iter()
                .position(|&b| b == b'}')
                .map_or(content.len(), |p| i + p);
            let codes = &content[i + 1..end];
            if codes
                .split(|b| b.is_ascii_whitespace())
                .filter(|c| !c.is_empty())
                .any(|c| hex(c).is_some_and(|c| c >= 0x80))
            {
                return true;
            }
            i = end;
        } else {
            let end = (i + 4).min(content.len());
            if hex(&content[i..end]).is_some_and(|c| c >= 0x80) {
                return true;
            }
            i = end;
        }
    }
    false
}

/// Parser's `literal?` (`LITERALS`).
fn is_literal(n: &Node<'_>) -> bool {
    n.as_string_node().is_some()
        || n.as_interpolated_string_node().is_some()
        || n.as_x_string_node().is_some()
        || n.as_interpolated_x_string_node().is_some()
        || n.as_integer_node().is_some()
        || n.as_float_node().is_some()
        || n.as_rational_node().is_some()
        || n.as_imaginary_node().is_some()
        || n.as_symbol_node().is_some()
        || n.as_interpolated_symbol_node().is_some()
        || n.as_array_node().is_some()
        || n.as_hash_node().is_some()
        || n.as_keyword_hash_node().is_some()
        || n.as_regular_expression_node().is_some()
        || n.as_interpolated_regular_expression_node().is_some()
        || n.as_true_node().is_some()
        || n.as_false_node().is_some()
        || n.as_nil_node().is_some()
        || n.as_range_node().is_some()
        || n.as_source_file_node().is_some()
        || n.as_source_line_node().is_some()
}

fn safe_to_register_offense(m: &Matched<'_>, key: &Node<'_>, src: &[u8]) -> bool {
    if matches!(m.body.name().as_slice(), b"==" | b"!=") {
        is_sym_or_str(src, key)
    } else {
        true
    }
}

/// Parser `str` or `sym` (not `dstr`/`dsym`).
fn is_sym_or_str(src: &[u8], n: &Node<'_>) -> bool {
    if n.as_source_file_node().is_some() {
        return true;
    }
    if let Some(s) = n.as_string_node() {
        return string_is_str(src, &s);
    }
    if let Some(s) = n.as_symbol_node() {
        return symbol_is_sym(src, &s);
    }
    false
}

/// Whether a `StringNode` is a Parser `str` (not a `dstr`).
fn string_is_str(src: &[u8], s: &ruby_prism::StringNode<'_>) -> bool {
    let Some(open) = s.opening_loc() else {
        return true;
    };
    let open = open.as_slice();
    let cl = s.content_loc();
    let (cb, ce) = (cl.start() as usize, cl.end() as usize);
    if open.starts_with(b"<<") {
        return src[cb..ce].iter().filter(|&&b| b == b'\n').count() == 1;
    }
    if open == b"?" {
        return true;
    }
    let interpolating = !(open == b"'" || open.starts_with(b"%q"));
    if super::style_string_literals::line_chunks(src, cb, ce, interpolating).len() > 1 {
        return false;
    }
    !(open.starts_with(b"%") && s.unescaped().is_empty())
}

/// Whether a `SymbolNode` is a Parser `sym` (not a `dsym`).
fn symbol_is_sym(src: &[u8], s: &ruby_prism::SymbolNode<'_>) -> bool {
    if s.unescaped().is_empty() {
        return false;
    }
    let interpolating = s
        .opening_loc()
        .is_some_and(|o| o.as_slice().ends_with(b"\""));
    let vl = s.content_loc();
    let (vb, ve) = (vl.start() as usize, vl.end() as usize);
    super::style_string_literals::line_chunks(src, vb, ve, interpolating).len() == 1
}

/// `semantically_slice_method?` = `!semantically_except_method?`.
fn semantically_slice_method(node: &CallNode<'_>, m: &Matched<'_>) -> bool {
    let negated = m.body.name().as_slice() == b"!";
    let body = m.send.name();
    let body = body.as_slice();
    let included = |negated: bool| {
        if negated {
            body == b"exclude?"
        } else {
            body == b"include?" || body == b"in?"
        }
    };
    let except = if node.name().as_slice() == b"reject" {
        body == b"==" || body == b"eql?" || included(negated)
    } else {
        body == b"!=" || included(!negated)
    };
    !except
}

#[cfg(test)]
mod tests {
    use super::non_ascii_u_escape;

    #[test]
    fn non_ascii_u_escapes() {
        assert!(non_ascii_u_escape(br"\u00e9"));
        assert!(non_ascii_u_escape(br"a\u{41 e8}"));
        assert!(non_ascii_u_escape(br"\u{1F600}"));
        assert!(!non_ascii_u_escape(br"\u0041"));
        assert!(!non_ascii_u_escape(br"\\u00e9"));
        assert!(!non_ascii_u_escape(br"\xe9"));
        assert!(!non_ascii_u_escape(b"\xc3\xa9"));
    }
}
