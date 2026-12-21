//! `Style/RedundantArgument`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `send`/`csend` with exactly one
//! Parser argument, a receiver (or the name `exit`/`exit!`) and a name in
//! `Methods`, and compares the argument with `Methods[name].inspect`:
//!
//! * an argument with a `value` (`str`, `dstr`, `xstr`, `sym`, `int`,
//!   `float`, `rational`, `complex`) is compared by `value.inspect`, unless
//!   the value is itself a node (an `xstr`'s first child), which is
//!   compared by its source; `exclude_cntrl_character?` never picks `to_s`,
//!   since `inspect` of a configured string, symbol, number, boolean or nil
//!   has no `[[:cntrl:]]` (Cc) character;
//! * any other argument is compared by its source.
//!
//! Parser shapes: `a[0]` is a `send` of `[]` (`a[0] += 1`, `a[0] ||= 1`)
//! and a `masgn`/`for`/`rescue` target `a[0]` a `send` of `[]=`; the call
//! inside a `match_with_lvasgn` is no `send`; `&blk` is an argument; a
//! `dstr`'s value joins its `str` children's values with the source of the
//! others (`#{x}`, `@x` for `#@x`); an empty heredoc is an empty `dstr`
//! (value `""`); an empty `xstr` has the value `nil`; an empty or
//! multi-line `:"..."` is a `dsym` (source); `__FILE__` is a `str` of the
//! path, `__LINE__` an `int`; under parser_whitequark `- 1` is `(int -1)`.
//! `Methods` values other than strings, symbols, numbers, booleans and nil
//! (and a `Methods` that is not a hash) are left to the bridge.

use super::nodes::Kind;
use super::style_string_literals::{ValueEncoding, line_chunks};
use crate::config::value::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/RedundantArgument";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantArgument),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff specs+default+src (199), difftest repos + rubocop specs (26), autocorrect -a/-A repos + minicorpus (47); Methods with custom str/sym/int/float/nil/bool values, [], TargetRubyVersion 2.7/3.4, parser_prism vs parser_whitequark (`- 0`), Enabled: true without --only, heredoc/CRLF/binary/multibyte/&./numblock/itblock edge file",
};

pub struct RedundantArgument;

struct Configured {
    /// Method name => `Methods[name].inspect`.
    methods: HashMap<Vec<u8>, Vec<u8>>,
}

impl super::NativeCop for RedundantArgument {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let Some(Value::Hash(h)) = cop_config.get("Methods") else {
            return Err("Methods is not a hash".into());
        };
        let mut methods = HashMap::new();
        for (k, v) in h.iter() {
            // `fetch(method_name.to_s)` only finds string keys.
            let Value::Str(name) = k else { continue };
            let inspected = match v {
                Value::Nil => "nil".to_string(),
                Value::Bool(b) => b.to_string(),
                Value::Int(i) => i.to_string(),
                Value::Float(f) => float_to_s(*f),
                Value::Str(s) => utf8_inspect(s.as_bytes(), utf8_external()),
                Value::Sym(s) => sym_inspect(s.as_bytes(), false),
                v => return Err(format!("unsupported Methods value {}", v.inspect())),
            };
            methods.insert(name.as_bytes().to_vec(), inspected.into_bytes());
        }
        Ok(Box::new(Configured { methods }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut checker = Checker {
            cfg: self,
            file,
            src: &file.source.raw,
            enc: ValueEncoding::of(file.source),
            whitequark: file.config.parser_engine() == "parser_whitequark",
            offenses: vec![],
            seen: std::collections::HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            // `match_with_lvasgn`: its `=~` is no `send` (the old walk
            // visited only that call's receiver and arguments).
            if nodes.kind(id) == Kind::CallNode
                && nodes
                    .parent(id)
                    .is_some_and(|p| nodes.kind(p) == Kind::MatchWriteNode)
            {
                continue;
            }
            checker.on_node(nodes.node(id));
        }
        checker.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    enc: ValueEncoding<'a>,
    whitequark: bool,
    offenses: Vec<Offense>,
    seen: std::collections::HashSet<(usize, usize)>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// A Parser `send` as `on_send` sees it.
struct Send<'pr> {
    name: &'pr [u8],
    has_receiver: bool,
    args: Vec<Node<'pr>>,
    /// `(` ... `)` around the arguments.
    parens: Option<(usize, usize)>,
}

impl<'pr> Checker<'_, '_> {
    fn on_send(&mut self, send: Send<'pr>) {
        if !(send.name == b"exit" || send.name == b"exit!") && !send.has_receiver {
            return;
        }
        if send.args.len() != 1 {
            return;
        }
        let Some(redundant) = self.cfg.methods.get(send.name) else {
            return;
        };
        let arg = &send.args[0];
        let Some(argument) = self.argument(arg) else {
            return;
        };
        if argument != *redundant {
            return;
        }
        let (ab, ae) = range(&arg.location());
        let (b, e) = match send.parens {
            Some(p) => p,
            None => {
                let mut b = ab;
                while b > 0 && matches!(self.src[b - 1], b' ' | b'\t') {
                    b -= 1;
                }
                let mut e = ae;
                while e < self.src.len() && matches!(self.src[e], b' ' | b'\t') {
                    e += 1;
                }
                (b, e)
            }
        };
        if !self.seen.insert((b, e)) {
            return;
        }
        let source = String::from_utf8_lossy(&self.text(ab, ae)).into_owned();
        let message = format!("Argument {source} is redundant because it is implied by default.");
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            b,
            e,
            Some(vec![Edit {
                begin: b,
                end: e,
                replacement: vec![],
                replacement_json: None,
            }]),
        ));
    }

    /// What `argument_matched?` compares with the configured `inspect`:
    /// `value.inspect`, or the source of a node. `None` when it cannot
    /// equal any configured value (a `rational`/`complex` inspects as
    /// `(...)`).
    fn argument(&self, node: &Node<'pr>) -> Option<Vec<u8>> {
        match node {
            Node::IntegerNode { .. } | Node::SourceLineNode { .. } => {
                Some(self.int_value(node, false).into_bytes())
            }
            Node::FloatNode { .. } => {
                Some(float_to_s(node.as_float_node().unwrap().value()).into_bytes())
            }
            Node::RationalNode { .. } | Node::ImaginaryNode { .. } => None,
            // `__FILE__`'s value is the buffer name, whose encoding comes
            // from the locale (UTF-8, or ASCII-8BIT otherwise), never from
            // the source's magic comment.
            Node::SourceFileNode { .. } => {
                let path = self.file.path.as_os_str().as_encoded_bytes();
                Some(if utf8_external() {
                    utf8_inspect(path, true).into_bytes()
                } else {
                    binary_inspect(path).into_bytes()
                })
            }
            Node::StringNode { .. } => {
                let v = self.str_value(&node.as_string_node().unwrap());
                Some(self.inspect(&v))
            }
            Node::InterpolatedStringNode { .. } => {
                let mut v = vec![];
                self.dstr_value(node, &mut v);
                Some(self.inspect(&v))
            }
            Node::XStringNode { .. } => {
                let x = node.as_x_string_node().unwrap();
                if x.unescaped().is_empty() {
                    return Some(b"nil".to_vec());
                }
                let (cb, ce) = range(&x.content_loc());
                let (b, e) = line_chunks(self.src, cb, ce, true)[0];
                Some(self.text(b, e))
            }
            Node::InterpolatedXStringNode { .. } => {
                let x = node.as_interpolated_x_string_node().unwrap();
                let Some(first) = x.parts().iter().next() else {
                    return Some(b"nil".to_vec());
                };
                if let Some(s) = first.as_string_node() {
                    let (cb, ce) = range(&s.content_loc());
                    let (b, e) = line_chunks(self.src, cb, ce, true)[0];
                    return Some(self.text(b, e));
                }
                if let Some(v) = first.as_embedded_variable_node() {
                    return Some(self.source(&v.variable()));
                }
                Some(self.source(&first))
            }
            Node::SymbolNode { .. } => {
                let s = node.as_symbol_node().unwrap();
                if self.symbol_is_sym(&s) {
                    let name = self.sym_value(&s);
                    Some(sym_inspect(&name, matches!(self.enc, ValueEncoding::Binary)).into_bytes())
                } else {
                    Some(self.source(node))
                }
            }
            Node::CallNode { .. } if self.whitequark => {
                let call = node.as_call_node().unwrap();
                match super::util::signed_numeric(&call) {
                    Some(lit) => {
                        let neg = call.name().as_slice() == b"-@";
                        match lit {
                            Node::IntegerNode { .. } => {
                                Some(self.int_value(&lit, neg).into_bytes())
                            }
                            Node::FloatNode { .. } => {
                                let f = lit.as_float_node().unwrap().value();
                                Some(float_to_s(if neg { -f } else { f }).into_bytes())
                            }
                            _ => None,
                        }
                    }
                    None => Some(self.source(node)),
                }
            }
            _ => Some(self.source(node)),
        }
    }

    /// `DstrNode#value`: the children's values, or sources.
    fn dstr_value(&self, node: &Node<'pr>, out: &mut Vec<u8>) {
        let Some(n) = node.as_interpolated_string_node() else {
            return;
        };
        for p in &n.parts() {
            if let Some(s) = p.as_string_node() {
                out.extend(self.str_value(&s));
            } else if p.as_interpolated_string_node().is_some() {
                self.dstr_value(&p, out);
            } else if let Some(v) = p.as_embedded_variable_node() {
                out.extend(self.source(&v.variable()));
            } else {
                out.extend(self.source(&p));
            }
        }
    }

    fn int_value(&self, node: &Node<'_>, negate: bool) -> String {
        if let Some(i) = node.as_integer_node() {
            let value = i.value();
            let (negative, digits) = value.to_u32_digits();
            return int_to_s(negative != negate, digits);
        }
        let (b, _) = range(&node.location());
        (super::util::line0(self.file.source, b) + 1).to_string()
    }

    /// Whether a `SymbolNode` is a Parser `sym` (not a `dsym`).
    fn symbol_is_sym(&self, s: &ruby_prism::SymbolNode<'_>) -> bool {
        if s.unescaped().is_empty() {
            return false;
        }
        let interpolating = s
            .opening_loc()
            .is_some_and(|o| o.as_slice().ends_with(b"\""));
        let (vb, ve) = range(&s.content_loc());
        line_chunks(self.src, vb, ve, interpolating).len() == 1
    }

    fn sym_value(&self, s: &ruby_prism::SymbolNode<'_>) -> Vec<u8> {
        let value = s.unescaped();
        if let (ValueEncoding::Transcoded(source), false) = (self.enc, value.is_ascii()) {
            {
                let l = s.content_loc();
                let (cb, ce) = range(&l);
                if &self.src[cb..ce] == value {
                    return source.text(cb, ce).into_owned().into_bytes();
                }
            }
            return String::from_utf8_lossy(value).into_owned().into_bytes();
        }
        value.to_vec()
    }

    /// The value of a Parser `str` (or the `dstr` of a multi-line literal).
    fn str_value(&self, s: &ruby_prism::StringNode<'_>) -> Vec<u8> {
        let value = s.unescaped();
        if let (ValueEncoding::Transcoded(source), false) = (self.enc, value.is_ascii()) {
            let (cb, ce) = range(&s.content_loc());
            if &self.src[cb..ce] == value {
                return source.text(cb, ce).into_owned().into_bytes();
            }
            return String::from_utf8_lossy(value).into_owned().into_bytes();
        }
        value.to_vec()
    }

    fn inspect(&self, value: &[u8]) -> Vec<u8> {
        match self.enc {
            ValueEncoding::Binary => binary_inspect(value).into_bytes(),
            _ => utf8_inspect(value, utf8_external()).into_bytes(),
        }
    }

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
}

impl<'pr> Checker<'_, '_> {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'pr>) {
        if let Some(node) = n.as_call_node() {
            // `/re/ =~ x` with a static regexp literal is a `match_with_lvasgn`.
            if node.name().as_slice() == b"=~"
                && node.call_operator_loc().is_none()
                && node
                    .receiver()
                    .is_some_and(|r| r.as_regular_expression_node().is_some())
            {
                return;
            }
            let parens = match (node.opening_loc(), node.closing_loc()) {
                (Some(o), Some(c)) if o.as_slice() == b"(" => {
                    Some((o.start() as usize, c.end() as usize))
                }
                _ => None,
            };
            self.on_send(Send {
                name: node.name().as_slice(),
                has_receiver: node.receiver().is_some(),
                args: super::util::parser_args(node.arguments(), node.block()),
                parens,
            });
        } else if let Some(node) = n.as_index_operator_write_node() {
            self.on_send(Send {
                name: b"[]",
                has_receiver: node.receiver().is_some(),
                args: super::util::parser_args(node.arguments(), node.block().map(|b| b.as_node())),
                parens: None,
            });
        } else if let Some(node) = n.as_index_or_write_node() {
            self.on_send(Send {
                name: b"[]",
                has_receiver: node.receiver().is_some(),
                args: super::util::parser_args(node.arguments(), node.block().map(|b| b.as_node())),
                parens: None,
            });
        } else if let Some(node) = n.as_index_and_write_node() {
            self.on_send(Send {
                name: b"[]",
                has_receiver: node.receiver().is_some(),
                args: super::util::parser_args(node.arguments(), node.block().map(|b| b.as_node())),
                parens: None,
            });
        } else if let Some(node) = n.as_index_target_node() {
            self.on_send(Send {
                name: b"[]=",
                has_receiver: true,
                args: super::util::parser_args(node.arguments(), node.block().map(|b| b.as_node())),
                parens: None,
            });
        }
    }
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

/// Whether `String#inspect` prints the character as is.
fn printable(c: char, utf8_external: bool) -> bool {
    (utf8_external || c.is_ascii()) && crate::unicode::is_print(c)
}

/// Ruby's `String#inspect` for a UTF-8 string, invalid bytes as `\xNN`.
fn utf8_inspect(s: &[u8], utf8_external: bool) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for chunk in s.utf8_chunks() {
        let mut chars = chunk.valid().chars().peekable();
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

/// `Symbol#inspect`.
fn sym_inspect(name: &[u8], binary: bool) -> String {
    if symname(name, binary) {
        format!(":{}", String::from_utf8_lossy(name))
    } else if binary {
        format!(":{}", binary_inspect(name))
    } else {
        format!(":{}", utf8_inspect(name, utf8_external()))
    }
}

/// `rb_str_symname_p`: whether `Symbol#inspect` prints the name bare.
fn symname(name: &[u8], binary: bool) -> bool {
    let utf8 = utf8_external();
    if name.contains(&0) {
        return false;
    }
    if binary {
        if !name.iter().all(|&b| (0x20..=0x7e).contains(&b)) {
            return false;
        }
    } else {
        let Ok(s) = std::str::from_utf8(name) else {
            return false;
        };
        if !s.chars().all(|c| printable(c, utf8)) {
            return false;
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
        b'?' | b'!' | b'=' => ty == Id::Local && m + 1 == name.len(),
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn style_redundant_argument_inspects() {
        assert_eq!(float_to_s(1e15), "1.0e+15");
        assert_eq!(float_to_s(0.0001), "0.0001");
        assert_eq!(utf8_inspect(b"\n", true), "\"\\n\"");
        assert_eq!(utf8_inspect(b"\x01", true), "\"\\u0001\"");
        assert_eq!(sym_inspect(b"foo bar", false), ":\"foo bar\"");
        assert_eq!(sym_inspect(b"a?", false), ":a?");
        assert_eq!(int_to_s(true, &[5]), "-5");
    }
}
