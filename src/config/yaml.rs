//! YAML loading as RuboCop does it: Psych's tree builder with the duplicate
//! key check of `YAMLDuplicationChecker`, then Psych's `ToRuby` visitor with
//! a restricted class loader that permits only `Regexp` and `Symbol`
//! (`ConfigLoader#yaml_tree_to_hash!`). Aliases are allowed.
//!
//! Scalars resolve as Psych 5.1.2's `ScalarScanner` resolves them (YAML 1.1
//! booleans `yes`/`no`/`on`/`off`, `~`/`null`, integers with `_` and `,`,
//! base 60, `:symbols`, `.inf`/`.nan`), and loading a `Time`, `Date` or any
//! other class fails with Psych's `DisallowedClass` message.
//!
//! Events come from libyaml itself ([`super::libyaml`]), so what parses and
//! every syntax error's wording and position are Psych's.

use super::libyaml::{Event, Parser};
use super::regex::Lazy;
use super::value::{Hash, Regexp, Value};
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Debug)]
enum Node {
    Scalar {
        value: String,
        quoted: bool,
        tag: Option<String>,
        anchor: usize,
        line: usize,
    },
    Seq {
        tag: Option<String>,
        anchor: usize,
        children: Vec<Node>,
    },
    Map {
        tag: Option<String>,
        anchor: usize,
        children: Vec<(Node, Node)>,
    },
    Alias(usize),
}

/// A duplicated mapping key: `(value, first line, second line)`, 1-based.
pub type Duplicate = (String, usize, usize);

#[derive(Debug)]
pub enum YamlError {
    Syntax(String),
    Disallowed(String),
    Other(String),
}

impl YamlError {
    pub fn message(&self, path: &str) -> String {
        match self {
            YamlError::Syntax(m) => format!("({path}): {m}"),
            YamlError::Disallowed(class) => format!("Tried to load unspecified class: {class}"),
            YamlError::Other(m) => m.clone(),
        }
    }
}

/// Parses `text` and returns the first document as a Ruby value (`None` for
/// an empty stream), plus the duplicated keys found, in the order Psych's
/// tree builder reports them.
///
/// As `YAMLDuplicationChecker.check`, the whole stream is parsed: a syntax
/// error or a duplicated key in a later document counts too.
pub fn load(text: &str) -> Result<(Option<Value>, Vec<Duplicate>), YamlError> {
    let mut parser = Parser::new(text);
    let mut stack: Vec<Node> = vec![];
    let mut pending_key: Vec<Option<Node>> = vec![];
    let mut docs: Vec<Node> = vec![];
    let mut dups = vec![];
    // Anchor names, interned: id = index + 1 (0 is "no anchor"). Psych keys
    // anchors by name, so a redefinition replaces the earlier one.
    let mut names: Vec<String> = vec![];
    let mut intern = |name: Option<String>| -> usize {
        let Some(name) = name else { return 0 };
        match names.iter().position(|n| *n == name) {
            Some(i) => i + 1,
            None => {
                names.push(name);
                names.len()
            }
        }
    };
    while let Some(ev) = parser.next_event() {
        let ev = ev.map_err(|e| YamlError::Syntax(e.message))?;
        let node = match ev {
            Event::StreamStart | Event::StreamEnd => continue,
            Event::DocumentStart | Event::DocumentEnd => continue,
            Event::Scalar {
                anchor,
                tag,
                value,
                quoted,
                line,
            } => Node::Scalar {
                value,
                quoted,
                tag,
                anchor: intern(anchor),
                line,
            },
            Event::Alias { anchor } => Node::Alias(intern(Some(anchor))),
            Event::SequenceStart { anchor, tag } => {
                stack.push(Node::Seq {
                    tag,
                    anchor: intern(anchor),
                    children: vec![],
                });
                pending_key.push(None);
                continue;
            }
            Event::MappingStart { anchor, tag } => {
                stack.push(Node::Map {
                    tag,
                    anchor: intern(anchor),
                    children: vec![],
                });
                pending_key.push(None);
                continue;
            }
            Event::SequenceEnd | Event::MappingEnd => {
                pending_key.pop();
                let node = stack.pop().expect("balanced events");
                if let Node::Map { children, .. } = &node {
                    check_duplicates(children, &mut dups);
                }
                node
            }
        };
        match stack.last_mut() {
            None => docs.push(node),
            Some(Node::Seq { children, .. }) => children.push(node),
            Some(Node::Map { children, .. }) => {
                let slot = pending_key.last_mut().unwrap();
                match slot.take() {
                    None => *slot = Some(node),
                    Some(key) => children.push((key, node)),
                }
            }
            Some(_) => unreachable!(),
        }
    }
    let Some(root) = docs.into_iter().next() else {
        return Ok((None, dups));
    };
    let mut visitor = ToRuby {
        names,
        ..ToRuby::default()
    };
    let value = visitor.accept(&root)?;
    Ok((Some(value), dups))
}

fn check_duplicates(children: &[(Node, Node)], dups: &mut Vec<Duplicate>) {
    let mut seen: HashMap<&str, usize> = HashMap::new();
    for (key, _) in children {
        if let Node::Scalar { value, line, .. } = key {
            if let Some(first) = seen.get(value.as_str()) {
                dups.push((value.clone(), *first, *line));
            }
            seen.insert(value, *line);
        }
    }
}

#[derive(Default)]
struct ToRuby {
    anchors: HashMap<usize, Value>,
    /// Anchor names by id - 1 (for the unknown-anchor error).
    names: Vec<String>,
}

fn disallowed(class: &str) -> YamlError {
    YamlError::Disallowed(class.to_string())
}

static STR_TAG: Lazy = Lazy::new(r"^!(?:str|ruby\/string)(?::(.*))?$");
static SYM_TAG: Lazy = Lazy::new(r"^!ruby\/sym(bol)?:?(.*)?$");

impl ToRuby {
    fn register(&mut self, anchor: usize, value: &Value) {
        if anchor != 0 {
            self.anchors.insert(anchor, value.clone());
        }
    }

    fn accept(&mut self, node: &Node) -> Result<Value, YamlError> {
        match node {
            Node::Alias(id) => self.anchors.get(id).cloned().ok_or_else(|| {
                YamlError::Other(format!(
                    "An alias referenced an unknown anchor: {}",
                    self.names[id - 1]
                ))
            }),
            Node::Scalar {
                value,
                quoted,
                tag,
                anchor,
                ..
            } => {
                let v = deserialize(value, *quoted, tag.as_deref())?;
                self.register(*anchor, &v);
                Ok(v)
            }
            Node::Seq {
                tag,
                anchor,
                children,
            } => {
                if let Some(tag) = tag.as_deref() {
                    if tag == "!omap" || tag == "tag:yaml.org,2002:omap" {
                        return Err(disallowed("Psych::Omap"));
                    }
                    if let Some(class) = tag
                        .strip_prefix("!seq:")
                        .or_else(|| tag.strip_prefix("!ruby/array:"))
                    {
                        return Err(disallowed(class));
                    }
                }
                // Registered before the children are visited, as Psych does,
                // but Ruby shares the object; a copy is taken here once full.
                let mut list = Vec::with_capacity(children.len());
                for c in children {
                    list.push(self.accept(c)?);
                }
                let v = Value::array(list);
                self.register(*anchor, &v);
                Ok(v)
            }
            Node::Map {
                tag,
                anchor,
                children,
            } => {
                if let Some(tag) = tag.as_deref() {
                    check_map_tag(tag)?;
                }
                let mut hash = Hash::new();
                for (k, v) in children {
                    let key = self.accept(k)?;
                    let val = self.accept(v)?;
                    let k_is_str_tag = matches!(k, Node::Scalar { tag: Some(t), .. } if t == "tag:yaml.org,2002:str");
                    if key == Value::str("<<") && !k_is_str_tag {
                        match v {
                            Node::Alias(_) | Node::Map { .. } => match val {
                                Value::Hash(h) => {
                                    for (hk, hv) in Arc::unwrap_or_clone(h) {
                                        hash.insert(hk, hv);
                                    }
                                }
                                other => {
                                    hash.insert(key, other);
                                }
                            },
                            Node::Seq { .. } => {
                                let items = val.as_array().cloned().unwrap_or_default();
                                if items.iter().all(Value::is_hash) {
                                    let mut h = Hash::new();
                                    for item in items.iter().rev() {
                                        for (hk, hv) in item.as_hash().unwrap() {
                                            h.insert(hk.clone(), hv.clone());
                                        }
                                    }
                                    for (hk, hv) in h {
                                        hash.insert(hk, hv);
                                    }
                                } else {
                                    hash.insert(key, val);
                                }
                            }
                            _ => {
                                hash.insert(key, val);
                            }
                        }
                    } else {
                        hash.insert(key, val);
                    }
                }
                let v = Value::hash(hash);
                self.register(*anchor, &v);
                Ok(v)
            }
        }
    }
}

fn check_map_tag(tag: &str) -> Result<(), YamlError> {
    if let Some(rest) = tag.strip_prefix("!ruby/struct") {
        let class = rest.strip_prefix(':').unwrap_or(rest);
        return Err(disallowed(if class.is_empty() { "Struct" } else { class }));
    }
    if let Some(rest) = tag.strip_prefix("!ruby/object") {
        let name = rest.strip_prefix(':').unwrap_or(rest);
        let name = if name.is_empty() { "Object" } else { name };
        if name == "Hash" {
            return Ok(());
        }
        return Err(disallowed(name));
    }
    if STR_TAG.is_match(tag) || tag == "tag:yaml.org,2002:str" {
        return Err(YamlError::Other(
            "string-tagged mappings are not supported".into(),
        ));
    }
    if let Some(class) = tag.strip_prefix("!ruby/array:") {
        return Err(disallowed(class));
    }
    if tag == "!ruby/range" {
        return Err(disallowed("Range"));
    }
    if let Some(rest) = tag.strip_prefix("!ruby/exception") {
        let class = rest.strip_prefix(':').unwrap_or(rest);
        return Err(disallowed(if class.is_empty() {
            "Exception"
        } else {
            class
        }));
    }
    if tag == "!set" || tag == "tag:yaml.org,2002:set" {
        return Err(disallowed("Psych::Set"));
    }
    if tag.starts_with("!ruby/hash-with-ivars") {
        if let Some(class) = tag.strip_prefix("!ruby/hash-with-ivars:") {
            return Err(disallowed(class));
        }
        return Err(YamlError::Other("hash-with-ivars is not supported".into()));
    }
    if let Some(class) = tag
        .strip_prefix("!map:")
        .or_else(|| tag.strip_prefix("!ruby/hash:"))
    {
        return Err(disallowed(class));
    }
    if tag == "!omap" || tag == "tag:yaml.org,2002:omap" {
        return Err(disallowed("Psych::Omap"));
    }
    if let Some(class) = tag.strip_prefix("!ruby/marshalable:") {
        return Err(disallowed(class));
    }
    Ok(())
}

/// Psych's `/^\/(.*)\/([mixn]*)$/m`: `.` crosses newlines, and `^`/`$`
/// match at any line.
static REGEXP_LITERAL: Lazy = Lazy::new(r"(?m)^\/(.*)\/([mixn]*)$");

fn deserialize(value: &str, quoted: bool, tag: Option<&str>) -> Result<Value, YamlError> {
    if quoted {
        return Ok(Value::Str(value.to_string()));
    }
    let Some(tag) = tag else {
        return tokenize(value);
    };
    match tag {
        "!binary" | "tag:yaml.org,2002:binary" => {
            let bytes = base64_decode(value);
            Ok(Value::Str(String::from_utf8_lossy(&bytes).into_owned()))
        }
        "tag:yaml.org,2002:str" => Ok(Value::Str(value.to_string())),
        "!ruby/object:BigDecimal" => Err(disallowed("BigDecimal")),
        "!ruby/object:DateTime" => Err(disallowed("DateTime")),
        "!ruby/encoding" => Err(YamlError::Other(format!(
            "can't load an Encoding ({value}) in configuration"
        ))),
        "!ruby/object:Complex" => Err(disallowed("Complex")),
        "!ruby/object:Rational" => Err(disallowed("Rational")),
        "!ruby/class" | "!ruby/module" => Err(disallowed(value)),
        "tag:yaml.org,2002:float" | "!float" => match tokenize(value)? {
            Value::Float(f) => Ok(Value::Float(f)),
            Value::Int(i) => Ok(Value::Float(i as f64)),
            // `Float(Integer)`: the nearest double.
            Value::BigInt(d) => Ok(Value::Float(d.parse().unwrap_or(f64::NAN))),
            Value::Str(s) => ruby_float(&s).map(Value::Float).ok_or_else(|| {
                YamlError::Other(format!(
                    "invalid value for Float(): {}",
                    super::value::inspect_str(&s)
                ))
            }),
            Value::Nil => Err(YamlError::Other("can't convert nil into Float".into())),
            other => Err(YamlError::Other(format!(
                "can't convert {} into Float",
                other.inspect()
            ))),
        },
        "!ruby/regexp" => {
            let re = REGEXP_LITERAL.get();
            let (source, flags) = match re.captures(value) {
                Some(c) => (
                    c.at(1).unwrap_or("").to_string(),
                    c.at(2).unwrap_or("").to_string(),
                ),
                // Psych compacts the nil source away and calls `Regexp.new(0)`, a TypeError.
                None => {
                    return Err(YamlError::Other(
                        "no implicit conversion of Integer into String".into(),
                    ));
                }
            };
            let mut options = 0;
            for c in flags.chars() {
                match c {
                    'x' => options |= Regexp::EXTENDED,
                    'i' => options |= Regexp::IGNORECASE,
                    'm' => options |= Regexp::MULTILINE,
                    'n' => options |= Regexp::NOENCODING,
                    _ => {}
                }
            }
            if Regexp::fixed_encoding(&source, options) {
                options |= Regexp::FIXEDENCODING;
            }
            let binary = options & Regexp::NOENCODING != 0 && options & Regexp::FIXEDENCODING != 0;
            let check = if binary {
                super::regex::binary_source(&source, options)
            } else {
                source.clone()
            };
            if let Err(e) = super::regex::compile(&check, options) {
                return Err(YamlError::Other(format!("{e}: /{source}/")));
            }
            Ok(Value::Regexp(Arc::new(Regexp::new(source, options))))
        }
        "!ruby/range" => Err(disallowed("Range")),
        _ => {
            if let Some(c) = STR_TAG.get().captures(tag) {
                return match c.at(1) {
                    Some(class) if !class.is_empty() => Err(disallowed(class)),
                    _ => Ok(Value::Str(value.to_string())),
                };
            }
            if SYM_TAG.is_match(tag) {
                return Ok(Value::Sym(value.to_string()));
            }
            tokenize(value)
        }
    }
}

fn base64_decode(s: &str) -> Vec<u8> {
    let mut out = vec![];
    let mut buf = 0u32;
    let mut bits = 0;
    for c in s.bytes() {
        let v = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            b'=' => break,
            _ => continue,
        } as u32;
        buf = (buf << 6) | v;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((buf >> bits) as u8);
            buf &= (1 << bits) - 1;
        }
    }
    out
}

static STRINGISH: Lazy = Lazy::new(r"^[^\d.:-]?[[:alpha:]_\s!@#$%\^&*(){}<>|/\\~;=]+");

static NULL: Lazy = Lazy::new(r"(?i)^null$");
static TRUE: Lazy = Lazy::new(r"(?i)^(yes|true|on)$");
static FALSE: Lazy = Lazy::new(r"(?i)^(no|false|off)$");
static TIME: Lazy = Lazy::new(
    r"^-?\d{4}-\d{1,2}-\d{1,2}(?:[Tt]|\s+)\d{1,2}:\d\d:\d\d(?:\.\d*)?(?:\s*(?:Z|[-+]\d{1,2}:?(?:\d\d)?))?$",
);
static DATE: Lazy = Lazy::new(r"^\d{4}-(?:1[012]|0\d|\d)-(?:[12]\d|3[01]|0\d|\d)$");
static INF: Lazy = Lazy::new(r"(?i)^\+?\.inf$");
static NEG_INF: Lazy = Lazy::new(r"(?i)^-\.inf$");
static NAN: Lazy = Lazy::new(r"(?i)^\.nan$");
static SYMBOL: Lazy = Lazy::new(r"^:.");
static QUOTED_SYMBOL: Lazy = Lazy::new(r#"^:(["'])(.*)\1"#);
static BASE60_INT: Lazy = Lazy::new(r"^[-+]?[0-9][0-9_]*(:[0-5]?[0-9]){1,2}$");
static BASE60_FLOAT: Lazy = Lazy::new(r"^[-+]?[0-9][0-9_]*(:[0-5]?[0-9]){1,2}\.[0-9_]*$");
static FLOAT: Lazy = Lazy::new(r"^(?:[-+]?([0-9][0-9_,]*)?\.[0-9]*([eE][-+][0-9]+)?)$");
static LONE_DOT: Lazy = Lazy::new(r"\A[-+]?\.\Z");
static INTEGER_LEGACY: Lazy = Lazy::new(
    r"^(?:[-+]?0b[0-1_,]+|[-+]?0[0-7_,]+|[-+]?(?:0|[1-9](?:[0-9]|,[0-9]|_[0-9])*)|[-+]?0x[0-9a-fA-F_,]+)$",
);

/// `Psych::ScalarScanner#tokenize` (non-strict integers).
pub fn tokenize(string: &str) -> Result<Value, YamlError> {
    if string.is_empty() {
        return Ok(Value::Nil);
    }
    if STRINGISH.is_match(string) || string.contains('\n') {
        if string.chars().count() > 5 {
            return Ok(Value::str(string));
        }
        return Ok(if ci_not_ytonf(string) {
            Value::str(string)
        } else if string == "~" || NULL.is_match(string) {
            Value::Nil
        } else if TRUE.is_match(string) {
            Value::Bool(true)
        } else if FALSE.is_match(string) {
            Value::Bool(false)
        } else {
            Value::str(string)
        });
    }
    if TIME.is_match(string) {
        return Err(disallowed("Time"));
    }
    if DATE.is_match(string) {
        return Err(disallowed("Date"));
    }
    if INF.is_match(string) {
        return Ok(Value::Float(f64::INFINITY));
    }
    if NEG_INF.is_match(string) {
        return Ok(Value::Float(f64::NEG_INFINITY));
    }
    if NAN.is_match(string) {
        return Ok(Value::Float(f64::NAN));
    }
    if SYMBOL.is_match(string) {
        if let Some(c) = QUOTED_SYMBOL.get().captures(string) {
            let inner = c.at(2).unwrap_or("");
            return Ok(Value::Sym(
                inner.strip_prefix(':').unwrap_or(inner).to_string(),
            ));
        }
        return Ok(Value::Sym(
            string.strip_prefix(':').unwrap_or(string).to_string(),
        ));
    }
    if BASE60_INT.is_match(string) {
        let parts: Vec<&str> = string.split(':').collect();
        let mut i: i64 = 0;
        for (e, n) in parts.iter().enumerate() {
            let pow = (e as i64 - 2).unsigned_abs() as u32;
            i += ruby_to_i(n) * 60i64.pow(pow);
        }
        return Ok(Value::Int(i));
    }
    if BASE60_FLOAT.is_match(string) {
        let parts: Vec<&str> = string.split(':').collect();
        let mut f: f64 = 0.0;
        for (e, n) in parts.iter().enumerate() {
            let pow = (e as i64 - 2).unsigned_abs() as i32;
            f += ruby_to_f(n) * 60f64.powi(pow);
        }
        return Ok(Value::Float(f));
    }
    if FLOAT.is_match(string) {
        if LONE_DOT.is_match(string) {
            return Ok(Value::str(string));
        }
        let cleaned: String = string.chars().filter(|c| *c != ',' && *c != '_').collect();
        // gsub(/\.([Ee]|$)/, '\1')
        let mut s = String::new();
        let chars: Vec<char> = cleaned.chars().collect();
        let mut i = 0;
        while i < chars.len() {
            if chars[i] == '.' && (i + 1 == chars.len() || matches!(chars[i + 1], 'e' | 'E')) {
                i += 1;
                continue;
            }
            s.push(chars[i]);
            i += 1;
        }
        return Ok(match ruby_float(&s) {
            Some(f) => Value::Float(f),
            None => Value::str(string),
        });
    }
    if INTEGER_LEGACY.is_match(string) {
        let cleaned: String = string.chars().filter(|c| *c != ',' && *c != '_').collect();
        return Ok(match ruby_integer(&cleaned) {
            Some(i) => Value::Int(i),
            None => match ruby_big_integer(&cleaned) {
                Some(digits) => Value::BigInt(digits),
                None => Value::str(string),
            },
        });
    }
    Ok(Value::str(string))
}

/// `/^[^ytonf~]/i` on the first character.
fn ci_not_ytonf(s: &str) -> bool {
    match s.chars().next() {
        Some(c) => !matches!(c.to_ascii_lowercase(), 'y' | 't' | 'o' | 'n' | 'f' | '~'),
        None => false,
    }
}

/// `String#to_i`: leading integer digits (with `_`), 0 if none.
fn ruby_to_i(s: &str) -> i64 {
    let s = s.trim_start();
    let (neg, rest) = match s.as_bytes().first() {
        Some(b'-') => (true, &s[1..]),
        Some(b'+') => (false, &s[1..]),
        _ => (false, s),
    };
    let mut n: i64 = 0;
    for c in rest.chars() {
        match c {
            '0'..='9' => n = n.saturating_mul(10).saturating_add(c as i64 - '0' as i64),
            '_' => {}
            _ => break,
        }
    }
    if neg { -n } else { n }
}

fn ruby_to_f(s: &str) -> f64 {
    let cleaned: String = s.chars().filter(|c| *c != '_').collect();
    let mut end = 0;
    let b = cleaned.as_bytes();
    if end < b.len() && (b[end] == b'-' || b[end] == b'+') {
        end += 1;
    }
    while end < b.len() && (b[end].is_ascii_digit() || b[end] == b'.') {
        end += 1;
    }
    cleaned[..end].parse().unwrap_or(0.0)
}

/// `Kernel#Float` on a cleaned decimal string.
pub fn ruby_float(s: &str) -> Option<f64> {
    let t = s.trim();
    if t.is_empty() {
        return None;
    }
    t.parse::<f64>().ok().filter(|_| {
        !t.eq_ignore_ascii_case("inf")
            && !t.eq_ignore_ascii_case("nan")
            && !t.to_ascii_lowercase().contains("inf")
            && !t.to_ascii_lowercase().contains("nan")
    })
}

/// `Kernel#Integer` on a string (prefixes 0b, 0o, 0x, leading-0 octal).
pub fn ruby_integer(s: &str) -> Option<i64> {
    let (neg, rest) = match s.as_bytes().first() {
        Some(b'-') => (true, &s[1..]),
        Some(b'+') => (false, &s[1..]),
        _ => (false, s),
    };
    let lower = rest.to_ascii_lowercase();
    let (radix, digits) = if let Some(d) = lower.strip_prefix("0b") {
        (2, d)
    } else if let Some(d) = lower.strip_prefix("0x") {
        (16, d)
    } else if let Some(d) = lower.strip_prefix("0o") {
        (8, d)
    } else if lower.len() > 1 && lower.starts_with('0') {
        (8, &lower[1..])
    } else {
        (10, lower.as_str())
    };
    if digits.is_empty() {
        return None;
    }
    let v = i64::from_str_radix(digits, radix).ok()?;
    Some(if neg { -v } else { v })
}

/// `Integer(s)` for a value [`ruby_integer`] can't hold in an `i64`: its
/// decimal digits (with `-` when negative), or `None` when `s` is not an
/// integer in the syntax [`ruby_integer`] accepts.
pub fn ruby_big_integer(s: &str) -> Option<String> {
    let (neg, rest) = match s.as_bytes().first() {
        Some(b'-') => (true, &s[1..]),
        Some(b'+') => (false, &s[1..]),
        _ => (false, s),
    };
    let lower = rest.to_ascii_lowercase();
    let (radix, digits) = if let Some(d) = lower.strip_prefix("0b") {
        (2, d)
    } else if let Some(d) = lower.strip_prefix("0x") {
        (16, d)
    } else if let Some(d) = lower.strip_prefix("0o") {
        (8, d)
    } else if lower.len() > 1 && lower.starts_with('0') {
        (8, &lower[1..])
    } else {
        (10, lower.as_str())
    };
    if digits.is_empty() {
        return None;
    }
    // Little-endian base-10^9 limbs.
    let mut limbs: Vec<u64> = vec![0];
    for c in digits.chars() {
        let mut carry = c.to_digit(radix)? as u64;
        for limb in limbs.iter_mut() {
            let v = *limb * radix as u64 + carry;
            *limb = v % 1_000_000_000;
            carry = v / 1_000_000_000;
        }
        if carry > 0 {
            limbs.push(carry);
        }
    }
    let mut out = String::new();
    if neg && limbs.iter().any(|&l| l != 0) {
        out.push('-');
    }
    out.push_str(&limbs.last().unwrap().to_string());
    for limb in limbs.iter().rev().skip(1) {
        out.push_str(&format!("{limb:09}"));
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn big_integers() {
        assert_eq!(
            t("123456789012345678901234567890"),
            Value::BigInt("123456789012345678901234567890".into())
        );
        assert_eq!(
            t("-9_223_372_036_854_775_809"),
            Value::BigInt("-9223372036854775809".into())
        );
        assert_eq!(
            t("0x10000000000000000"),
            Value::BigInt("18446744073709551616".into())
        );
        assert_eq!(t("9223372036854775807"), Value::Int(i64::MAX));
        assert_eq!(
            deserialize(
                "9223372036854775808",
                false,
                Some("tag:yaml.org,2002:float")
            )
            .unwrap(),
            Value::Float(9223372036854775808.0)
        );
    }

    fn t(s: &str) -> Value {
        tokenize(s).unwrap()
    }

    #[test]
    fn scalars_resolve_like_psych() {
        assert_eq!(t("yes"), Value::Bool(true));
        assert_eq!(t("On"), Value::Bool(true));
        assert_eq!(t("off"), Value::Bool(false));
        assert_eq!(t("y"), Value::str("y"));
        assert_eq!(t("~"), Value::Nil);
        assert_eq!(t("NULL"), Value::Nil);
        assert_eq!(t(""), Value::Nil);
        assert_eq!(t("pending"), Value::str("pending"));
        assert_eq!(t("2.7"), Value::Float(2.7));
        assert_eq!(t("4.0"), Value::Float(4.0));
        assert_eq!(t("1."), Value::Float(1.0));
        assert_eq!(t("."), Value::str("."));
        assert_eq!(t("120"), Value::Int(120));
        assert_eq!(t("1_000"), Value::Int(1000));
        assert_eq!(t("1,000"), Value::Int(1000));
        assert_eq!(t("0x1F"), Value::Int(31));
        assert_eq!(t("017"), Value::Int(15));
        assert_eq!(t("08"), Value::str("08"));
        assert_eq!(t("1:30"), Value::Int(5400)); // sic: Psych quirk
        assert_eq!(t(":foo"), Value::Sym("foo".into()));
        assert_eq!(t(":'foo bar'"), Value::Sym("foo bar".into()));
        assert!(matches!(t(".inf"), Value::Float(f) if f.is_infinite()));
        assert_eq!(t("1e5"), Value::str("1e5"));
        assert_eq!(t("1.5e+3"), Value::Float(1500.0));
        assert_eq!(t("'**/*.rb'"), Value::str("'**/*.rb'"));
        assert_eq!(t("**/*.rb"), Value::str("**/*.rb"));
        assert_eq!(t("1.0.0"), Value::str("1.0.0"));
        assert!(matches!(tokenize("2020-01-01"), Err(YamlError::Disallowed(c)) if c == "Date"));
    }

    #[test]
    fn documents() {
        let (v, dups) = load("a: 1\nb: &x [1, 2]\nc: *x\na: 2\n").unwrap();
        let v = v.unwrap();
        assert_eq!(v.get("a"), Some(&Value::Int(2)));
        assert_eq!(v.get("c"), v.get("b"));
        assert_eq!(dups, vec![("a".to_string(), 1, 4)]);
        let (v, _) = load("base: &b {x: 1, y: 2}\nd:\n  x: 0\n  <<: *b\n").unwrap();
        assert_eq!(v.unwrap().get("d").unwrap().get("x"), Some(&Value::Int(1)));
        let (v, _) = load("r: !ruby/regexp /a.b/i\n").unwrap();
        match v.unwrap().get("r").unwrap() {
            Value::Regexp(r) => {
                assert_eq!(r.source, "a.b");
                assert_eq!(r.options, 1);
            }
            other => panic!("{other:?}"),
        }
        assert!(load("# nothing\n").unwrap().0.is_none());
        assert_eq!(load("---\n").unwrap().0, Some(Value::Nil));
        assert_eq!(
            load("a: |\n  x\n").unwrap().0.unwrap().get("a"),
            Some(&Value::str("x\n"))
        );
    }

    #[test]
    fn loads_regexps_like_psych() {
        // Each checked against `YAML.unsafe_load` (Psych 5.1.2, Ruby 3.3.6).
        let re = |s: &str| match load(s).unwrap().0.unwrap().get("a") {
            Some(Value::Regexp(r)) => (r.source.clone(), r.options),
            v => panic!("{v:?}"),
        };
        assert_eq!(
            re("a: !ruby/regexp '/never # \\p{L}/x'\n"),
            ("never # \\p{L}".into(), 2)
        );
        assert_eq!(re("a: !ruby/regexp /x\\xE9x/n\n"), ("x\\xE9x".into(), 48));
        assert_eq!(re("a: !ruby/regexp /a\\xE9/ni\n"), ("a\\xE9".into(), 49));
        assert_eq!(re("a: !ruby/regexp /ab/n\n"), ("ab".into(), 32));
        assert_eq!(
            re("a: !ruby/regexp \"/\\\\x01 # \\\\p{L}\\n\\\\x01/x\"\n"),
            ("\\x01 # \\p{L}\n\\x01".into(), 2)
        );
        assert_eq!(re("a: !ruby/regexp \"/a/\\n/b/i\"\n"), ("a/\n/b".into(), 1));
        assert_eq!(re("a: !ruby/regexp \"x\\n/a/\"\n"), ("a".into(), 0));
        // A plain scalar ends at ` #`, leaving no `/.../` for Psych to match.
        let err = load("a: !ruby/regexp /never # x/x\n")
            .unwrap_err()
            .message("f");
        assert!(
            err.contains("no implicit conversion of Integer into String"),
            "{err}"
        );
    }

    #[test]
    fn errors_match_psych() {
        // Each checked against `YAMLDuplicationChecker.check` and
        // `YAML.safe_load` (Psych 5.1.2, libyaml 0.2.5).
        let msg = |s: &str| load(s).unwrap_err().message("f");
        assert_eq!(
            msg("A:\n  B: [:be, 1]\n"),
            "(f): did not find expected node content while parsing a flow node at line 2 column 7"
        );
        assert_eq!(
            msg("a: \"\\q\"\n"),
            "(f): found unknown escape character while parsing a quoted scalar at line 1 column 4"
        );
        assert_eq!(
            msg("a: b: c\n"),
            "(f): mapping values are not allowed in this context at line 1 column 5"
        );
        // The whole stream is parsed, not just the first document.
        assert_eq!(
            msg("a: 1\n---\nb: [\n"),
            "(f): did not find expected node content while parsing a flow node at line 4 column 1"
        );
        assert_eq!(
            msg("a: *nope\n"),
            "An alias referenced an unknown anchor: nope"
        );
        let (v, dups) = load("a: 1\n---\nx: 1\nx: 2\n").unwrap();
        assert_eq!(v.unwrap().get("a"), Some(&Value::Int(1)));
        assert_eq!(dups, vec![("x".to_string(), 3, 4)]);
        // A redefined anchor replaces the earlier one.
        let (v, _) = load("a: &x 1\nb: &x 2\nc: *x\n").unwrap();
        assert_eq!(v.unwrap().get("c"), Some(&Value::Int(2)));
    }
}
