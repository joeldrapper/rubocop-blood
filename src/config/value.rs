//! Ruby-like configuration values, as Psych's `safe_load` produces them for
//! RuboCop's configuration (strings, symbols, integers, floats, booleans,
//! nil, regexps, arrays and insertion-ordered hashes with arbitrary keys).
//!
//! Two notions of equality exist, as in Ruby: the derived `Eq`/`Hash` is
//! `eql?` (used for hash keys and `Array#|`, so `1` and `1.0` differ), and
//! [`Value::ruby_eq`] is `==` (so `1 == 1.0`).

use indexmap::IndexMap;
use std::hash::{Hash as StdHash, Hasher};
use std::sync::{Arc, OnceLock};

pub type Hash = IndexMap<Value, Value>;

#[derive(Clone, Debug, Default)]
pub enum Value {
    #[default]
    Nil,
    Bool(bool),
    Int(i64),
    /// An integer outside `i64` (a Ruby Bignum), as its decimal digits
    /// with an optional leading `-`.
    BigInt(String),
    Float(f64),
    Str(String),
    Sym(String),
    Regexp(Arc<Regexp>),
    /// Arrays and hashes are shared, so that cloning a configuration (each
    /// directory's config is the default merged with a few settings) copies
    /// only what changes. Change one with `Arc::make_mut`.
    Array(Arc<Vec<Value>>),
    Hash(Arc<Hash>),
}

/// A Ruby `Regexp`: its source and option bits (`Regexp#options`), compiled
/// lazily with Onigmo-compatible semantics.
#[derive(Debug)]
pub struct Regexp {
    pub source: String,
    pub options: i64,
    compiled: OnceLock<Option<onig::Regex>>,
}

impl Regexp {
    pub const IGNORECASE: i64 = 1;
    pub const EXTENDED: i64 = 2;
    pub const MULTILINE: i64 = 4;
    pub const FIXEDENCODING: i64 = 16;
    pub const NOENCODING: i64 = 32;

    /// Whether Ruby would give a regexp with this (UTF-8) source a fixed
    /// encoding (`Regexp::FIXEDENCODING`): a non-ASCII character, a `\u`
    /// escape above U+007F, or a Unicode property (`\p`, `\P`).
    pub fn fixed_encoding(source: &str) -> bool {
        let b = source.as_bytes();
        let mut i = 0;
        while i < b.len() {
            if b[i] >= 0x80 {
                return true;
            }
            if b[i] == b'\\' && i + 1 < b.len() {
                match b[i + 1] {
                    b'p' | b'P' => return true,
                    b'u' => {
                        let rest = &source[i + 2..];
                        let codes: Vec<&str> = if let Some(body) = rest.strip_prefix('{') {
                            body.split('}')
                                .next()
                                .unwrap_or("")
                                .split_whitespace()
                                .collect()
                        } else {
                            vec![rest.get(..4).unwrap_or("")]
                        };
                        if codes
                            .iter()
                            .any(|c| u32::from_str_radix(c, 16).is_ok_and(|v| v >= 0x80))
                        {
                            return true;
                        }
                    }
                    _ => {}
                }
                i += 2;
                continue;
            }
            i += 1;
        }
        false
    }

    pub fn new(source: String, options: i64) -> Regexp {
        Regexp {
            source,
            options,
            compiled: OnceLock::new(),
        }
    }

    /// `Regexp#match?`. A regexp Onigmo would reject (and so would never
    /// have been loaded upstream) matches nothing.
    pub fn is_match(&self, text: &str) -> bool {
        match self.compiled() {
            Some(re) => re.find(text).is_some(),
            None => false,
        }
    }

    pub fn compiled(&self) -> Option<&onig::Regex> {
        self.compiled
            .get_or_init(|| super::regex::compile(&self.source, self.options).ok())
            .as_ref()
    }
}

impl PartialEq for Regexp {
    fn eq(&self, other: &Self) -> bool {
        self.source == other.source && self.options == other.options
    }
}

impl Value {
    pub fn str(s: impl Into<String>) -> Value {
        Value::Str(s.into())
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_hash(&self) -> Option<&Hash> {
        match self {
            Value::Hash(h) => Some(h),
            _ => None,
        }
    }

    pub fn as_hash_mut(&mut self) -> Option<&mut Hash> {
        match self {
            Value::Hash(h) => Some(Arc::make_mut(h)),
            _ => None,
        }
    }

    /// A hash value.
    pub fn hash(h: Hash) -> Value {
        Value::Hash(Arc::new(h))
    }

    /// An array value.
    pub fn array(a: Vec<Value>) -> Value {
        Value::Array(Arc::new(a))
    }

    pub fn as_array(&self) -> Option<&Vec<Value>> {
        match self {
            Value::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn is_nil(&self) -> bool {
        matches!(self, Value::Nil)
    }

    /// Ruby truthiness: everything but `nil` and `false`.
    pub fn truthy(&self) -> bool {
        !matches!(self, Value::Nil | Value::Bool(false))
    }

    pub fn is_hash(&self) -> bool {
        matches!(self, Value::Hash(_))
    }

    pub fn is_array(&self) -> bool {
        matches!(self, Value::Array(_))
    }

    /// `Hash#[]` with a string key, on a value that may not be a hash.
    pub fn get(&self, key: &str) -> Option<&Value> {
        self.as_hash().and_then(|h| hget(h, key))
    }

    /// Ruby `==`.
    pub fn ruby_eq(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Int(a), Value::Float(b)) | (Value::Float(b), Value::Int(a)) => {
                (*a as f64) == *b
            }
            (Value::Float(a), Value::Float(b)) => a == b,
            (Value::Array(a), Value::Array(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.ruby_eq(y))
            }
            (Value::Hash(a), Value::Hash(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .all(|(k, v)| b.get(k).is_some_and(|w| v.ruby_eq(w)))
            }
            _ => self == other,
        }
    }

    /// `Array(value)`: nil is `[]`, an array is itself, a hash is its pairs,
    /// anything else is wrapped.
    pub fn to_array(&self) -> Vec<Value> {
        match self {
            Value::Nil => vec![],
            Value::Array(a) => (**a).clone(),
            Value::Hash(h) => h
                .iter()
                .map(|(k, v)| Value::array(vec![k.clone(), v.clone()]))
                .collect(),
            v => vec![v.clone()],
        }
    }

    /// `to_s`, as Ruby prints the value in string interpolation.
    pub fn to_s(&self) -> String {
        match self {
            Value::Nil => String::new(),
            Value::Bool(b) => b.to_string(),
            Value::Int(i) => i.to_string(),
            Value::BigInt(s) => s.clone(),
            Value::Float(f) => ruby_float_to_s(*f),
            Value::Str(s) | Value::Sym(s) => s.clone(),
            Value::Regexp(r) => regexp_to_s(r),
            Value::Array(_) | Value::Hash(_) => self.inspect(),
        }
    }

    /// `inspect`, as Ruby 3.3 prints it.
    pub fn inspect(&self) -> String {
        match self {
            Value::Nil => "nil".into(),
            Value::Str(s) => inspect_str(s),
            Value::Sym(s) => {
                if is_plain_symbol(s) {
                    format!(":{s}")
                } else {
                    format!(":{}", inspect_str(s))
                }
            }
            Value::Regexp(r) => {
                let mut flags = String::new();
                if r.options & Regexp::MULTILINE != 0 {
                    flags.push('m');
                }
                if r.options & Regexp::IGNORECASE != 0 {
                    flags.push('i');
                }
                if r.options & Regexp::EXTENDED != 0 {
                    flags.push('x');
                }
                if r.options & Regexp::NOENCODING != 0 {
                    flags.push('n');
                }
                format!("/{}/{flags}", r.source)
            }
            Value::Array(a) => {
                let items: Vec<String> = a.iter().map(Value::inspect).collect();
                format!("[{}]", items.join(", "))
            }
            Value::Hash(h) => {
                if h.is_empty() {
                    return "{}".into();
                }
                let items: Vec<String> = h
                    .iter()
                    .map(|(k, v)| match k {
                        Value::Sym(s) if is_plain_symbol(s) => format!("{s}: {}", v.inspect()),
                        _ => format!("{} => {}", k.inspect(), v.inspect()),
                    })
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            v => v.to_s(),
        }
    }
}

/// `Regexp#to_s`: `(?on-off:source)`, e.g. `(?i-mx:a)`. (Ruby also
/// unwraps a source that is itself one `(?...)` group; not reproduced.)
fn regexp_to_s(r: &Regexp) -> String {
    let on = regexp_flag_str(r.options);
    let off: String = "mix".chars().filter(|c| !on.contains(*c)).collect();
    if off.is_empty() {
        format!("(?{on}:{})", r.source)
    } else {
        format!("(?{on}-{off}:{})", r.source)
    }
}

fn regexp_flag_str(options: i64) -> String {
    let mut s = String::new();
    if options & Regexp::MULTILINE != 0 {
        s.push('m');
    }
    if options & Regexp::IGNORECASE != 0 {
        s.push('i');
    }
    if options & Regexp::EXTENDED != 0 {
        s.push('x');
    }
    s
}

fn is_plain_symbol(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_alphabetic() || c == '_' => {}
        _ => return false,
    }
    let rest: Vec<char> = chars.collect();
    let (body, last) = match rest.last() {
        Some('?' | '!' | '=') => (&rest[..rest.len() - 1], true),
        _ => (&rest[..], false),
    };
    let _ = last;
    body.iter().all(|c| c.is_alphanumeric() || *c == '_')
}

/// `String#inspect` for valid UTF-8 text.
pub fn inspect_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\u{c}' => out.push_str("\\f"),
            '\u{b}' => out.push_str("\\v"),
            '\u{7}' => out.push_str("\\a"),
            '\u{8}' => out.push_str("\\b"),
            '\u{1b}' => out.push_str("\\e"),
            '#' => {
                out.push('#');
                if matches!(chars.peek(), Some('{' | '$' | '@')) {
                    out.pop();
                    out.push_str("\\#");
                }
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02X}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `Hash#[]` with a string key.
pub fn hget<'a>(h: &'a Hash, key: &str) -> Option<&'a Value> {
    h.get(&Value::Str(key.to_string()))
}

pub fn hget_mut<'a>(h: &'a mut Hash, key: &str) -> Option<&'a mut Value> {
    h.get_mut(&Value::Str(key.to_string()))
}

pub fn hkey(key: &str) -> Value {
    Value::Str(key.to_string())
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Nil, Value::Nil) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::BigInt(a), Value::BigInt(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a.to_bits() == b.to_bits() || a == b,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Sym(a), Value::Sym(b)) => a == b,
            (Value::Regexp(a), Value::Regexp(b)) => a == b,
            (Value::Array(a), Value::Array(b)) => a == b,
            (Value::Hash(a), Value::Hash(b)) => {
                a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
            }
            _ => false,
        }
    }
}

impl Eq for Value {}

impl StdHash for Value {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Value::Nil => {}
            Value::Bool(b) => b.hash(state),
            Value::Int(i) => i.hash(state),
            Value::BigInt(s) => s.hash(state),
            Value::Float(f) => {
                let f = if *f == 0.0 { 0.0 } else { *f };
                f.to_bits().hash(state)
            }
            Value::Str(s) | Value::Sym(s) => s.hash(state),
            Value::Regexp(r) => {
                r.source.hash(state);
                r.options.hash(state);
            }
            Value::Array(a) => a.hash(state),
            Value::Hash(h) => h.len().hash(state),
        }
    }
}

/// `Float#to_s`: the shortest round-tripping digits, in fixed notation when
/// the decimal exponent is in -4..=14, otherwise as `d.ddde+XX`.
pub fn ruby_float_to_s(f: f64) -> String {
    if f.is_nan() {
        return "NaN".into();
    }
    if f.is_infinite() {
        return if f > 0.0 {
            "Infinity".into()
        } else {
            "-Infinity".into()
        };
    }
    if f == 0.0 {
        return if f.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    let sci = format!("{:e}", f.abs());
    let (mant, exp) = sci.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let sign = if f < 0.0 { "-" } else { "" };
    if (-4..=14).contains(&exp) {
        // decpt: number of digits before the decimal point.
        let decpt = exp + 1;
        if decpt <= 0 {
            format!("{sign}0.{}{}", "0".repeat((-decpt) as usize), digits)
        } else if decpt as usize >= digits.len() {
            format!(
                "{sign}{}{}.0",
                digits,
                "0".repeat(decpt as usize - digits.len())
            )
        } else {
            let (a, b) = digits.split_at(decpt as usize);
            format!("{sign}{a}.{b}")
        }
    } else {
        let (first, rest) = digits.split_at(1);
        let rest = if rest.is_empty() { "0" } else { rest };
        let esign = if exp < 0 { '-' } else { '+' };
        format!("{sign}{first}.{rest}e{esign}{:02}", exp.abs())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_to_s_matches_ruby() {
        for (f, s) in [
            (1e20, "1.0e+20"),
            (1e15, "1.0e+15"),
            (1e14, "100000000000000.0"),
            (0.0001, "0.0001"),
            (0.00001, "1.0e-05"),
            (2.5e-5, "2.5e-05"),
            (3.3, "3.3"),
            (4.0, "4.0"),
            (-0.0, "-0.0"),
            (1234567890123456.0, "1.234567890123456e+15"),
            (1.0 / 3.0, "0.3333333333333333"),
        ] {
            assert_eq!(ruby_float_to_s(f), s);
        }
    }

    #[test]
    fn eql_and_eq() {
        assert_ne!(Value::Int(1), Value::Float(1.0));
        assert!(Value::Int(1).ruby_eq(&Value::Float(1.0)));
    }
}
