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

    /// Whether Ruby would give a regexp with this (UTF-8) source and these
    /// options a fixed encoding (`Regexp::FIXEDENCODING`). Without `/n`:
    /// a non-ASCII character anywhere, or a `\u` escape above U+007F or a
    /// Unicode property (`\p`, `\P`) outside a comment (`(?#...)`, or `#` to
    /// the end of the line in extended mode). With `/n`: an escaped byte above
    /// 0x7F outside a comment, which makes the regexp binary (ASCII-8BIT).
    pub fn fixed_encoding(source: &str, options: i64) -> bool {
        if options & Self::NOENCODING != 0 {
            return source.is_ascii()
                && Self::escape_outside_comments(source, options, |rest| {
                    super::regex::high_byte_escape(rest).is_some()
                });
        }
        !source.is_ascii()
            || Self::escape_outside_comments(source, options, |rest| match rest.as_bytes()[0] {
                b'p' | b'P' => true,
                b'u' => unicode_escape_above_ascii(&rest[1..]),
                _ => false,
            })
    }

    /// Whether `pred` holds for an escape (given the ASCII text after its
    /// backslash) outside the comments of a regexp.
    fn escape_outside_comments(source: &str, options: i64, pred: impl Fn(&str) -> bool) -> bool {
        let b = source.as_bytes();
        // Extended mode of each open group, innermost last.
        let mut stack = vec![options & Self::EXTENDED != 0];
        let mut class_depth = 0usize;
        let mut i = 0;
        while i < b.len() {
            let extended = *stack.last().unwrap_or(&false);
            match b[i] {
                b'\\' if i + 1 < b.len() => {
                    if pred(&source[i + 1..]) {
                        return true;
                    }
                    i += 2;
                    continue;
                }
                b'[' => class_depth += 1,
                b']' if class_depth > 0 => class_depth -= 1,
                _ if class_depth > 0 => {}
                b'#' if extended => {
                    while i < b.len() && b[i] != b'\n' {
                        i += 1;
                    }
                    continue;
                }
                b'(' if b[i + 1..].starts_with(b"?#") => {
                    // Onigmo ends a comment group at the first unescaped `)`.
                    i += 3;
                    while i < b.len() && b[i] != b')' {
                        i += if b[i] == b'\\' { 2 } else { 1 };
                    }
                }
                b'(' => {
                    let flags = option_flags(&b[i + 1..]);
                    match flags {
                        // `(?x-i)`: changes the rest of the enclosing group.
                        Some((on, b')')) => {
                            if let Some(last) = stack.last_mut() {
                                *last = on.unwrap_or(*last);
                            }
                        }
                        Some((on, _)) => stack.push(on.unwrap_or(extended)),
                        None => stack.push(extended),
                    }
                }
                b')' if stack.len() > 1 => {
                    stack.pop();
                }
                _ => {}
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

    /// Whether this is a binary (ASCII-8BIT) regexp: `/n` with an escaped
    /// byte above 0x7F.
    pub fn binary(&self) -> bool {
        let both = Self::NOENCODING | Self::FIXEDENCODING;
        self.options & both == both
    }

    /// `Regexp#match?`. A regexp Onigmo would reject (and so would never
    /// have been loaded upstream) matches nothing, and so does a binary one
    /// on non-ASCII text, which raises upstream.
    pub fn is_match(&self, text: &str) -> bool {
        if self.binary() && !text.is_ascii() {
            return false;
        }
        match self.regex() {
            Some(re) => re.find(text).is_some(),
            None => false,
        }
    }

    /// The compiled regexp for a cop to match with, or `None` when it can't
    /// match like Ruby's, so the cop runs in the bridge: Onigmo rejects it,
    /// or it is binary (matching it against non-ASCII text raises upstream).
    pub fn compiled(&self) -> Option<&onig::Regex> {
        if self.binary() {
            return None;
        }
        self.regex()
    }

    fn regex(&self) -> Option<&onig::Regex> {
        self.compiled
            .get_or_init(|| {
                if self.binary() {
                    super::regex::compile(&super::regex::binary_source(&self.source), self.options)
                        .ok()
                } else {
                    super::regex::compile(&self.source, self.options).ok()
                }
            })
            .as_ref()
    }
}

/// The extended-mode change of an option group (the text after its `(`,
/// such as `?x-i:` or `?-x)`) and the byte that ends its flags (`:` or `)`),
/// or `None` when the group is not an option group.
fn option_flags(rest: &[u8]) -> Option<(Option<bool>, u8)> {
    let rest = rest.strip_prefix(b"?")?;
    let mut on = None;
    let mut negative = false;
    for &c in rest {
        match c {
            b'-' => negative = true,
            b'x' => on = Some(!negative),
            b'i' | b'm' => {}
            b':' | b')' => return Some((on, c)),
            _ => return None,
        }
    }
    None
}

/// Whether a `\u` escape (the text after `\u`) names a code point above U+007F.
fn unicode_escape_above_ascii(rest: &str) -> bool {
    let codes: Vec<&str> = if let Some(body) = rest.strip_prefix('{') {
        body.split('}')
            .next()
            .unwrap_or("")
            .split_whitespace()
            .collect()
    } else {
        vec![rest.get(..4).unwrap_or("")]
    };
    codes
        .iter()
        .any(|c| u32::from_str_radix(c, 16).is_ok_and(|v| v >= 0x80))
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
    fn fixed_encoding_matches_ruby() {
        // Each checked against `Regexp.new(source, options).fixed_encoding?`
        // (Ruby 3.3.6).
        let (x, n) = (Regexp::EXTENDED, Regexp::NOENCODING);
        for (source, options, fixed) in [
            ("never # \\p{L}", x, false),
            ("a # \u{e9}", x, true),
            ("a # \\u00e9", x, false),
            ("[#] \\p{L}", x, true),
            ("[[#]] \\p{L}", x, true),
            ("\\# \\p{L}", x, true),
            ("a # \\p{L}\nb", x, false),
            ("a # x\n\\p{L}", x, true),
            ("(?x) a # \\p{L}\n", 0, false),
            ("(?x: a # \\p{L}\n)", 0, false),
            ("(?x:a)# \\p{L}", 0, true),
            ("(?-x) # \\p{L}", x, true),
            ("(?-x: # \\p{L})", x, true),
            ("(?x)[a#] # \\p{L}", 0, false),
            ("(?#\\p{L})", 0, false),
            ("a(?#\u{e9})", 0, true),
            ("\\p{L}", 0, true),
            ("\\u00e9", 0, true),
            ("\\u007f", 0, false),
            ("\\xE9", n, true),
            ("\\351", n, true),
            ("\\M-a", n, true),
            ("[\\xE9-\\xFF]", n, true),
            ("a # \\xE9", x | n, false),
            ("(?#\\xE9)", n, false),
            ("\\x7F", n, false),
            ("a", n, false),
        ] {
            assert_eq!(
                Regexp::fixed_encoding(source, options),
                fixed,
                "{source:?} {options}"
            );
        }
    }

    #[test]
    fn binary_regexps_match_only_ascii_text() {
        let both = Regexp::NOENCODING | Regexp::FIXEDENCODING;
        let re = Regexp::new("a|\\xE9|[\\xC0-\\xFF]|\\M-b".into(), both);
        assert!(re.binary());
        assert!(re.compiled().is_none());
        assert!(re.is_match("xa"));
        assert!(!re.is_match("xyz"));
        assert!(!re.is_match("\u{e9}"));
        assert!(!re.is_match("a\u{e9}"));
        // Bytes have no multi-character folds: `/\xDF/in` doesn't match `ss`.
        let ci = |s: &str| Regexp::new(s.into(), both | Regexp::IGNORECASE);
        assert!(!ci("\\xDF").is_match("ss.rb"));
        assert!(!ci("[\\x80-\\xFF]").is_match("ss"));
        assert!(ci("[\\x80-\\xFF]|A").is_match("a"));
        // A meta escape's operand is decoded whole: `[\M-\n-\M-\r]` is
        // 0x8A-0x8D, not a range from `\n`.
        let re = |s: &str| Regexp::new(s.into(), both);
        assert!(!re("[\\M-\\n-\\M-\\r]").is_match("foo.rb"));
        assert!(!re("[\\C-\\M-a-\\M-\\x41]").is_match("foo.rb"));
        assert!(re("\\M-\\C-a|b").is_match("b"));
    }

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
