//! Token values (`Token#text`) as `RuboCop::AST::PrismLexer` computes them:
//! string unescaping, heredoc whitespace trimming and the `to_s` of numeric
//! literals. Ported from rubocop-ast 1.53.0 `lib/rubocop/ast/prism_lexer.rb`
//! (itself Prism 2.1's `Prism::Translation::Parser::Lexer`); the Ruby method
//! each function mirrors is named in its doc comment.

/// `interpolation?(quote)`.
pub fn interpolation(quote: &[u8]) -> bool {
    !quote.ends_with(b"'")
        && !(quote.starts_with(b"%q")
            || quote.starts_with(b"%w")
            || quote.starts_with(b"%i")
            || quote.starts_with(b"%s"))
}

/// `regexp?(quote)`.
pub fn regexp(quote: &[u8]) -> bool {
    quote == b"/" || quote.starts_with(b"%r")
}

/// `percent_array?(quote)`.
pub fn percent_array(quote: &[u8]) -> bool {
    quote.starts_with(b"%w")
        || quote.starts_with(b"%W")
        || quote.starts_with(b"%i")
        || quote.starts_with(b"%I")
}

/// Ruby's `\s`: `[ \t\n\v\f\r]`.
pub fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// The last character of `s` (UTF-8, or the last byte if that is not a
/// character boundary), as `quote[-1]`.
fn last_char(s: &[u8]) -> &[u8] {
    if s.is_empty() {
        return s;
    }
    let mut i = s.len() - 1;
    while i > 0 && (s[i] & 0xC0) == 0x80 && s.len() - i < 4 {
        i -= 1;
    }
    &s[i..]
}

/// `DELIMITER_SYMMETRY`.
fn symmetric(d: &[u8]) -> Option<u8> {
    match d {
        b"[" => Some(b']'),
        b"(" => Some(b')'),
        b"{" => Some(b'}'),
        b"<" => Some(b'>'),
        _ => None,
    }
}

const REGEXP_META: &[u8] = b"\\$()*+.<>?[]^{|}";

/// `unescape_string(string, quote)`.
pub fn unescape_string(s: &[u8], quote: &[u8]) -> Vec<u8> {
    if quote == b"<<'" || !s.contains(&b'\\') {
        return s.to_vec();
    }
    let delimiter = last_char(quote);
    if regexp(quote) {
        if delimiter.len() == 1 && REGEXP_META.contains(&delimiter[0]) {
            s.to_vec()
        } else {
            // gsub(/\\(delimiter)/, '\1')
            let mut out = Vec::with_capacity(s.len());
            let mut i = 0;
            while i < s.len() {
                if s[i] == b'\\' && !delimiter.is_empty() && s[i + 1..].starts_with(delimiter) {
                    out.extend_from_slice(delimiter);
                    i += 1 + delimiter.len();
                } else {
                    out.push(s[i]);
                    i += 1;
                }
            }
            out
        }
    } else if interpolation(quote) {
        let mut out = Vec::with_capacity(s.len());
        let mut sc = Scanner { s, pos: 0 };
        while let Some(bs) = s[sc.pos..].iter().position(|&b| b == b'\\') {
            out.extend_from_slice(&s[sc.pos..sc.pos + bs]);
            sc.pos += bs + 1;
            escape_read(&mut out, &mut sc, false, false);
        }
        out.extend_from_slice(&s[sc.pos..]);
        out
    } else {
        // gsub(/\\([\\#{delimiters}])/, '\1')
        let d = if delimiter.len() == 1 {
            Some(delimiter[0])
        } else {
            None
        };
        let sym = symmetric(delimiter);
        let mut out = Vec::with_capacity(s.len());
        let mut i = 0;
        while i < s.len() {
            if s[i] == b'\\' {
                if let Some(&n) = s.get(i + 1) {
                    if n == b'\\' || Some(n) == d || Some(n) == sym {
                        out.push(n);
                        i += 2;
                        continue;
                    }
                }
                // A multi-byte delimiter (`%q«...«`) can be escaped too.
                if d.is_none() && !delimiter.is_empty() && s[i + 1..].starts_with(delimiter) {
                    out.extend_from_slice(delimiter);
                    i += 1 + delimiter.len();
                    continue;
                }
            }
            out.push(s[i]);
            i += 1;
        }
        out
    }
}

struct Scanner<'a> {
    s: &'a [u8],
    pos: usize,
}

impl Scanner<'_> {
    fn rest(&self) -> &[u8] {
        &self.s[self.pos..]
    }
}

/// `[[:print:]]` at the start of `s`: printable ASCII, or any non-ASCII
/// character (Onigmo's Unicode `print` covers all but controls, which do
/// not occur in source after a backslash in practice).
fn printable_at(s: &[u8]) -> bool {
    match s.first() {
        Some(&b) => (0x20..0x7f).contains(&b) || b >= 0x80,
        None => false,
    }
}

/// `escape_build(value, control, meta)`.
fn escape_build(mut v: u32, control: bool, meta: bool) -> u8 {
    if control {
        v &= 0x9f;
    }
    if meta {
        v |= 0x80;
    }
    // `[bytes].pack('C')` keeps the low 8 bits.
    (v & 0xff) as u8
}

fn push_codepoint(out: &mut Vec<u8>, cp: u32) {
    if let Some(c) = char::from_u32(cp) {
        let mut buf = [0u8; 4];
        out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
    }
}

/// `escape_read(result, scanner, control, meta)`.
fn escape_read(out: &mut Vec<u8>, sc: &mut Scanner<'_>, control: bool, meta: bool) {
    let r = sc.rest();
    let Some(&c) = r.first() else {
        return;
    };
    if c == b'\n' {
        sc.pos += 1;
        return;
    }
    let simple = match c {
        b'a' => Some(0x07),
        b'b' => Some(0x08),
        b'e' => Some(0x1b),
        b'f' => Some(0x0c),
        b'n' => Some(b'\n'),
        b'r' => Some(b'\r'),
        b's' => Some(b' '),
        b't' => Some(b'\t'),
        b'v' => Some(0x0b),
        b'\\' => Some(b'\\'),
        _ => None,
    };
    if let Some(v) = simple {
        // `append_bytes(result, value)`: not affected by control/meta.
        out.push(v);
        sc.pos += 1;
        return;
    }
    if (b'0'..=b'7').contains(&c) {
        let n = r
            .iter()
            .take(3)
            .take_while(|b| (b'0'..=b'7').contains(b))
            .count();
        let v = r[..n]
            .iter()
            .fold(0u32, |a, &d| a * 8 + u32::from(d - b'0'));
        out.push(escape_build(v, control, meta));
        sc.pos += n;
        return;
    }
    if c == b'x' {
        let n = r[1..]
            .iter()
            .take(2)
            .take_while(|b| b.is_ascii_hexdigit())
            .count();
        if n > 0 {
            let v = u32::from_str_radix(std::str::from_utf8(&r[1..1 + n]).unwrap(), 16).unwrap();
            out.push(escape_build(v, control, meta));
            sc.pos += 1 + n;
            return;
        }
    }
    if c == b'u' {
        if r.len() >= 5 && r[1..5].iter().all(u8::is_ascii_hexdigit) {
            let v = u32::from_str_radix(std::str::from_utf8(&r[1..5]).unwrap(), 16).unwrap();
            push_codepoint(out, v);
            sc.pos += 5;
            return;
        }
        if r.starts_with(b"u{}") {
            sc.pos += 3;
            return;
        }
        if r.get(1) == Some(&b'{') {
            // /u{.*?}/: up to the first `}` on the line.
            if let Some(close) = r[2..].iter().position(|&b| b == b'}' || b == b'\n') {
                if r[2 + close] == b'}' {
                    for word in r[2..2 + close]
                        .split(|b| is_space(*b))
                        .filter(|w| !w.is_empty())
                    {
                        push_codepoint(out, ruby_hex(word));
                    }
                    sc.pos += 3 + close;
                    return;
                }
            }
        }
    }
    // /c\\?(?=[[:print:]])|C-\\?(?=[[:print:]])/
    let ctl_len = if c == b'c' {
        Some(1)
    } else if r.starts_with(b"C-") {
        Some(2)
    } else {
        None
    };
    if let Some(n) = ctl_len {
        let with_bs = r.get(n) == Some(&b'\\');
        if with_bs && printable_at(&r[n + 1..]) {
            sc.pos += n + 1;
            return escape_read(out, sc, true, meta);
        }
        if printable_at(&r[n..]) {
            sc.pos += n;
            return escape_read(out, sc, true, meta);
        }
    }
    if r.starts_with(b"M-") {
        let with_bs = r.get(2) == Some(&b'\\');
        if with_bs && printable_at(&r[3..]) {
            sc.pos += 3;
            return escape_read(out, sc, control, true);
        }
        if printable_at(&r[2..]) {
            sc.pos += 2;
            return escape_read(out, sc, control, true);
        }
    }
    sc.pos += 1;
    if control && c == b'?' {
        out.push(escape_build(0x7f, false, meta));
    } else {
        out.push(escape_build(u32::from(c), control, meta));
    }
}

/// `String#hex` for the words of `\u{...}`: an optional sign and `0x`, then
/// hex digits (underscores between them allowed); 0 when there are none.
fn ruby_hex(w: &[u8]) -> u32 {
    let mut s = w;
    let neg = s.first() == Some(&b'-');
    if matches!(s.first(), Some(b'-' | b'+')) {
        s = &s[1..];
    }
    if s.len() >= 2 && s[0] == b'0' && (s[1] | 0x20) == b'x' {
        s = &s[2..];
    }
    let mut v: u32 = 0;
    let mut prev_digit = false;
    for &b in s {
        if b == b'_' && prev_digit {
            prev_digit = false;
            continue;
        }
        match (b as char).to_digit(16) {
            Some(d) => {
                v = v.saturating_mul(16).saturating_add(d);
                prev_digit = true;
            }
            None => break,
        }
    }
    if neg { u32::MAX } else { v }
}

/// `percent_array_unescape(string)`:
/// `gsub(/(\\)+[ \f\n\r\t\v]/)`, dropping one backslash from odd runs.
pub fn percent_array_unescape(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        if s[i] == b'\\' {
            let n = s[i..].iter().take_while(|&&b| b == b'\\').count();
            let next = s.get(i + n).copied();
            let odd_ws = n % 2 == 1 && next.is_some_and(is_space);
            out.extend(std::iter::repeat_n(b'\\', if odd_ws { n - 1 } else { n }));
            i += n;
        } else {
            out.push(s[i]);
            i += 1;
        }
    }
    out
}

/// `percent_array_leading_whitespace(string)`.
pub fn percent_array_leading_whitespace(s: &[u8]) -> usize {
    if s.starts_with(b"\n") {
        return 1;
    }
    s.iter().take_while(|&&b| b != b'\n').count()
}

/// `simplify_string?(value, quote)`.
pub fn simplify_string(value: &[u8], quote: &[u8]) -> bool {
    match quote {
        b"'" => !value.contains(&b'\n'),
        b"\"" => lines(value).all(|line| {
            if !line.ends_with(b"\n") {
                return true;
            }
            let body = &line[..line.len() - 1];
            body.iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 1
        }),
        _ => false,
    }
}

/// `String#lines`: split after each `\n`.
pub fn lines(s: &[u8]) -> impl Iterator<Item = &[u8]> {
    let mut rest = s;
    std::iter::from_fn(move || {
        if rest.is_empty() {
            return None;
        }
        let n = rest
            .iter()
            .position(|&b| b == b'\n')
            .map_or(rest.len(), |i| i + 1);
        let (line, tail) = rest.split_at(n);
        rest = tail;
        Some(line)
    })
}

/// `String#chomp` (no argument): drops one trailing `\r\n`, `\n` or `\r`.
pub fn chomp(s: &[u8]) -> &[u8] {
    if let Some(t) = s.strip_suffix(b"\r\n") {
        t
    } else if let Some(t) = s.strip_suffix(b"\n") {
        t
    } else if let Some(t) = s.strip_suffix(b"\r") {
        t
    } else {
        s
    }
}

/// `trim_heredoc_whitespace(string, heredoc)`.
pub fn trim_heredoc_whitespace(s: &[u8], common: u64) -> &[u8] {
    let mut trimmed_ws: u64 = 0;
    let mut chars = 0;
    while chars < s.len() && (s[chars] == b'\t' || s[chars] == b' ') && trimmed_ws < common {
        if s[chars] == b'\t' {
            trimmed_ws = (trimmed_ws / 8 + 1) * 8;
            if trimmed_ws > common {
                break;
            }
        } else {
            trimmed_ws += 1;
        }
        chars += 1;
    }
    &s[chars..]
}

// ---- numbers -------------------------------------------------------------

/// Digits of `Integer(value)` (sign, `0b`/`0o`/`0d`/`0x`/`0` prefixes,
/// single underscores between digits), or `None` for an `ArgumentError`.
fn ruby_integer(value: &[u8]) -> Option<(bool, Vec<u8>, u32)> {
    let mut s = value;
    let mut neg = false;
    if let Some(&c) = s.first() {
        if c == b'-' || c == b'+' {
            neg = c == b'-';
            s = &s[1..];
        }
    }
    let (base, digits) = if s.len() > 1 && s[0] == b'0' {
        match s[1] {
            b'x' | b'X' => (16, &s[2..]),
            b'b' | b'B' => (2, &s[2..]),
            b'o' | b'O' => (8, &s[2..]),
            b'd' | b'D' => (10, &s[2..]),
            b'_' => (8, &s[2..]),
            b'0'..=b'7' => (8, &s[1..]),
            _ => (10, s),
        }
    } else {
        (10, s)
    };
    if digits.is_empty() || digits[0] == b'_' || digits.ends_with(b"_") {
        return None;
    }
    let mut out = Vec::with_capacity(digits.len());
    let mut prev_us = false;
    for &b in digits {
        if b == b'_' {
            if prev_us {
                return None;
            }
            prev_us = true;
            continue;
        }
        prev_us = false;
        let d = (b as char).to_digit(base)?;
        out.push(d as u8);
    }
    Some((neg, out, base))
}

/// Decimal string of digits in `base` (arbitrary precision).
fn to_decimal(neg: bool, digits: &[u8], base: u32) -> String {
    // Little-endian limbs of 10^9.
    let mut limbs: Vec<u64> = vec![0];
    for &d in digits {
        let mut carry = u64::from(d);
        for l in limbs.iter_mut() {
            let v = *l * u64::from(base) + carry;
            *l = v % 1_000_000_000;
            carry = v / 1_000_000_000;
        }
        while carry > 0 {
            limbs.push(carry % 1_000_000_000);
            carry /= 1_000_000_000;
        }
    }
    let mut s = String::new();
    let is_zero = limbs.iter().all(|&l| l == 0);
    if neg && !is_zero {
        s.push('-');
    }
    let mut it = limbs.iter().rev();
    s.push_str(&it.next().unwrap().to_string());
    for l in it {
        s.push_str(&format!("{l:09}"));
    }
    s
}

/// `parse_integer(value).to_s`.
pub fn integer_text(value: &[u8]) -> String {
    match ruby_integer(value) {
        Some((neg, digits, base)) => to_decimal(neg, &digits, base),
        None => "0".into(),
    }
}

/// `Float#to_s`.
pub fn float_to_s(f: f64) -> String {
    if f.is_nan() {
        return "NaN".into();
    }
    if f.is_infinite() {
        return if f > 0.0 { "Infinity" } else { "-Infinity" }.into();
    }
    if f == 0.0 {
        return if f.is_sign_negative() { "-0.0" } else { "0.0" }.into();
    }
    let e = format!("{:e}", f.abs()); // shortest round-trip digits
    let (mant, exp) = e.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let decpt = exp + 1;
    let mut s = String::new();
    if f < 0.0 {
        s.push('-');
    }
    if decpt > 0 && decpt <= 15 {
        let d = decpt as usize;
        if digits.len() <= d {
            s.push_str(&digits);
            s.push_str(&"0".repeat(d - digits.len()));
            s.push_str(".0");
        } else {
            s.push_str(&digits[..d]);
            s.push('.');
            s.push_str(&digits[d..]);
        }
    } else if decpt <= 0 && decpt > -4 {
        s.push_str("0.");
        s.push_str(&"0".repeat((-decpt) as usize));
        s.push_str(&digits);
    } else {
        s.push_str(&digits[..1]);
        s.push('.');
        s.push_str(if digits.len() > 1 { &digits[1..] } else { "0" });
        s.push_str(&format!(
            "e{}{:02}",
            if exp < 0 { '-' } else { '+' },
            exp.abs()
        ));
    }
    s
}

/// `Float(value)` for a float literal's source (underscores allowed).
fn ruby_float(value: &[u8]) -> Option<f64> {
    let s: String = std::str::from_utf8(value)
        .ok()?
        .chars()
        .filter(|c| *c != '_')
        .collect();
    s.parse::<f64>().ok()
}

/// `parse_float(value).to_s`.
pub fn float_text(value: &[u8]) -> String {
    float_to_s(ruby_float(value).unwrap_or(0.0))
}

/// Decimal digits (most significant first) divided by a small `d`, if
/// exact.
fn div_small(digits: &[u8], d: u32) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(digits.len());
    let mut rem: u32 = 0;
    for &x in digits {
        let cur = rem * 10 + u32::from(x);
        out.push((cur / d) as u8);
        rem = cur % d;
    }
    if rem != 0 {
        return None;
    }
    let lead = out
        .iter()
        .take_while(|&&x| x == 0)
        .count()
        .min(out.len().saturating_sub(1));
    Some(out[lead..].to_vec())
}

/// `Rational(value)` for a decimal literal (`1`, `1.5`, `1_000`), reduced,
/// in arbitrary precision: numerator and denominator digits.
fn rational_parts(value: &[u8]) -> Option<(bool, String, String)> {
    let s: String = std::str::from_utf8(value)
        .ok()?
        .chars()
        .filter(|c| *c != '_')
        .collect();
    let (neg, s) = match s.strip_prefix('-') {
        Some(r) => (true, r.to_string()),
        None => (false, s.strip_prefix('+').unwrap_or(&s).to_string()),
    };
    let (int, frac) = s.split_once('.').unwrap_or((&s, ""));
    if int.is_empty() || !int.bytes().chain(frac.bytes()).all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut num: Vec<u8> = int.bytes().chain(frac.bytes()).map(|b| b - b'0').collect();
    let lead = num
        .iter()
        .take_while(|&&x| x == 0)
        .count()
        .min(num.len() - 1);
    num.drain(..lead);
    // The denominator is 10^k = 2^k * 5^k: cancel the common 2s and 5s.
    let (mut twos, mut fives) = (frac.len(), frac.len());
    if num == [0] {
        return Some((false, "0".into(), "1".into()));
    }
    while twos > 0 {
        match div_small(&num, 2) {
            Some(n) => {
                num = n;
                twos -= 1;
            }
            None => break,
        }
    }
    while fives > 0 {
        match div_small(&num, 5) {
            Some(n) => {
                num = n;
                fives -= 1;
            }
            None => break,
        }
    }
    let mut den: Vec<u8> = vec![1];
    for f in std::iter::repeat_n(2u32, twos).chain(std::iter::repeat_n(5u32, fives)) {
        let mut carry = 0u32;
        for d in den.iter_mut().rev() {
            let v = u32::from(*d) * f + carry;
            *d = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            den.insert(0, (carry % 10) as u8);
            carry /= 10;
        }
    }
    let digits = |v: &[u8]| v.iter().map(|d| (b'0' + d) as char).collect::<String>();
    Some((neg, digits(&num), digits(&den)))
}

/// `parse_rational(value).to_s`.
pub fn rational_text(value: &[u8]) -> String {
    let v = value.strip_suffix(b"r").unwrap_or(value);
    if v.len() > 1 && v[0] == b'0' && matches!(v[1] | 0x20, b'b' | b'o' | b'd' | b'x') {
        return format!("{}/1", integer_text(v));
    }
    match rational_parts(v) {
        Some((neg, n, d)) => format!("{}{n}/{d}", if neg && n != "0" { "-" } else { "" }),
        None => "0/1".into(),
    }
}

/// `parse_complex(value).to_s`.
pub fn imaginary_text(value: &[u8]) -> String {
    let v = value.strip_suffix(b"i").unwrap_or(value);
    let imag = if v.ends_with(b"r") {
        rational_text(v)
    } else if v.len() > 1 && v[0] == b'0' && matches!(v[1] | 0x20, b'b' | b'o' | b'd' | b'x') {
        integer_text(v)
    } else if v.iter().any(|b| matches!(b, b'.' | b'e' | b'E')) {
        float_text(v)
    } else {
        integer_text(v)
    };
    if let Some(pos) = imag.strip_prefix('-') {
        format!("0-{pos}i")
    } else {
        format!("0+{imag}i")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers() {
        assert_eq!(integer_text(b"0x1f"), "31");
        assert_eq!(integer_text(b"0_17"), "15");
        assert_eq!(integer_text(b"+5"), "5");
        assert_eq!(integer_text(b"1_000"), "1000");
        assert_eq!(
            integer_text(b"123456789012345678901234567890"),
            "123456789012345678901234567890"
        );
        assert_eq!(float_text(b"1_000.5"), "1000.5");
        assert_eq!(float_text(b"1e20"), "1.0e+20");
        assert_eq!(float_text(b"1e15"), "1.0e+15");
        assert_eq!(float_text(b"1e14"), "100000000000000.0");
        assert_eq!(float_text(b"0.0001"), "0.0001");
        assert_eq!(float_text(b"1e-5"), "1.0e-05");
        assert_eq!(float_text(b"1.5"), "1.5");
        assert_eq!(rational_text(b"1.5r"), "3/2");
        assert_eq!(rational_text(b"3r"), "3/1");
        assert_eq!(rational_text(b"0.25r"), "1/4");
        assert_eq!(rational_text(b"1_0.50r"), "21/2");
        assert_eq!(
            rational_text(b"1234567890123456789012345678901234567890r"),
            "1234567890123456789012345678901234567890/1"
        );
        assert_eq!(
            rational_text(b"0.1234567890123456789012345678901234567890r"),
            "123456789012345678901234567890123456789/1000000000000000000000000000000000000000"
        );
        assert_eq!(imaginary_text(b"1i"), "0+1i");
        assert_eq!(imaginary_text(b"1.5i"), "0+1.5i");
        assert_eq!(imaginary_text(b"3ri"), "0+3/1i");
    }

    #[test]
    fn unescape() {
        assert_eq!(unescape_string(b"a\\nb", b"\""), b"a\nb");
        assert_eq!(unescape_string(b"a\\'b\\\\", b"'"), b"a'b\\");
        assert_eq!(unescape_string(b"\\)\\(", b"%q("), b")(");
        assert_eq!(unescape_string(b"a\\/b", b"/"), b"a/b");
        assert_eq!(
            unescape_string(b"\\u00e9\\x41\\101\\M-a\\C-a\\c?", b"\""),
            [0xc3, 0xa9, b'A', b'A', 0x07, 0x07, 0x7f]
        );
        assert_eq!(unescape_string(b"\\u{41 42}", b"\""), b"AB");
        // ESCAPES wins over the meta/control flags, as upstream.
        assert_eq!(unescape_string(b"\\M-b\\C-b", b"\""), [0x08, 0x08]);
        assert_eq!(unescape_string(b"\\M-x\\C-x", b"\""), [0xf8, 0x18]);
        assert_eq!(percent_array_unescape(b"a\\ b\\\\ c"), b"a b\\\\ c");
    }
}
