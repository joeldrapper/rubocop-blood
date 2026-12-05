//! Ruby regexps on Oniguruma, translated to behave like Onigmo in Ruby
//! 3.3.6: Ruby syntax, `m` meaning "dot matches newline", and Ruby's
//! default `(?d)` character set: `\w`, `\d`, `\s` (and their negations)
//! ASCII-only, while `\b`, POSIX brackets and `\p{...}` stay Unicode.
//!
//! Oniguruma's `ONIG_OPTION_WORD_IS_ASCII` and friends can't express that
//! split (they make `\b`, `[[:word:]]`, `[[:digit:]]` and `\p{Word}` ASCII
//! too), and its Ruby syntax rejects the `(?u)`, `(?a)` and `(?d)` options.
//! So [`translate`] rewrites the source first: `\w` becomes
//! `(?-i:[a-zA-Z0-9_])` (ASCII, and not case-folded, as Onigmo's ASCII-range
//! `\w` isn't), `(?u)` regions keep Oniguruma's Unicode classes, `(?a)`
//! regions also get an ASCII `\b`, and the `a`/`d`/`u` flags are dropped
//! from option groups.
//!
//! Known gaps: inside a bracket under `i`, an ASCII `\w` is case-folded
//! (`[\w]` with `i` matches U+212A KELVIN SIGN, Ruby's doesn't); POSIX
//! brackets under `(?a)` stay Unicode; and Oniguruma's Unicode tables are
//! 16.0 where Ruby 3.3.6's are 15.0 (see `DIVERGENCES.md`).

use onig::{Regex, RegexOptions, Syntax};

/// Compiles a Ruby regexp source with `Regexp#options` bits.
pub fn compile(source: &str, options: i64) -> Result<Regex, onig::Error> {
    let mut opts = RegexOptions::REGEX_OPTION_NONE;
    if options & 1 != 0 {
        opts |= RegexOptions::REGEX_OPTION_IGNORECASE;
    }
    if options & 2 != 0 {
        opts |= RegexOptions::REGEX_OPTION_EXTEND;
    }
    if options & 4 != 0 {
        opts |= RegexOptions::REGEX_OPTION_MULTILINE;
    }
    let source = translate(source, options & 1 != 0, options & 2 != 0);
    Regex::with_options(&source, opts, Syntax::ruby())
}

/// The byte an escape (the text after its backslash) stands for and the
/// length of that text, when it is a byte above 0x7F: `\xHH`, a three-digit
/// octal `\NNN`, or a meta escape (`\M-a`, `\M-\C-a`, `\M-\ca`). In a `/n`
/// regexp these make Ruby give it the binary encoding.
pub fn high_byte_escape(rest: &str) -> Option<(u8, usize)> {
    let b = rest.as_bytes();
    match *b.first()? {
        b'x' => {
            let n = b[1..]
                .iter()
                .take(2)
                .take_while(|c| c.is_ascii_hexdigit())
                .count();
            let v = u8::from_str_radix(rest.get(1..1 + n)?, 16).ok()?;
            (v >= 0x80).then_some((v, 1 + n))
        }
        b'2' | b'3' if b.len() >= 3 && b[1..3].iter().all(|c| (b'0'..=b'7').contains(c)) => {
            let v = u8::from_str_radix(&rest[..3], 8).ok()?;
            Some((v, 3))
        }
        // A meta escape is always high; one with an operand left undecoded
        // still makes the regexp binary.
        b'M' if b.get(1) == Some(&b'-') => match meta_operand(&b[2..]) {
            Some((v, n)) => Some((0x80 | v, 2 + n)),
            None => Some((0x80, 2)),
        },
        b'C' if b.get(1) == Some(&b'-') => meta_operand(&b[2..])
            .map(|(v, n)| (control(v), 2 + n))
            .filter(|(v, _)| *v >= 0x80),
        b'c' => meta_operand(&b[1..])
            .map(|(v, n)| (control(v), 1 + n))
            .filter(|(v, _)| *v >= 0x80),
        _ => None,
    }
}

/// The byte that `\M-` or `\C-` applies to (the text after the `-`, or
/// after `\c`) and its length: a plain character, a control or meta escape,
/// or a one-character escape such as `\n` or `\\`.
fn meta_operand(b: &[u8]) -> Option<(u8, usize)> {
    match b {
        [b'\\', b'M', b'-', rest @ ..] => meta_operand(rest).map(|(v, n)| (0x80 | v, 3 + n)),
        [b'\\', b'C', b'-', rest @ ..] => meta_operand(rest).map(|(v, n)| (control(v), 3 + n)),
        [b'\\', b'c', rest @ ..] => meta_operand(rest).map(|(v, n)| (control(v), 2 + n)),
        [b'\\', c, ..] if c.is_ascii() => {
            let v = match c {
                b'n' => b'\n',
                b't' => b'\t',
                b'r' => b'\r',
                b'f' => 0x0c,
                b'v' => 0x0b,
                b'a' => 0x07,
                b'e' => 0x1b,
                b'b' => 0x08,
                b'x' => {
                    let n = b[2..]
                        .iter()
                        .take(2)
                        .take_while(|c| c.is_ascii_hexdigit())
                        .count();
                    let v = u8::from_str_radix(std::str::from_utf8(&b[2..2 + n]).ok()?, 16).ok()?;
                    return Some((v, 2 + n));
                }
                b'0'..=b'7' => {
                    let n = b[1..]
                        .iter()
                        .take(3)
                        .take_while(|c| (b'0'..=b'7').contains(c))
                        .count();
                    let v = u16::from_str_radix(std::str::from_utf8(&b[1..1 + n]).ok()?, 8).ok()?;
                    return Some((v as u8, 1 + n));
                }
                // A Unicode operand is left undecoded.
                b'u' | b'8' | b'9' => return None,
                c => *c,
            };
            Some((v, 2))
        }
        [c, ..] if c.is_ascii() => Some((*c, 1)),
        _ => None,
    }
}

/// `\C-x` in a regexp: the low five bits and the meta bit (`\C-?` is 0x1F
/// here, unlike in a string literal).
fn control(v: u8) -> u8 {
    v & 0x9f
}

/// The byte offsets of the backslashes that start escapes outside the
/// comments of a regexp with these options: `(?#...)`, and `#` to the end of
/// the line where extended mode is on (the options, `(?x)` or `(?x:...)`).
/// An escape in a character class counts; a `#` there is literal.
pub fn escapes_outside_comments(source: &str, options: i64) -> Vec<usize> {
    let b = source.as_bytes();
    let mut out = vec![];
    // Extended mode of each open group, innermost last.
    let mut stack = vec![options & 2 != 0];
    let mut class_depth = 0usize;
    let mut i = 0;
    while i < b.len() {
        let extended = *stack.last().unwrap_or(&false);
        match b[i] {
            b'\\' if i + 1 < b.len() => {
                out.push(i);
                i += 1 + escape_len(&b[i + 1..]);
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
            b'(' => match option_flags(&b[i + 1..]) {
                // `(?x-i)`: changes the rest of the enclosing group, and its
                // `)` closes nothing.
                Some((on, b')', len)) => {
                    if let Some(last) = stack.last_mut() {
                        *last = on.unwrap_or(*last);
                    }
                    i += 1 + len;
                }
                Some((on, _, _)) => stack.push(on.unwrap_or(extended)),
                None => stack.push(extended),
            },
            b')' if stack.len() > 1 => {
                stack.pop();
            }
            _ => {}
        }
        i += 1;
    }
    out
}

/// The length of an escape's text after its backslash: a meta or control
/// escape with its whole operand (`\M-#` is one byte, not a comment), else
/// one character's first byte.
fn escape_len(b: &[u8]) -> usize {
    let operand = |at: usize| meta_operand(&b[at..]).map_or(0, |(_, n)| n);
    match b {
        [b'M' | b'C', b'-', ..] => 2 + operand(2),
        [b'c', ..] => 1 + operand(1),
        _ => 1,
    }
}

/// The extended-mode change of an option group (the text after its `(`,
/// such as `?x-i:` or `?-x)`), the byte that ends its flags (`:` or `)`) and
/// that byte's offset in `rest`, or `None` when the group is not an option
/// group.
fn option_flags(rest: &[u8]) -> Option<(Option<bool>, u8, usize)> {
    let flags = rest.strip_prefix(b"?")?;
    let mut on = None;
    let mut negative = false;
    for (k, &c) in flags.iter().enumerate() {
        match c {
            b'-' => negative = true,
            b'x' => on = Some(!negative),
            // Ruby's charset flags (`(?a)`, `(?d)`, `(?u)`) ride along.
            b'i' | b'm' | b'a' | b'd' | b'u' => {}
            b':' | b')' => return Some((on, c, k + 1)),
            _ => return None,
        }
    }
    None
}

/// A binary (`/n`, ASCII-8BIT) regexp's source (with these options) with
/// each escaped byte above 0x7F outside a comment written as the private-use
/// character `RAW_BYTE_BASE + byte`. Upstream matches a binary regexp only
/// against binary or ASCII-only text (anything else raises). On ASCII-only
/// text neither form can match, and private-use characters have no case
/// folds, so under `/i` no byte comes to match ASCII (U+00DF would match
/// `ss`), while ranges keep their order. Comments are copied as they are.
pub fn binary_source(source: &str, options: i64) -> String {
    let mut out = String::with_capacity(source.len());
    let mut copied = 0;
    for i in escapes_outside_comments(source, options) {
        if i < copied {
            // Part of an escape already translated (`\M-\n`).
            continue;
        }
        if let Some((v, n)) = high_byte_escape(&source[i + 1..]) {
            out.push_str(&source[copied..i]);
            out.push_str(&format!(
                "\\x{{{:X}}}",
                crate::rstring::RAW_BYTE_BASE + v as u32
            ));
            copied = i + 1 + n;
        }
    }
    out.push_str(&source[copied..]);
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CharSet {
    /// `(?d)`, Ruby's default: ASCII `\w\d\s`, Unicode `\b`.
    Default,
    /// `(?u)`: everything Unicode (Oniguruma's own behaviour).
    Unicode,
    /// `(?a)`: ASCII `\w\d\s` and `\b`.
    Ascii,
}

#[derive(Clone, Copy)]
struct Flags {
    icase: bool,
    extended: bool,
    set: CharSet,
}

const W: &str = "a-zA-Z0-9_";
const D: &str = "0-9";
const S: &str = "\\t\\n\\v\\f\\r\\x20";

/// The class contents of an ASCII `\w`, `\d` or `\s`.
fn ascii_class(c: char) -> Option<&'static str> {
    match c.to_ascii_lowercase() {
        'w' => Some(W),
        'd' => Some(D),
        's' => Some(S),
        _ => None,
    }
}

/// Rewrites a Ruby regexp source so Oniguruma (Ruby syntax, no ASCII
/// options) matches what Onigmo matches; see the module docs.
pub fn translate(source: &str, icase: bool, extended: bool) -> String {
    let chars: Vec<char> = source.chars().collect();
    let mut out = String::with_capacity(source.len());
    let mut stack = vec![Flags {
        icase,
        extended,
        set: CharSet::Default,
    }];
    let mut i = 0;
    let mut class_depth = 0usize;
    while i < chars.len() {
        let c = chars[i];
        let top = *stack.last().unwrap();
        if class_depth > 0 {
            match c {
                '\\' if i + 1 < chars.len() => {
                    let e = chars[i + 1];
                    match ascii_class(e).filter(|_| top.set != CharSet::Unicode) {
                        Some(cls) if e.is_ascii_lowercase() => out.push_str(cls),
                        Some(cls) => {
                            out.push_str("[^");
                            out.push_str(cls);
                            out.push(']');
                        }
                        None => {
                            out.push(c);
                            out.push(e);
                        }
                    }
                    i += 2;
                    continue;
                }
                '[' if chars.get(i + 1) == Some(&':') => {
                    // A POSIX bracket: copy through `:]`.
                    let end = (i + 2..chars.len().saturating_sub(1))
                        .find(|&j| chars[j] == ':' && chars[j + 1] == ']');
                    let stop = end.map_or(i + 1, |j| j + 2);
                    out.extend(&chars[i..stop]);
                    i = stop;
                    continue;
                }
                '[' => {
                    class_depth += 1;
                    out.push(c);
                    i += 1;
                    if chars.get(i) == Some(&'^') {
                        out.push('^');
                        i += 1;
                    }
                    if chars.get(i) == Some(&']') {
                        out.push(']');
                        i += 1;
                    }
                    continue;
                }
                ']' => class_depth -= 1,
                _ => {}
            }
            out.push(c);
            i += 1;
            continue;
        }
        match c {
            '\\' if i + 1 < chars.len() => {
                let e = chars[i + 1];
                let neg = e.is_ascii_uppercase();
                if let Some(cls) = ascii_class(e).filter(|_| top.set != CharSet::Unicode) {
                    let caret = if neg { "^" } else { "" };
                    if top.icase {
                        out.push_str(&format!("(?-i:[{caret}{cls}])"));
                    } else {
                        out.push_str(&format!("[{caret}{cls}]"));
                    }
                } else if (e == 'b' || e == 'B') && top.set == CharSet::Ascii {
                    let w = format!("[{W}]");
                    let b = if e == 'b' {
                        format!("(?:(?<={w})(?!{w})|(?<!{w})(?={w}))")
                    } else {
                        format!("(?:(?<={w})(?={w})|(?<!{w})(?!{w}))")
                    };
                    out.push_str(&format!("(?-i:{b})"));
                } else {
                    out.push(c);
                    out.push(e);
                }
                i += 2;
            }
            '[' => {
                class_depth = 1;
                out.push(c);
                i += 1;
                if chars.get(i) == Some(&'^') {
                    out.push('^');
                    i += 1;
                }
                if chars.get(i) == Some(&']') {
                    out.push(']');
                    i += 1;
                }
            }
            '#' if top.extended => {
                let end = (i..chars.len())
                    .find(|&j| chars[j] == '\n')
                    .unwrap_or(chars.len());
                out.extend(&chars[i..end]);
                i = end;
            }
            '(' if chars.get(i + 1) == Some(&'?') && chars.get(i + 2) == Some(&'#') => {
                // `(?#...)`: copy through the first unescaped `)`.
                let mut j = i + 3;
                while j < chars.len() && chars[j] != ')' {
                    j += if chars[j] == '\\' { 2 } else { 1 };
                }
                let end = (j + 1).min(chars.len());
                out.extend(&chars[i..end]);
                i = end;
            }
            '(' if chars.get(i + 1) == Some(&'?') => {
                // An option group: `(?flags)` or `(?flags:`.
                let mut j = i + 2;
                while j < chars.len() && "imxadu-".contains(chars[j]) {
                    j += 1;
                }
                let terminator = chars.get(j).copied();
                if j > i + 2 && matches!(terminator, Some(')') | Some(':')) {
                    let mut f = top;
                    let mut on = true;
                    let mut kept = String::new();
                    for &fc in &chars[i + 2..j] {
                        match fc {
                            '-' => {
                                on = false;
                                kept.push('-');
                            }
                            'i' => {
                                f.icase = on;
                                kept.push('i');
                            }
                            'x' => {
                                f.extended = on;
                                kept.push('x');
                            }
                            'm' => kept.push('m'),
                            // Ruby rejects them after `-`; so will Oniguruma.
                            'a' | 'd' | 'u' if !on => kept.push(fc),
                            'a' => f.set = CharSet::Ascii,
                            'd' => f.set = CharSet::Default,
                            'u' => f.set = CharSet::Unicode,
                            _ => {}
                        }
                    }
                    let kept = kept.trim_end_matches('-').to_string();
                    if terminator == Some(')') {
                        if !kept.is_empty() {
                            out.push_str(&format!("(?{kept})"));
                        }
                        *stack.last_mut().unwrap() = f;
                    } else {
                        out.push_str(&format!("(?{kept}:"));
                        stack.push(f);
                    }
                    i = j + 1;
                } else {
                    out.push(c);
                    stack.push(top);
                    i += 1;
                }
            }
            '(' => {
                out.push(c);
                stack.push(top);
                i += 1;
            }
            ')' => {
                out.push(c);
                if stack.len() > 1 {
                    stack.pop();
                }
                i += 1;
            }
            _ => {
                out.push(c);
                i += 1;
            }
        }
    }
    out
}

/// Whether a case-insensitive Ruby regexp may match differently here than
/// in Onigmo whatever the text: under `i` (the `options` bit or a `(?i`
/// group), a bracket class holding `\w`, `\W`, `\h` or `\H` (rewritten as
/// ASCII ranges that Oniguruma then case-folds, so `[\W_]` matches `s` and
/// `k`), a negated, nested or POSIX class or a class intersection (case
/// folding of classes differs between the engines), or a non-ASCII
/// character with a special case fold in the pattern. A caller that needs
/// Onigmo's exact answer runs the cop in the bridge instead.
///
/// The engines also differ on multi-character folds (`ß` and `ss`, `ﬆ` and
/// `st`) across class, quantifier, group and escape boundaries, which only
/// shows on text holding such characters: see [`has_special_fold`].
pub fn icase_doubt(source: &str, options: i64) -> bool {
    let icase = options & 1 != 0 || option_group_sets_i(source);
    if !icase {
        return false;
    }
    if source.chars().any(special_fold) {
        return true;
    }
    let chars: Vec<char> = source.chars().collect();
    let mut i = 0;
    let mut depth = 0usize;
    while i < chars.len() {
        match chars[i] {
            '\\' => {
                if depth > 0 && matches!(chars.get(i + 1), Some('w' | 'W' | 'h' | 'H')) {
                    return true;
                }
                i += 2;
                continue;
            }
            '[' if depth > 0 => return true,
            '[' => {
                depth = 1;
                if matches!(chars.get(i + 1), Some('^' | ':')) {
                    return true;
                }
                // A leading `]` is a member.
                if chars.get(i + 1) == Some(&']') {
                    i += 1;
                }
            }
            ']' if depth > 0 => depth = 0,
            '&' if depth > 0 && chars.get(i + 1) == Some(&'&') => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

/// `(?i` or `(?mi:` and the like: an option group that turns `i` on.
fn option_group_sets_i(source: &str) -> bool {
    source.match_indices("(?").any(|(at, _)| {
        source[at + 2..]
            .chars()
            .take_while(|c| "imxadu".contains(*c))
            .any(|c| c == 'i')
    })
}

/// Whether `text` holds a character whose case folding Oniguruma and
/// Onigmo may treat differently under `i`: one with a multi-character fold
/// (`ß`, `ﬆ`, `ŉ`, `İ`, ...) or a special single one (`ẞ`, `ſ`, `ı`, the
/// Kelvin and Angstrom signs). A cop matching text against
/// case-insensitive patterns can send such a file to the bridge
/// ([`crate::cops::ConfiguredCop::bridges_file`]).
pub fn has_special_fold(text: &str) -> bool {
    !text.is_ascii() && text.chars().any(special_fold)
}

fn special_fold(c: char) -> bool {
    !c.is_ascii()
        && (c.to_uppercase().nth(1).is_some()
            || c.to_lowercase().nth(1).is_some()
            || matches!(
                c,
                '\u{1E9E}' | '\u{017F}' | '\u{0131}' | '\u{212A}' | '\u{212B}'
            ))
}

/// A regexp compiled once, for patterns that are constants in upstream's
/// source.
pub struct Lazy {
    source: &'static str,
    cell: std::sync::OnceLock<Regex>,
}

impl Lazy {
    pub const fn new(source: &'static str) -> Lazy {
        Lazy {
            source,
            cell: std::sync::OnceLock::new(),
        }
    }

    pub fn get(&self) -> &Regex {
        self.cell
            .get_or_init(|| compile(self.source, 0).expect("built-in regexp compiles"))
    }

    pub fn is_match(&self, text: &str) -> bool {
        self.get().find(text).is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn doubts_case_insensitive_constructs_onigmo_folds_differently() {
        for (src, opts) in [
            (r"[\W_]", 1),
            (r"[a\h]", 1),
            (r"[^a]", 1),
            (r"[[:alpha:]]", 1),
            (r"[a[b]]", 1),
            (r"[a-z&&[^aeiou]]", 1),
            (r"(?i)[\w]", 0),
            (r"(?mi:[^a])", 0),
            ("stra\u{DF}e", 1),
        ] {
            assert!(icase_doubt(src, opts), "{src}");
        }
        for (src, opts) in [
            (r"[\W_]", 0),
            (r"master", 1),
            (r"[a-z]\w+", 1),
            (r"[\]a]", 1),
            (r"(?-i)[^a]", 0),
        ] {
            assert!(!icase_doubt(src, opts), "{src}");
        }
    }

    #[test]
    fn decodes_high_byte_escapes_like_onigmo() {
        // The byte each matches in Ruby 3.3.6 (`Regexp.new(s, 32)`).
        for (escape, byte) in [
            ("M-\\n", 0x8a),
            ("M-a", 0xe1),
            ("M-\\C-a", 0x81),
            ("M-\\ca", 0x81),
            ("C-\\M-a", 0x81),
            ("c\\M-a", 0x81),
            ("M-\\\\", 0xdc),
            ("M-\\x41", 0xc1),
            ("M-\\101", 0xc1),
            ("M-\\C-?", 0x9f),
            ("xE9", 0xe9),
            ("351", 0xe9),
        ] {
            let (v, n) = high_byte_escape(escape).unwrap();
            assert_eq!((v, n), (byte, escape.len()), "{escape}");
        }
        assert_eq!(high_byte_escape("x41"), None);
        assert_eq!(high_byte_escape("C-a"), None);
    }

    #[test]
    fn finds_special_folds_in_text() {
        assert!(has_special_fold("Stra\u{DF}e"));
        assert!(has_special_fold("ma\u{FB06}er"));
        assert!(has_special_fold("\u{212A}elvin"));
        assert!(has_special_fold("\u{130}"));
        assert!(!has_special_fold("caf\u{E9} master"));
    }

    #[test]
    fn ascii_classes_like_ruby() {
        let d = compile(r"\A\d\z", 0).unwrap();
        assert!(d.find("1").is_some());
        assert!(d.find("\u{0661}").is_none());
        let alpha = compile(r"\A[[:alpha:]]\z", 0).unwrap();
        assert!(alpha.find("é").is_some());
        let dot = compile(r"a.b", 4).unwrap();
        assert!(dot.find("a\nb").is_some());
        let nodot = compile(r"a.b", 0).unwrap();
        assert!(nodot.find("a\nb").is_none());
    }

    fn m(re: &str, opts: i64, s: &str) -> bool {
        compile(re, opts).unwrap().find(s).is_some()
    }

    #[test]
    fn character_sets_like_onigmo() {
        // Each checked against Ruby 3.3.6.
        assert!(!m(r"\w", 0, "é"));
        assert!(m(r"\W", 0, "é"));
        assert!(!m(r"a\b", 0, "aé")); // `\b` is Unicode
        assert!(!m(r"a\b", 0, "a²"));
        assert!(m(r"a\B", 0, "aé"));
        assert!(m(r"\p{Word}", 0, "é"));
        assert!(m(r"[[:word:]]", 0, "é"));
        assert!(m(r"[[:digit:]]", 0, "\u{0661}"));
        assert!(!m(r"\d", 0, "\u{0661}"));
        assert!(m(r"[[:space:]]", 0, "\u{3000}"));
        assert!(!m(r"\s", 0, "\u{3000}"));
        assert!(m(r"\s", 0, "\u{0B}"));
        assert!(!m(r"[\w]", 0, "é"));
        assert!(m(r"[^\W]", 0, "a") && !m(r"[^\W]", 0, "é"));
        assert!(!m(r"[\w&&[^_]]", 0, "_"));
        // Not case-folded: KELVIN SIGN and LONG S.
        assert!(!m(r"\w", 1, "\u{212A}"));
        assert!(m(r"\W", 1, "\u{212A}"));
        assert!(!m(r"\w", 1, "\u{017F}"));
        assert!(m(r"\w", 1, "K"));
        // `(?u)`, `(?a)`, `(?d)`.
        assert!(m(r"(?u)\w", 0, "é"));
        assert!(m(r"(?u:\w)", 0, "é"));
        assert!(!m(r"(?u:x)\w", 0, "xé"));
        assert!(m(r"(?a)a\b", 0, "aé"));
        assert!(compile(r"(?-u)x", 0).is_err());
        assert!(m(r"(?u-i)\w", 0, "é"));
        // Extended mode: comments and whitespace.
        assert!(m("a # [\n b", 2, "ab"));
        assert!(m(r"(?#[)\w", 0, "a"));
        assert!(!m(r"(?#a\)(?u)\w", 0, "é") && m(r"(?#a\)(?u)\w", 0, "a"));
        assert!(m(r"(?#a\\)x", 0, "x"));
        // A literal `]` first in a class.
        assert!(m(r"[]a]", 0, "]"));
    }

    #[test]
    fn translation() {
        assert_eq!(translate(r"\w+", false, false), "[a-zA-Z0-9_]+");
        assert_eq!(translate(r"\w", true, false), "(?-i:[a-zA-Z0-9_])");
        assert_eq!(translate(r"[\d.]", false, false), "[0-9.]");
        assert_eq!(translate(r"\\w", false, false), r"\\w");
        assert_eq!(translate(r"(?mu)\w", false, false), r"(?m)\w");
        assert_eq!(translate(r"(?u:\w)\w", false, false), r"(?:\w)[a-zA-Z0-9_]");
        assert_eq!(translate(r"\p{Word}\b", false, false), r"\p{Word}\b");
    }
}
