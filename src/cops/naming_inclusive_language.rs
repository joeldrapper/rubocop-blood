//! `Naming/InclusiveLanguage`, on upstream's token stream.
//!
//! Upstream (rubocop 1.92.3) never looks at the AST: `on_new_investigation`
//! scans the file path (`CheckFilepaths`, one global offense) and then every
//! token of `processed_source.tokens` whose type its `Check*` options enable
//! (`tIDENTIFIER`, `tCONSTANT`, `tIVAR`/`tCVAR`/`tGVAR`, `tSYMBOL`,
//! `tSTRING`/`tSTRING_CONTENT`, `tCOMMENT`). So there is no Parser-to-Prism
//! node mapping: the tokens come from [`crate::tokens`] (`FileContext::tokens`),
//! which reproduces upstream's stream for both the Prism lexer (target Ruby
//! 3.3+) and the Parser gem's (earlier targets).
//!
//! Reproduced as upstream does it:
//!
//! * The flagged terms (`Regex` source, the `WholeWord` wrapper around the
//!   term, or the term itself) are joined with `|` into one case-insensitive
//!   regexp, compiled with Onigmo semantics (`config::regex`); every
//!   `AllowedRegex` (blank strings become empty alternatives, an upstream
//!   quirk) is joined into another, whose matches are masked with `*` (one
//!   per character) before scanning. Scanning and masking follow
//!   `String#scan`/`#gsub`: an empty match advances one character.
//! * `WholeWord`'s wrapper is compiled with its `[\W_]` brackets inside
//!   `(?-i:...)`, which is what Ruby's `/[\W_]/i` means (Onigmo doesn't
//!   case-fold an ASCII `\W`); as written, `config::regex` would let it
//!   match `s` and `k` (case folds of U+017F and U+212A), so `users` would
//!   be a whole-word `user`. The hash key keeps upstream's source.
//! * Ruby compiles each of these regexps (no fixed encoding unless its
//!   source has a non-ASCII character, or a `\u`/`\p` escape outside a
//!   comment: `fixed_encoding`) for US-ASCII first, and recompiles it
//!   for a string's encoding when that string is not ASCII-only, keeping
//!   the recompiled pattern from then on (`re.c` swaps it into the
//!   `Regexp`), so a 7-bit UTF-8 string matched later uses it too.
//!   Compiled for UTF-8, `[\W_]` under `i` also matches the ASCII
//!   sequences that are the full case folds of a non-word character
//!   (`ss`, `st`, `ff`, `fi`, `fl` from `ß`/`ﬆ`/`ﬀ`/`ﬁ`/`ﬂ`, `ʼn`, and
//!   `i̇`/`ǰ`/`ẖ`/`ẗ`/`ẘ`/`ẙ`/`aʾ` ahead), so after the first non-ASCII
//!   checked token in a file `testuser` contains a whole-word `user`. Each
//!   cop instance (one per file and pass) starts over; each investigation
//!   tracks the state of the flagged regexp and of every term's regexp, and
//!   matches with a second `WholeWord` wrapper written out for UTF-8.
//!   The file path is UTF-8 under a UTF-8 locale and ASCII-8BIT otherwise
//!   (upstream's path when RuboCop finds the files itself or is given file
//!   names under `LANG=C`), so a non-ASCII path such as `ü_stuser.rb` has a
//!   whole-word `user` only under a UTF-8 locale. Not reproduced: a
//!   directory argument under `LANG=C`, where upstream's path is UTF-8.
//! * A file with `# encoding: binary` has ASCII-8BIT tokens, where each
//!   high byte is a non-word character that folds to nothing, even where
//!   the bytes would form valid UTF-8 (`\xC3\xA9user` has a `\buser`). The
//!   text is matched with each high byte as one private-use character
//!   (`binary_text`) and mapped back for the offense range. A fixed-encoding
//!   (UTF-8) regexp raises `Encoding::CompatibilityError` on such text
//!   with a high byte. Not reproduced: a word holding a high byte (a
//!   `Regex` such as `.use`), whose message upstream prints with the raw
//!   byte; a message here is UTF-8, so the byte becomes U+FFFD.
//! * The term a word belongs to is the first flagged term, in configuration
//!   order (a repeated regexp source keeps its first position and the last
//!   definition), whose own regexp matches anywhere in the word.
//! * The offense range is the first occurrence of the word in the token's
//!   source (`token.pos.source.index(word)`), not where it matched; a second
//!   offense at a range already reported is dropped. When the word is not in
//!   the source (escapes, masking), upstream raises `TypeError`; when no term
//!   matches the word alone (lookarounds), `NoMethodError`. Both are
//!   reproduced as cop errors that end the investigation.
//! * The correction replaces the range with the sole suggestion
//!   (`preferred_sole_term`, which takes the array's first element when
//!   exactly one element is truthy). With no sole suggestion the block
//!   leaves the corrector empty, which `Base#correct` turns into `nil`, so
//!   the offense is not correctable; nor is an empty replacement of an
//!   empty range (an empty-matching `Regex`), an empty rewriter action.

use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::tokens::Kind;
use onig::{Regex, Region, SearchOptions};
use std::borrow::Cow;
use std::collections::HashSet;

pub const COP_NAME: &str = "Naming/InclusiveLanguage";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&InclusiveLanguage),
    notes: "Token-based. Native confirmed (offenses unchanged with a dead Ruby worker) for the \
            default config, the 12 FlaggedTerms/Check* variants and the autocorrect config. 0 diffs: \
            spec corpus (31), 5 repos src+default (72), the 12 variants and the autocorrect config \
            on default repos (WholeWord, Regex, AllowedRegex incl. blank/regexp entries, \
            Suggestions nil/''/[]/non-string, lookarounds, CheckFilepaths), a probe corpus of Ruby's \
            per-Regexp US-ASCII/UTF-8 recompilation (WholeWord `[\\W_]` matching `ss`/`st`/`ff`/\
            `fi`/`fl` after a non-ASCII token, binary files with UTF-8-like high bytes (`\\b`, \
            `[\\W_]`, `\\w`, POSIX classes, fixed-encoding errors), non-ASCII paths, clobbering; Ruby 2.7 \
            and 3.4, plain/-a/-A); difftest -a/-A \
            (rails, mastodon, discourse; default and correctable terms, incl. in-cop \
            ClobberingError) and rubocop specs -A. Bridged: custom patterns whose case-insensitive \
            matching config::regex can't reproduce (check_faithful: letter, negated, nested or \
            POSIX bracket classes, word/hex/property escapes, {n,m}, (?:...) and other (? groups \
            but lookarounds, back-references, \\x/\\u/octal escapes). fixed_encoding follows \
            re.c's scan (comments, (?x) scoping, classes, escapes; unit table + 280k fuzzed \
            sources vs Ruby 3.3.6); 0 diffs on bridged edge configs hiding \\u/\\p in comments \
            (UTF-8/binary/Latin-1, 2.7/3.4, plain/-a/-A).",
};

pub struct InclusiveLanguage;

struct Term {
    /// `Regexp.new(regex_string, Regexp::IGNORECASE)`, the hash key.
    source: String,
    regex: Regex,
    /// The `WholeWord` regexp as Ruby compiles it for UTF-8 (see the module
    /// docs); `None` when it is the same as `regex`.
    regex_u: Option<Regex>,
    /// `Regexp#fixed_encoding?` of the source.
    fixed: bool,
    /// The definition's `Suggestions`.
    suggestions: Value,
    /// `preprocess_suggestions(Suggestions)`.
    suggestion_string: String,
}

pub struct Cfg {
    identifiers: bool,
    constants: bool,
    variables: bool,
    symbols: bool,
    strings: bool,
    comments: bool,
    filepaths: bool,
    flagged: Option<Regex>,
    /// `flagged` as compiled for UTF-8, when it has a `WholeWord` term.
    flagged_u: Option<Regex>,
    flagged_fixed: bool,
    allowed: Option<Regex>,
    allowed_fixed: bool,
    terms: Vec<Term>,
}

impl super::NativeCop for InclusiveLanguage {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |k: &str| cop_config.get(k).is_some_and(Value::truthy);
        let mut allowed_strings: Vec<String> = vec![];
        let mut flagged_strings: Vec<String> = vec![];
        let mut flagged_strings_u: Vec<String> = vec![];
        let mut sources: Vec<String> = vec![];
        let mut whole_word = false;
        let mut terms: Vec<Term> = vec![];
        match cop_config.get("FlaggedTerms") {
            None | Some(Value::Nil) => {}
            Some(Value::Hash(h)) => {
                for (term, def) in h.iter() {
                    let def = match def {
                        Value::Nil => continue,
                        Value::Hash(d) => d,
                        _ => return Err("FlaggedTerms: unsupported term definition".into()),
                    };
                    let get = |k: &str| crate::config::value::hget(def, k);
                    process_allowed(get("AllowedRegex"), &mut allowed_strings)?;
                    let Value::Str(term) = term else {
                        return Err("FlaggedTerms: non-string term".into());
                    };
                    // `regex_string` is upstream's source (the hash key);
                    // `pattern` is what Onigmo compiles. They differ only for
                    // `WholeWord`, whose `[\W_]` brackets are written with
                    // `(?-i:...)`: under `i`, `config::regex` case-folds a
                    // bracketed `\W` (so `[\W_]` would match `s` and `k`, via
                    // U+017F and U+212A), while Ruby's ASCII `\W` doesn't fold.
                    // `pattern_u` is the UTF-8 compilation's (module docs).
                    let (regex_string, pattern, pattern_u) = match get("Regex") {
                        Some(v) if v.truthy() => {
                            let s = match v {
                                Value::Regexp(r) => r.source.clone(),
                                Value::Str(s) => s.clone(),
                                _ => return Err("FlaggedTerms: unsupported Regex".into()),
                            };
                            check_faithful(&s)?;
                            (s.clone(), s, None)
                        }
                        _ if get("WholeWord").is_some_and(Value::truthy) => {
                            check_faithful(term)?;
                            (
                                format!(r"(?:\b|(?<=[\W_])){term}(?:\b|(?=[\W_]))"),
                                format!(r"(?:\b|(?<=(?-i:[\W_]))){term}(?:\b|(?=(?-i:[\W_])))"),
                                Some(format!(
                                    r"(?:\b|{FOLD_BEHIND}){term}(?:\b|(?={FOLD_AHEAD}))"
                                )),
                            )
                        }
                        _ => {
                            check_faithful(term)?;
                            (term.clone(), term.clone(), None)
                        }
                    };
                    flagged_strings.push(pattern.clone());
                    whole_word |= pattern_u.is_some();
                    flagged_strings_u.push(pattern_u.clone().unwrap_or_else(|| pattern.clone()));
                    sources.push(regex_string.clone());
                    let suggestions = get("Suggestions").cloned().unwrap_or(Value::Nil);
                    let suggestion_string = preprocess_suggestions(&suggestions)?;
                    let regex = compile(&pattern)?;
                    let regex_u = pattern_u.as_deref().map(compile).transpose()?;
                    let entry = Term {
                        fixed: fixed_encoding(&regex_string),
                        source: regex_string,
                        regex,
                        regex_u,
                        suggestions,
                        suggestion_string,
                    };
                    match terms.iter_mut().find(|t| t.source == entry.source) {
                        Some(slot) => *slot = entry,
                        None => terms.push(entry),
                    }
                }
            }
            Some(_) => return Err("FlaggedTerms: not a hash".into()),
        }
        let flagged = if flagged_strings.is_empty() {
            None
        } else {
            Some(compile(&flagged_strings.join("|"))?)
        };
        let flagged_u = if whole_word {
            Some(compile(&flagged_strings_u.join("|"))?)
        } else {
            None
        };
        let allowed = if allowed_strings.is_empty() {
            None
        } else {
            Some(compile(&allowed_strings.join("|"))?)
        };
        Ok(Box::new(Cfg {
            identifiers: truthy("CheckIdentifiers"),
            constants: truthy("CheckConstants"),
            variables: truthy("CheckVariables"),
            symbols: truthy("CheckSymbols"),
            strings: truthy("CheckStrings"),
            comments: truthy("CheckComments"),
            filepaths: truthy("CheckFilepaths"),
            flagged,
            flagged_u,
            flagged_fixed: fixed_encoding(&sources.join("|")),
            allowed_fixed: fixed_encoding(&allowed_strings.join("|")),
            allowed,
            terms,
        }))
    }
}

/// `[\W_]` under `i` in a lookbehind, as Onigmo compiles it for UTF-8: a
/// non-word character, or (case-insensitively, `ſ` folding to `s`) the
/// ASCII-ending full case fold of one (`ß`, `ﬅ`/`ﬆ`, `ﬀ`/`ﬁ`/`ﬂ`, `ŉ`;
/// `ﬃ`/`ﬄ` end in `fi`/`fl`). One lookbehind per length: Oniguruma rejects
/// alternatives of different lengths inside a group in a lookbehind.
const FOLD_BEHIND: &str = "(?<=(?-i:[\\W_]))|(?<=(?-i:[sSſ][sSſtT]|[fF][fFiIlL]|ʼ[nN]))";
/// The same in a lookahead: the ASCII-starting full case folds (`ß`,
/// `ﬅ`/`ﬆ`, `ﬀ`/`ﬁ`/`ﬂ`, `İ`, `ǰ`, `ẖ`, `ẗ`, `ẘ`, `ẙ`, `ẚ`).
const FOLD_AHEAD: &str = "(?-i:[\\W_]|[sSſ][sSſtT]|[fF][fFiIlL]|[iI]\u{307}|[jJ]\u{30C}|\
                          [hH]\u{331}|[tT]\u{308}|[wW]\u{30A}|[yY]\u{30A}|[aA]\u{2BE})";

/// `Regexp#fixed_encoding?` of `Regexp.new(source, Regexp::IGNORECASE)`
/// (upstream never passes `Regexp::EXTENDED`), as Ruby 3.3's
/// `unescape_nonascii0` (`re.c`) decides it: a non-ASCII character (in a
/// comment too, unless escaped in a `(?#...)` one), or, outside comments, a
/// `\u` escape of a non-ASCII code point, a `\p`/`\P` property, or a
/// `\x`/octal/`\M-` escape of a high byte. Comments are `(?#...)` (where
/// `\)` does not close it) and, in extended mode, `#` to the end of the
/// line, both only outside a character class (a bare `[`/`]` depth
/// counter, so `[]#]` closes at the first `]`). Extended mode follows
/// `(?x)`/`(?-x)` (`(?x-x)` is off), which outside a scoped group lasts to
/// the end of the source, past the enclosing group's `)`; a `(?x:` or
/// `(?-x:` that changes the mode scans its body recursively, counting
/// parentheses, and a nested one leaves its caller's count one too high, so
/// the caller's mode then lasts past its own `)`.
fn fixed_encoding(source: &str) -> bool {
    fixed_scan(source.as_bytes(), &mut 0, false, false)
}

/// `unescape_nonascii0` over a UTF-8 source from `*p`: whether it fixes
/// the encoding. `recurse` scans one scoped group's body, returning after
/// its `)`; Ruby's errors (an invalid regexp) end the scan.
fn fixed_scan(b: &[u8], p: &mut usize, mut extended: bool, recurse: bool) -> bool {
    let mut in_class = 0usize;
    let mut parens = 1usize;
    while let Some(&c) = b.get(*p) {
        *p += 1;
        match c {
            0x80.. => return true,
            b'\\' => {
                let Some(&e) = b.get(*p) else { return false };
                *p += 1;
                match e {
                    0x80.. => return true,
                    // A back-reference or 7-bit octal is kept as written.
                    b'1'..=b'7' if octal(&b[*p - 1..]).0 <= 0o177 => {}
                    b'0'..=b'7' | b'x' | b'c' | b'C' | b'M' => {
                        *p -= 2;
                        match escaped_byte(b, p) {
                            Some(byte) if byte >= 0x80 => return true,
                            Some(_) => {}
                            None => return false,
                        }
                    }
                    b'u' => match unicode_escape(b, p) {
                        Some(true) => return true,
                        Some(false) => {}
                        None => return false,
                    },
                    b'p' | b'P' => return true,
                    _ => {}
                }
            }
            b'#' if extended && in_class == 0 => {
                while let Some(&c) = b.get(*p) {
                    *p += 1;
                    match c {
                        0x80.. => return true,
                        b'\n' => break,
                        _ => {}
                    }
                }
            }
            b'[' => in_class += 1,
            b']' => in_class = in_class.saturating_sub(1),
            b')' if in_class == 0 && recurse => {
                parens -= 1;
                if parens == 0 {
                    return false;
                }
            }
            b'(' if in_class == 0 && *p + 1 < b.len() && b[*p] == b'?' => {
                if b[*p + 1] == b'#' {
                    // Unterminated, the comment is scanned as pattern (and
                    // Ruby then raises).
                    let mut q = *p;
                    while let Some(&c) = b.get(q) {
                        q += 1;
                        match c {
                            // An escaped character is skipped whole, even
                            // a non-ASCII one.
                            b'\\' => q += b.get(q).map_or(1, |&c| utf8_len(c)),
                            0x80.. => return true,
                            b')' => {
                                *p = q;
                                break;
                            }
                            _ => {}
                        }
                    }
                    continue;
                }
                if recurse {
                    parens += 1;
                }
                let (mut invert, mut local) = (false, 0i8);
                for &s in &b[*p + 1..] {
                    match s {
                        b'x' => local = if invert { -1 } else { 1 },
                        b'-' => invert = true,
                        b'i' | b'm' | b'a' | b'd' | b'u' => {}
                        b':' | b')' => {
                            let changes = (local == 1 && !extended) || (local == -1 && extended);
                            if changes && s == b':' {
                                if fixed_scan(b, p, local == 1, true) {
                                    return true;
                                }
                            } else if changes {
                                extended = local == 1;
                            }
                            break;
                        }
                        _ => break,
                    }
                }
            }
            b'(' if in_class == 0 && recurse => parens += 1,
            _ => {}
        }
    }
    false
}

/// The length of the UTF-8 character with lead byte `c`.
fn utf8_len(c: u8) -> usize {
    match c {
        0xf0.. => 4,
        0xe0.. => 3,
        0xc0.. => 2,
        _ => 1,
    }
}

/// Ruby's `scan_oct` of up to three digits: the value and the length.
fn octal(b: &[u8]) -> (u32, usize) {
    let n = b
        .iter()
        .take(3)
        .take_while(|c| (b'0'..=b'7').contains(c))
        .count();
    let v = b[..n].iter().fold(0, |v, c| v * 8 + u32::from(c - b'0'));
    (v, n)
}

/// `read_escaped_byte` from the backslash at `*p`: the byte, or `None` for
/// Ruby's error.
fn escaped_byte(b: &[u8], p: &mut usize) -> Option<u32> {
    if b.get(*p) != Some(&b'\\') {
        return None;
    }
    *p += 1;
    let (mut meta, mut ctrl) = (false, false);
    let code = loop {
        let c = *b.get(*p)?;
        *p += 1;
        match c {
            b'\\' => break u32::from(b'\\'),
            b'n' | b't' | b'r' | b'f' | b'v' | b'a' | b'e' => break 0,
            b'0'..=b'7' => {
                let (v, n) = octal(&b[*p - 1..]);
                *p += n - 1;
                break v;
            }
            b'x' => {
                let n = b[*p..]
                    .iter()
                    .take(2)
                    .take_while(|c| c.is_ascii_hexdigit())
                    .count();
                if n == 0 {
                    return None;
                }
                let v = u32::from_str_radix(std::str::from_utf8(&b[*p..*p + n]).ok()?, 16).ok()?;
                *p += n;
                break v;
            }
            b'M' => {
                if meta || b.get(*p) != Some(&b'-') || *p + 1 >= b.len() {
                    return None;
                }
                meta = true;
                *p += 1;
            }
            b'C' | b'c' => {
                if c == b'C' {
                    if b.get(*p) != Some(&b'-') {
                        return None;
                    }
                    *p += 1;
                }
                if ctrl || *p >= b.len() {
                    return None;
                }
                ctrl = true;
            }
            _ => return None,
        }
        // After `\M-`, `\C-` or `\c`: another escape, or the character.
        if b.get(*p) == Some(&b'\\') {
            *p += 1;
        } else {
            let c = *b.get(*p)?;
            *p += 1;
            break u32::from(c);
        }
    };
    if code > 0xff {
        return None;
    }
    let code = if ctrl { code & 0x1f } else { code };
    Some(if meta { code | 0x80 } else { code })
}

/// A `\u` escape after its `u`: whether it is of a non-ASCII code point
/// (`append_utf8` fixes the encoding only then), or `None` for Ruby's error.
fn unicode_escape(b: &[u8], p: &mut usize) -> Option<bool> {
    let hex = |b: &[u8]| b.iter().take_while(|c| c.is_ascii_hexdigit()).count();
    let value = |d: &[u8]| u32::from_str_radix(std::str::from_utf8(d).ok()?, 16).ok();
    let valid = |v: u32| !(0xd800..=0xdfff).contains(&v) && v <= 0x10ffff;
    if b.get(*p) != Some(&b'{') {
        let n = hex(&b[*p..]).min(4);
        if n < 4 {
            return None;
        }
        let v = value(&b[*p..*p + 4])?;
        *p += 4;
        return valid(v).then_some(v >= 0x80);
    }
    *p += 1;
    let space = |c: &u8| matches!(c, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r');
    let mut non_ascii = false;
    let mut any = false;
    loop {
        while b.get(*p).is_some_and(space) {
            *p += 1;
        }
        let n = hex(&b[*p..]);
        if n == 0 {
            break;
        }
        if n > 6 {
            return None;
        }
        let v = value(&b[*p..*p + n])?;
        if !valid(v) {
            return None;
        }
        non_ascii |= v >= 0x80;
        any = true;
        *p += n;
    }
    if !any || b.get(*p) != Some(&b'}') {
        return None;
    }
    *p += 1;
    Some(non_ascii)
}

/// The encoding a non-fixed `Regexp` is currently compiled for (see the
/// module docs): `rb_reg_prepare_enc`, with the recompiled pattern kept.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Enc {
    UsAscii,
    Utf8,
    Binary,
}

#[derive(Clone, Copy)]
struct RegexState {
    enc: Enc,
    fixed: bool,
}

impl RegexState {
    fn new(fixed: bool) -> Self {
        RegexState {
            enc: Enc::UsAscii,
            fixed,
        }
    }

    /// Matches a string of encoding `enc`; returns whether the regexp then
    /// runs with Unicode (UTF-8) case folding.
    fn matching(&mut self, enc: Enc, s: &str) -> bool {
        if !self.fixed && self.enc != enc && !(s.is_ascii() && self.enc == Enc::UsAscii) {
            self.enc = enc;
        }
        self.fixed || self.enc == Enc::Utf8
    }
}

/// Whether Ruby's `Encoding.default_external` (from the locale) is UTF-8.
fn utf8_external() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("external"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

fn compile(source: &str) -> Result<Regex, String> {
    crate::config::regex::compile(source, 1).map_err(|e| format!("regexp: {e}"))
}

/// Ruby's `String#strip.empty?`.
fn blank_str(s: &str) -> bool {
    s.chars()
        .all(|c| matches!(c, '\0' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r' | ' '))
}

/// `Ok` when `config::regex` matches the user-supplied regexp source as
/// Onigmo does under `i` (upstream compiles every pattern
/// case-insensitive), as far as this cop can vouch; `Err` (the cop is
/// bridged) otherwise. Two things differ:
///
/// * `config::regex` writes `\w`/`\W`/`\h`/`\H` as ASCII classes that
///   Oniguruma then case-folds, so a bracketed `\W` matches `s` (via
///   U+017F) and `\w` matches U+017F and U+212A, where Onigmo matches
///   neither; and Onigmo folds negated, nested and POSIX classes its own way.
/// * Onigmo matches a multi-character fold (`ß` ~ `ss`, `ﬆ` ~ `st`) against
///   a pattern's literal string as it optimises it, which Oniguruma doesn't
///   follow: `ma[s]ter` and `pas{2}` match `maﬆer` and `paß` in Onigmo only,
///   `ma(?:s)ter`, `ma\x73ter` and `master` in Oniguruma only.
///
/// So outside a bracket class only literals, `.`, `|`, capture groups,
/// lookarounds, `?`/`*`/`+` (and their lazy/possessive forms), anchors,
/// `\b`, `\B`, `\s`, `\S`, `\d`, `\D`, control escapes and escaped
/// punctuation are accepted: no `{n,m}`, `(?:`/`(?i)`/`(?<name>`/`(?>`,
/// back-references, `\x`/`\u`/octal escapes or `\w`/`\h`/`\p`/`\X`. A
/// bracket class must be positive and hold only ASCII non-letters
/// (characters, ranges of them that skip the letters, escaped punctuation,
/// control escapes, `\s`, `\d`): the defaults' `[-_\s]` qualifies.
fn check_faithful(source: &str) -> Result<(), String> {
    let refuse = || Err(format!("/{source}/i is not matched natively"));
    let control = |c: char| matches!(c, 't' | 'n' | 'r' | 'f' | 'v' | 'a' | 'e');
    let chars: Vec<char> = source.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '\\' => match chars.get(i + 1) {
                Some(&c) if control(c) || c.is_ascii_punctuation() => i += 2,
                Some('s' | 'S' | 'd' | 'D' | 'b' | 'B' | 'A' | 'z' | 'Z' | 'G') => i += 2,
                _ => return refuse(),
            },
            '{' => return refuse(),
            '(' if chars.get(i + 1) == Some(&'?') => match (chars.get(i + 2), chars.get(i + 3)) {
                (Some('=' | '!'), _) => i += 3,
                (Some('<'), Some('=' | '!')) => i += 4,
                _ => return refuse(),
            },
            '[' => {
                let mut j = i + 1;
                match chars.get(j) {
                    Some('^') => return refuse(),
                    // A leading `]` is a literal.
                    Some(']') => j += 1,
                    _ => {}
                }
                // The last plain character, which a `-` makes a range start.
                let mut prev: Option<char> = None;
                loop {
                    match chars.get(j) {
                        None | Some('[') => return refuse(),
                        Some(']') => break,
                        Some('&') if chars.get(j + 1) == Some(&'&') => return refuse(),
                        Some('\\') => match chars.get(j + 1) {
                            Some('s' | 'd') => {
                                prev = None;
                                j += 2;
                            }
                            Some(&c) if c.is_ascii_punctuation() => {
                                prev = Some(c);
                                j += 2;
                            }
                            Some(&c) if control(c) => {
                                prev = None;
                                j += 2;
                            }
                            _ => return refuse(),
                        },
                        Some('-') if prev.is_some() && chars.get(j + 1) != Some(&']') => {
                            let (lo, hi) = (prev.unwrap(), chars.get(j + 1).copied());
                            match hi {
                                Some(hi)
                                    if hi.is_ascii_punctuation()
                                        || hi.is_ascii_digit()
                                        || hi == ' ' =>
                                {
                                    if hi == '\\' || hi == '[' || hi < lo {
                                        return refuse();
                                    }
                                    if (lo..=hi).any(|c| c.is_ascii_alphabetic()) {
                                        return refuse();
                                    }
                                }
                                _ => return refuse(),
                            }
                            prev = None;
                            j += 2;
                        }
                        Some(&c) if !c.is_ascii() || c.is_ascii_alphabetic() => return refuse(),
                        Some(&c) => {
                            prev = Some(c);
                            j += 1;
                        }
                    }
                }
                i = j + 1;
            }
            _ => i += 1,
        }
    }
    Ok(())
}

/// `process_allowed_regex`: `Array(allowed)`, each a regexp source; a blank
/// string becomes `nil` (an empty alternative once joined).
fn process_allowed(allowed: Option<&Value>, out: &mut Vec<String>) -> Result<(), String> {
    let items = match allowed {
        None | Some(Value::Nil) => return Ok(()),
        Some(Value::Array(a)) => a.iter().cloned().collect(),
        Some(Value::Hash(_)) => return Err("AllowedRegex: hash".into()),
        Some(v) => vec![v.clone()],
    };
    for item in items {
        if let Value::Str(s) = &item {
            check_faithful(s)?;
        }
        if let Value::Regexp(r) = &item {
            check_faithful(&r.source)?;
        }
        out.push(match item {
            Value::Str(s) if blank_str(&s) => String::new(),
            Value::Str(s) => s,
            Value::Regexp(r) => r.source.clone(),
            Value::Nil => String::new(),
            Value::Int(_) | Value::Float(_) | Value::Bool(_) | Value::Sym(_) => item.to_s(),
            _ => return Err("AllowedRegex: unsupported element".into()),
        });
    }
    Ok(())
}

/// `preprocess_suggestions` and `format_suggestions`.
fn preprocess_suggestions(s: &Value) -> Result<String, String> {
    let quoted: Vec<String> = match s {
        Value::Nil => return Ok(String::new()),
        Value::Str(x) if blank_str(x) => return Ok(String::new()),
        Value::Str(x) => vec![format!("'{x}'")],
        Value::Array(a) if a.is_empty() => return Ok(String::new()),
        Value::Array(a) => a.iter().map(|w| format!("'{}'", w.to_s())).collect(),
        _ => return Err("Suggestions: unsupported value".into()),
    };
    let joined = match quoted.len() {
        1 => quoted[0].clone(),
        2 => quoted.join(" or "),
        n => format!("{}, or {}", quoted[..n - 1].join(", "), quoted[n - 1]),
    };
    Ok(format!(" with {joined}"))
}

/// `preferred_sole_term`.
fn preferred_sole_term(s: &Value) -> Option<&str> {
    match s {
        Value::Array(a) if a.iter().filter(|v| v.truthy()).count() == 1 => {
            preferred_sole_term(&a[0])
        }
        Value::Str(x) => Some(x),
        _ => None,
    }
}

/// Every match of `re` in `s` as `String#scan` finds them: after an empty
/// match the search resumes one character later.
fn each_match(re: &Regex, s: &str, mut f: impl FnMut(usize, usize)) {
    let mut pos = 0;
    let mut region = Region::new();
    while pos <= s.len() {
        if re
            .search_with_options(
                s,
                pos,
                s.len(),
                SearchOptions::SEARCH_OPTION_NONE,
                Some(&mut region),
            )
            .is_none()
        {
            break;
        }
        let Some((b, e)) = region.pos(0) else { break };
        f(b, e);
        pos = if b == e {
            e + s[e..].chars().next().map_or(1, char::len_utf8)
        } else {
            e
        };
    }
}

fn find_bytes(hay: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    hay.windows(needle.len()).position(|w| w == needle)
}

impl Cfg {
    fn check_token(&self, kind: Kind) -> bool {
        match kind {
            Kind::tIDENTIFIER => self.identifiers,
            Kind::tCONSTANT => self.constants,
            Kind::tIVAR | Kind::tCVAR | Kind::tGVAR => self.variables,
            Kind::tSYMBOL => self.symbols,
            Kind::tSTRING | Kind::tSTRING_CONTENT => self.strings,
            Kind::tCOMMENT => self.comments,
            _ => false,
        }
    }

    /// `scan_for_words`: the words the flagged regexp finds in the masked
    /// input.
    fn scan_for_words(
        &self,
        st: &mut State,
        enc: Enc,
        input: &str,
    ) -> Result<Vec<String>, super::CopError> {
        let masked = match &self.allowed {
            None => input.to_string(),
            Some(_) if self.allowed_fixed && incompatible(enc, input) => {
                return Err(compatibility_error());
            }
            Some(allowed) => {
                let mut out = String::with_capacity(input.len());
                let mut last = 0;
                each_match(allowed, input, |b, e| {
                    out.push_str(&input[last..b]);
                    out.extend(std::iter::repeat_n('*', input[b..e].chars().count()));
                    last = e;
                });
                out.push_str(&input[last..]);
                out
            }
        };
        let mut words = vec![];
        let Some(ascii) = &self.flagged else {
            return Ok(words);
        };
        if self.flagged_fixed && incompatible(enc, &masked) {
            return Err(compatibility_error());
        }
        let flagged = match &self.flagged_u {
            Some(u) if st.flagged.matching(enc, &masked) => u,
            _ => ascii,
        };
        each_match(flagged, &masked, |b, e| {
            words.push(masked[b..e].to_string())
        });
        Ok(words)
    }

    /// `find_flagged_term`.
    /// `None` is upstream's `NoMethodError` (no term matches the word).
    fn find_term(&self, st: &mut State, enc: Enc, word: &str) -> Result<&Term, super::CopError> {
        for (t, ts) in self.terms.iter().zip(st.terms.iter_mut()) {
            if t.fixed && incompatible(enc, word) {
                return Err(compatibility_error());
            }
            let regex = match &t.regex_u {
                Some(u) if ts.matching(enc, word) => u,
                _ => &t.regex,
            };
            if regex.find(word).is_some() {
                return Ok(t);
            }
        }
        Err(no_method_error())
    }
}

/// The compiled state of the cop instance's regexps (module docs).
struct State {
    flagged: RegexState,
    terms: Vec<RegexState>,
}

fn no_method_error() -> super::CopError {
    super::CopError {
        cop: COP_NAME,
        line: None,
        column: None,
        class: "NoMethodError".into(),
        message: "undefined method `[]' for nil".into(),
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = vec![];
        if self.flagged.is_none() {
            return offenses;
        }
        let mut st = State {
            flagged: RegexState::new(self.flagged_fixed),
            terms: self
                .terms
                .iter()
                .map(|t| RegexState::new(t.fixed))
                .collect(),
        };
        if self.filepaths {
            let path_enc = if utf8_external() {
                Enc::Utf8
            } else {
                Enc::Binary
            };
            let path = match path_enc {
                Enc::Binary => binary_text(file.path.as_os_str().as_encoded_bytes()),
                _ => file.path.to_string_lossy().into_owned(),
            };
            let words = match self.scan_for_words(&mut st, path_enc, &path) {
                Ok(words) => words,
                Err(e) => {
                    file.cop_error(e);
                    return offenses;
                }
            };
            let message = match words.len() {
                0 => None,
                1 => {
                    let term = match self.find_term(&mut st, path_enc, &words[0]) {
                        Ok(term) => term,
                        Err(e) => {
                            file.cop_error(e);
                            return offenses;
                        }
                    };
                    Some(file_message(
                        &display(&words[0], path_enc),
                        &term.suggestion_string,
                    ))
                }
                _ => Some(format!(
                    "Consider replacing '{}' in file path with other terms.",
                    words
                        .iter()
                        .map(|w| display(w, path_enc))
                        .collect::<Vec<_>>()
                        .join("', '")
                )),
            };
            if let Some(message) = message {
                offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message,
                    global: true,
                    ..Default::default()
                });
            }
        }
        let tokens = file.tokens();
        let enc = if file.source.encoding().is_binary() {
            Enc::Binary
        } else {
            Enc::Utf8
        };
        let buffer = std::cell::OnceCell::new();
        let mut seen: HashSet<(usize, usize)> = HashSet::new();
        let mut corrections = CopCorrector(None, file.source.raw.len());
        for t in tokens.as_slice() {
            if !self.check_token(t.kind) {
                continue;
            }
            // Upstream's binary token text is ASCII-8BIT: every high byte
            // is a character of its own (module docs).
            let text = match enc {
                Enc::Binary => Cow::Owned(binary_text(&tokens.text(t))),
                _ => tokens.text_str(t),
            };
            let words = match self.scan_for_words(&mut st, enc, &text) {
                Ok(words) => words,
                Err(e) => {
                    file.cop_error(e);
                    return offenses;
                }
            };
            if words.is_empty() {
                continue;
            }
            let (buf, map): &(Vec<u8>, Option<Vec<u32>>) =
                buffer.get_or_init(|| match file.source.buffer_source() {
                    Some((src, map)) => (src, Some(map)),
                    None => (file.source.raw.to_vec(), None),
                });
            let to_buf = |r: usize| match map {
                Some(m) => m.partition_point(|&x| (x as usize) < r),
                None => r,
            };
            let to_raw = |b: usize| match map {
                Some(m) => m[b.min(m.len() - 1)] as usize,
                None => b,
            };
            let (tb, te) = (to_buf(t.begin), to_buf(t.end));
            for word in &words {
                let bytes = raw_bytes(word, enc);
                let Some(idx) = find_bytes(&buf[tb..te], &bytes) else {
                    file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: None,
                        column: None,
                        class: "TypeError".into(),
                        message: "nil can't be coerced into Integer".into(),
                    });
                    return offenses;
                };
                let start = tb + idx;
                let (begin, end) = (to_raw(start), to_raw(start + bytes.len()));
                let term = match self.find_term(&mut st, enc, word) {
                    Ok(term) => term,
                    Err(e) => {
                        file.cop_error(e);
                        return offenses;
                    }
                };
                if !seen.insert((begin, end)) {
                    continue;
                }
                let suffix = if term.suggestion_string.is_empty() {
                    " with another term"
                } else {
                    &term.suggestion_string
                };
                let edits = preferred_sole_term(&term.suggestions)
                    .filter(|r| begin != end || !r.is_empty())
                    .map(|r| {
                        vec![Edit {
                            begin,
                            end,
                            replacement: r.as_bytes().to_vec(),
                            replacement_json: None,
                        }]
                    })
                    .unwrap_or_default();
                // `Base#apply_correction` merges each correction into the
                // cop's corrector when it autocorrects (not on a disabled
                // line): a word inside an earlier word's range (`admin` in
                // `administrator`, found at the same `index`) clobbers it,
                // and the `ClobberingError` ends the investigation before
                // the offense is added.
                if file.autocorrect
                    && !edits.is_empty()
                    && file.enabled_lines(COP_NAME, begin, end)
                    && !corrections.merge_edit(begin, end, &edits[0].replacement)
                {
                    file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: None,
                        column: None,
                        class: "Parser::ClobberingError".into(),
                        message: "Parser::Source::TreeRewriter detected clobbering".into(),
                    });
                    return offenses;
                }
                offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: format!("Consider replacing '{}'{suffix}.", display(word, enc)),
                    begin,
                    end,
                    correctable: !edits.is_empty(),
                    edits,
                    ..Default::default()
                });
            }
        }
        offenses
    }
}

/// The first of the private-use characters that stand for the high bytes
/// of ASCII-8BIT text: no word, space or case-folding character, so `\b`,
/// `\w`, `\W`, `[\W_]`, `.` and `i` treat each like Onigmo treats a high
/// byte in an ASCII-8BIT string.
const HIGH_BYTE: u32 = 0xE000;

/// ASCII-8BIT text as matched here: ASCII as is, each high byte as one
/// [`HIGH_BYTE`] character.
fn binary_text(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|&b| {
            if b.is_ascii() {
                b as char
            } else {
                char::from_u32(HIGH_BYTE + u32::from(b)).unwrap()
            }
        })
        .collect()
}

/// The source bytes of matched text: for `Enc::Binary`, the high bytes
/// back from [`binary_text`].
fn raw_bytes(s: &str, enc: Enc) -> Vec<u8> {
    if enc != Enc::Binary {
        return s.as_bytes().to_vec();
    }
    let mut out = Vec::with_capacity(s.len());
    for c in s.chars() {
        match u32::from(c).checked_sub(HIGH_BYTE + 0x80) {
            Some(d) if d < 0x80 => out.push((d + 0x80) as u8),
            _ => out.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes()),
        }
    }
    out
}

/// A word for a message. Upstream's holds the raw high bytes of an
/// ASCII-8BIT word, which a message can't; they become U+FFFD here.
fn display(word: &str, enc: Enc) -> String {
    String::from_utf8_lossy(&raw_bytes(word, enc)).into_owned()
}

/// Whether matching a fixed-encoding (UTF-8) regexp against the string
/// raises `Encoding::CompatibilityError`: a non-ASCII ASCII-8BIT string.
fn incompatible(enc: Enc, s: &str) -> bool {
    enc == Enc::Binary && !s.is_ascii()
}

fn compatibility_error() -> super::CopError {
    super::CopError {
        cop: COP_NAME,
        line: None,
        column: None,
        class: "Encoding::CompatibilityError".into(),
        message: "incompatible encoding regexp match (UTF-8 regexp with ASCII-8BIT string)".into(),
    }
}

/// The cop's `current_corrector`, created on the first correction.
struct CopCorrector(Option<Corrector>, usize);

impl CopCorrector {
    /// Merges a `replace`; false where upstream raises `ClobberingError`.
    fn merge_edit(&mut self, begin: usize, end: usize, text: &[u8]) -> bool {
        let mut one = Corrector::new(self.1);
        if one.replace(begin, end, text.to_vec()).is_err() {
            return false;
        }
        match &mut self.0 {
            Some(all) => all.merge(&one).is_ok(),
            None => {
                self.0 = Some(one);
                true
            }
        }
    }
}

fn file_message(word: &str, suggestion_string: &str) -> String {
    let suffix = if suggestion_string.is_empty() {
        " with another term"
    } else {
        suggestion_string
    };
    format!("Consider replacing '{word}' in file path{suffix}.")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// Configures the cop from `yaml` (a `.rubocop.yml`), which must
    /// succeed, and returns `(line, column, message)` per offense in `src`.
    fn run(yaml: &str, src: impl AsRef<[u8]>) -> Vec<(usize, usize, String)> {
        run_ac(yaml, src, false).0
    }

    /// `run`, correcting when `autocorrect`; also the classes of the cop
    /// errors.
    fn run_ac(
        yaml: &str,
        src: impl AsRef<[u8]>,
        autocorrect: bool,
    ) -> (Vec<(usize, usize, String)>, Vec<String>) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-inclusive-language-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(".rubocop.yml"), yaml).unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = match InclusiveLanguage.configure(&cop_config, &config) {
            Ok(cop) => cop,
            Err(e) => panic!("configure failed: {e}"),
        };
        // A relative path: `CheckFilepaths` scans what the cop is given, and
        // the temporary directory's path may hold a flagged term (`user`).
        let path = std::path::PathBuf::from("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_ref().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let mut file = super::super::FileContext::new(&path, &source, &parse, &config);
        file.autocorrect = autocorrect;
        let idx = source.line_index();
        let out = cop
            .investigate(&file)
            .iter()
            .map(|o| {
                let (l, c) = idx.line_col(o.begin);
                (l, c, o.message.clone())
            })
            .collect();
        let errors = file
            .errors
            .borrow()
            .iter()
            .map(|e| e.class.clone())
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        (out, errors)
    }

    #[test]
    fn configures_with_the_default_config() {
        let got = run(
            "AllCops: {NewCops: disable}\n",
            "slave = 1\nwhitelist = 2\n",
        );
        assert_eq!(got.len(), 2, "{got:?}");
        assert!(got[0].2.starts_with("Consider replacing 'slave'"));
    }

    #[test]
    fn configures_whole_word_and_regex_terms() {
        let yaml = "AllCops: {NewCops: disable}\n\
                    Naming/InclusiveLanguage:\n  CheckStrings: true\n  FlaggedTerms:\n    \
                    user: {WholeWord: true, Suggestions: member}\n    \
                    admin: {Regex: 'admin(istrator)?', Suggestions: [owner]}\n";
        let msg = |w: &str, s: &str| format!("Consider replacing '{w}' with '{s}'.");
        // ASCII-only file: `[\W_]` does not match `st`.
        assert_eq!(
            run(yaml, "x = \"testuser\"\ny = \"user_admins\"\n"),
            vec![
                (2, 5, msg("user", "member")),
                (2, 10, msg("admin", "owner")),
            ]
        );
        // After a non-ASCII token Ruby's regexp is compiled for UTF-8, where
        // `st`, `ss`, `ff`... and `ʼn` match `[\W_]` under `i`.
        assert_eq!(
            run(
                yaml,
                "z = \"é\"\nx = \"testuser\"\ny = \"userFF\"\nw = \"ʼNuser\"\nv = \"usera\"\n"
            ),
            vec![
                (2, 9, msg("user", "member")),
                (3, 5, msg("user", "member")),
                (4, 7, msg("user", "member")),
            ]
        );
    }

    #[test]
    fn clobbering_correction_ends_the_investigation() {
        let yaml = "AllCops: {NewCops: disable}\n\
                    Naming/InclusiveLanguage:\n  CheckStrings: true\n  FlaggedTerms:\n    \
                    admin: {Regex: 'admin(istrator)?', Suggestions: [owner]}\n";
        let src = "x = \"administrator, create-admin\"\ny = \"admin\"\n";
        let msg = |w: &str| format!("Consider replacing '{w}' with 'owner'.");
        let (got, errors) = run_ac(yaml, src, false);
        assert_eq!(
            got,
            vec![
                (1, 5, msg("administrator")),
                (1, 5, msg("admin")),
                (2, 5, msg("admin"))
            ]
        );
        assert!(errors.is_empty());
        let (got, errors) = run_ac(yaml, src, true);
        assert_eq!(got, vec![(1, 5, msg("administrator"))]);
        assert_eq!(errors, vec!["Parser::ClobberingError".to_string()]);
    }

    #[test]
    fn binary_high_bytes_are_non_word_characters() {
        let yaml = "AllCops: {NewCops: disable}\n\
                    Naming/InclusiveLanguage:\n  CheckStrings: true\n  FlaggedTerms:\n    \
                    user: {Regex: '\\buser'}\n    \
                    slave: {WholeWord: true}\n";
        let src: &[u8] =
            b"# encoding: binary\nx = \"\xC3\xA9user \xC3\xA9slave stuser\"\n# \xC3\x9Fuser\n";
        let user = "Consider replacing 'user' with another term.".to_string();
        let slave =
            "Consider replacing 'slave' with 'replica', 'secondary', or 'follower'.".to_string();
        assert_eq!(
            run(yaml, src),
            vec![(2, 7, user.clone()), (2, 14, slave.clone()), (3, 4, user)]
        );
        // The same bytes in a UTF-8 file are `é`, a word character for
        // `\b` (Unicode) but not for `[\W_]` (ASCII).
        assert_eq!(run(yaml, &src[19..]), vec![(1, 12, slave)]);
    }

    #[test]
    fn binary_text_maps_high_bytes_back() {
        let text = binary_text(b"a\xC3\xA9b");
        assert_eq!(text.chars().count(), 4);
        assert_eq!(raw_bytes(&text, Enc::Binary), b"a\xC3\xA9b");
        assert_eq!(raw_bytes("\u{E0A9}", Enc::Utf8), "\u{E0A9}".as_bytes());
    }

    /// `Regexp.new(source, Regexp::IGNORECASE).fixed_encoding?`, as Ruby
    /// 3.3.6 answers it (also checked against 280,000 random sources of
    /// option groups, comments, classes and escapes).
    #[test]
    fn fixed_encoding_follows_ruby() {
        for (source, fixed) in [
            ("a(?#é)", true),
            ("a(?#\\u00e9)", false),
            ("(?x)a # \\u00e9\n", false),
            ("a(?#\\p{L})", false),
            ("a(?#\\)\\u00e9)", false),
            ("(?:(?x)a)b # \\u00e9\n", false),
            ("(?x)(?-x)a # \\u00e9\n", true),
            ("(?x)[#]\\u00e9", true),
            ("[(?#]\\u00e9", true),
            ("(?x:a)#\\u00e9", true),
            ("(?x)a\\# \\u00e9", true),
            ("(?ix)a # \\u00e9\n", false),
            ("(?x)a # x\n\\u00e9", true),
            ("(?x)\\\\# \\u00e9\n", false),
            ("(?x:(?-x:a # \\u00e9\n))", true),
            ("\\u0041", false),
            ("\\u{41}", false),
            ("\\u{41 e9}", true),
            ("\\u00e9", true),
            ("\\p{L}", true),
            ("\\P{L}", true),
            ("\\pL", true),
            ("\\xC3\\xA9", true),
            ("\\x41", false),
            ("\\303\\251", true),
            ("\\101", false),
            ("\\ca", false),
            ("\\\\u00e9", false),
            ("[\\u00e9]", true),
            ("[\\p{L}]", true),
            ("(?x)a(?#\n)\\u00e9", true),
            ("(?x:(?-x:a)) # \\u00e9\n", false),
            ("(?x:(?-x:a)b # \\u00e9\n)", false),
            ("(?x:(?-x:a)) b # \\u00e9\n", false),
            ("(?x:a) # \\u00e9", true),
            ("(?x:[)]) # \\u00e9", true),
            ("(?x)[[#]]# \\u00e9", false),
            ("(?x)[]# \\u00e9\n]", false),
            ("(?x)[\\]# \\u00e9\n]", true),
            ("(?x-x)a # \\u00e9", true),
            ("(?-x)a # \\u00e9", true),
            ("(?x)(?-x:a) # \\u00e9", false),
            ("(?mx)a # \\u00e9", false),
            ("(?x)a # é", true),
            ("(?x)a # \\p{L}", false),
            ("(?x)a # \\xC3\\xA9", false),
            ("a(?#\\xC3\\xA9)", false),
            ("(?x)a|b # \\u00e9\n", false),
            ("(?x)foo|bar # \\u00e9", false),
            ("((?x)a) # \\u00e9", false),
            ("(?x)a\\\n# \\u00e9", false),
            ("(?x)[a[b]]# \\u00e9", false),
            ("(?x)[[:alpha:]]# \\u00e9", false),
            ("(?x)(?<=[\\W_])# \\u00e9", false),
            ("(?:\\b|(?<=[\\W_]))\\u00e9", true),
            ("(?x:(?#\\))) # \\u00e9", true),
            ("(?x:a(?-x:b(?x:c))) # \\u00e9", false),
            ("(?x:a(?-x:b)c) d # \\u00e9", false),
            ("(?x:a(?-x:b)c)(?-x) # \\u00e9", true),
            ("(?x:a(?-x:b)(?-x)c) # \\u00e9", true),
            ("(?x)a # (\n\\u00e9", true),
            ("(?x:[)] # \\u00e9\n)", false),
            ("[\\(?#]\\u00e9", true),
            ("[a](?#\\u00e9)", false),
            ("\\u{ 41 }", false),
            ("\\u{ e9 }", true),
            ("(?#\\p{L})\\p{L}", true),
            ("(?i:a(?x)b) # \\u00e9", false),
            ("(?i:a(?x:b)c) # \\u00e9", true),
            ("(?x:(?x-x:a) # \\u00e9\n)", false),
            ("(?x)(?-x:(?x:a) # \\u00e9\n)", true),
            ("(?#\\é)", false),
            ("(?x)a # \\é", true),
        ] {
            assert_eq!(fixed_encoding(source), fixed, "{source:?}");
        }
    }

    /// Whether the cop configures natively for `terms` (YAML lines under
    /// `FlaggedTerms:`).
    fn configures_natively_with(terms: &str) -> bool {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-inclusive-language-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let yaml = format!(
            "AllCops: {{NewCops: disable}}\nNaming/InclusiveLanguage:\n  FlaggedTerms:\n{terms}"
        );
        std::fs::write(dir.join(".rubocop.yml"), yaml).unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let ok = InclusiveLanguage.configure(&cop_config, &config).is_ok();
        let _ = std::fs::remove_dir_all(&dir);
        ok
    }

    #[test]
    fn configures_natively() {
        // The defaults (`white[-_\s]?list`) and plain ASCII classes.
        assert!(configures_natively_with("    x: ~\n"));
        assert!(configures_natively_with(
            "    user: {Regex: 'user[-_]', AllowedRegex: ['x[0-9_.]', 'a\\[b']}\n    \
             id: {Regex: '(?<=_)id\\b\\s\\d[\\s\\d.]', AllowedRegex: 'ad(min)?s*'}\n    \
             y: {WholeWord: true}\n    'é|ü': {Suggestions: [e]}\n"
        ));
        // Bridged: what `config::regex` matches differently under `i`.
        for terms in [
            "    user: {Regex: 'user[\\W_]'}\n",
            "    user: {Regex: 'user\\w'}\n",
            "    user: {Regex: '[^a-z]user'}\n",
            "    user: {Regex: '[[:alpha:]]user'}\n",
            "    user: {Regex: '[a-z&&[^u]]ser'}\n",
            "    user: {Regex: '[ß]user'}\n",
            "    user: {AllowedRegex: ['ok', '[\\W]user']}\n",
            "    'user\\W': {WholeWord: true}\n",
            "    user: {Regex: 'ma[s]ter'}\n",
            "    user: {Regex: '[a-z]+_user'}\n",
            "    user: {Regex: '[!-~]user'}\n",
            "    user: {Regex: 'pas{2}'}\n",
            "    user: {Regex: 'ma(?:s)ter'}\n",
            "    user: {Regex: 'ma\\x73ter'}\n",
            "    user: {Regex: '(?i)user'}\n",
            "    user: {Regex: '(u)\\1'}\n",
            "    'u[\\h]': ~\n",
            "    'u[\\h]': {}\n",
        ] {
            let native = configures_natively_with(terms);
            assert_eq!(native, terms.ends_with("~\n"), "{terms}");
        }
    }
}
