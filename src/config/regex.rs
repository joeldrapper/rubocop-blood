//! Ruby regexps on Oniguruma, configured to behave like Onigmo in Ruby:
//! Ruby syntax, `\d`, `\s`, `\w`, `\h` and `\b` ASCII-only (POSIX brackets
//! and `\p{...}` stay Unicode), `m` meaning "dot matches newline".

use onig::{Regex, RegexOptions, Syntax};

const WORD_IS_ASCII: u32 = 65536;
const DIGIT_IS_ASCII: u32 = 131072;
const SPACE_IS_ASCII: u32 = 262144;

/// Compiles a Ruby regexp source with `Regexp#options` bits.
pub fn compile(source: &str, options: i64) -> Result<Regex, onig::Error> {
    let mut opts = RegexOptions::from_bits_retain(WORD_IS_ASCII | DIGIT_IS_ASCII | SPACE_IS_ASCII);
    if options & 1 != 0 {
        opts |= RegexOptions::REGEX_OPTION_IGNORECASE;
    }
    if options & 2 != 0 {
        opts |= RegexOptions::REGEX_OPTION_EXTEND;
    }
    if options & 4 != 0 {
        opts |= RegexOptions::REGEX_OPTION_MULTILINE;
    }
    Regex::with_options(source, opts, Syntax::ruby())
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
}
