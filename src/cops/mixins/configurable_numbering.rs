//! Upstream's `ConfigurableNumbering` mixin
//! (`lib/rubocop/cop/mixin/configurable_numbering.rb`): the numbering
//! `FORMATS` that `ConfigurableFormatting#valid_name?` matches a name
//! against.
//!
//! ```ruby
//! implicit_param = /\A_\d+\z/
//! FORMATS = {
//!   snake_case:  /(?:\D|_\d+|\A\d+)\z/,
//!   normalcase:  /(?:\D|[^_\d]\d+|\A\d+)\z|#{implicit_param}/,
//!   non_integer: /(\D|\A\d+)\z|#{implicit_param}/
//! }
//! ```
//!
//! Ruby's `\d` is ASCII-only, so the patterns only care about the name's
//! trailing run of ASCII digits and the character before it. No byte of a
//! multibyte UTF-8 character (or of any ASCII-compatible encoding's
//! multibyte character) is an ASCII digit or `_`, so the match is done on
//! bytes.

/// One of `SupportedStyles` (`EnforcedStyle`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumberingStyle {
    SnakeCase,
    Normalcase,
    NonInteger,
}

impl NumberingStyle {
    /// The style named `name`, if `FORMATS` has it.
    pub fn from_name(name: &str) -> Option<NumberingStyle> {
        Some(match name {
            "snake_case" => NumberingStyle::SnakeCase,
            "normalcase" => NumberingStyle::Normalcase,
            "non_integer" => NumberingStyle::NonInteger,
            _ => return None,
        })
    }

    /// The style's name, as messages print it.
    pub fn name(self) -> &'static str {
        match self {
            NumberingStyle::SnakeCase => "snake_case",
            NumberingStyle::Normalcase => "normalcase",
            NumberingStyle::NonInteger => "non_integer",
        }
    }

    /// `name.match?(FORMATS.fetch(style))`.
    pub fn matches(self, name: &[u8]) -> bool {
        let Some(&last) = name.last() else {
            // No pattern matches an empty string.
            return false;
        };
        // `\D\z`
        if !last.is_ascii_digit() {
            return true;
        }
        // Start of the trailing digit run.
        let run = name.len() - name.iter().rev().take_while(|b| b.is_ascii_digit()).count();
        // `\A\d+\z`
        if run == 0 {
            return true;
        }
        let prev = name[run - 1];
        // `\A_\d+\z` (`implicit_param`)
        let implicit_param = run == 1 && prev == b'_';
        match self {
            // `_\d+\z`
            NumberingStyle::SnakeCase => prev == b'_',
            // `[^_\d]\d+\z`; `prev` is not a digit by construction.
            NumberingStyle::Normalcase => prev != b'_' || implicit_param,
            NumberingStyle::NonInteger => implicit_param,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::NumberingStyle::*;

    #[test]
    fn formats() {
        let cases: &[(&str, bool, bool, bool)] = &[
            // name, snake_case, normalcase, non_integer
            ("local1", false, true, false),
            ("local_1", true, false, false),
            ("local_", true, true, true),
            ("_1", true, true, true),
            ("_", true, true, true),
            ("42", true, true, true),
            ("a_1_b", true, true, true),
            ("sha256", false, true, false),
            ("@local1", false, true, false),
            ("@@local_12", true, false, false),
            ("emparejó", true, true, true),
            ("é1", false, true, false),
            ("__1", true, false, false),
            ("", false, false, false),
        ];
        for &(name, snake, normal, non_integer) in cases {
            let n = name.as_bytes();
            assert_eq!(SnakeCase.matches(n), snake, "snake_case {name}");
            assert_eq!(Normalcase.matches(n), normal, "normalcase {name}");
            assert_eq!(NonInteger.matches(n), non_integer, "non_integer {name}");
        }
    }
}
