//! `Layout/LeadingEmptyLines`: blank lines before the first token.
//!
//! A port of upstream's token-based cop (rubocop 1.92.3):
//!
//! * `processed_source.tokens[0]` (the lexer's first token, not the sorted
//!   stream's) is the token; with no tokens at all (an empty or blank file,
//!   or one that is only `__END__` and data) there is no offense.
//! * The offense is the token's range when `token.line > 1`: a comment
//!   (`#` or `=begin`/`=end`) counts as much as code, and a leading line
//!   continuation (`\` + newline) moves the first token to line 2.
//! * The correction removes everything from the start of the buffer to the
//!   token (`Corrector#remove`, so `edits`).
//!
//! Quick exit: when the file's first byte is a printable ASCII character
//! other than `\`, a token starts there (Prism only rejects such files, and
//! a cop never sees those) or there are none (`__END__`), so the first
//! token is on line 1 and the file needs no lexing.

use crate::offense::{Edit, Offense, Severity};
use crate::tokens::Tokens;

pub const COP: super::Cop = super::Cop {
    native: Some(&LeadingEmptyLines),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (14), 5 repos x {src, default} (none offend), no options; 56 edge files (code/comment/`=begin`/`__END__` after blank and whitespace-only lines, `=begin`/`=end` ending the file, CRLF, `\\r\\r\\n`, BOM, empty/blank-only, shebang/magic comments, leading `\\` continuation, directives, multibyte) at Ruby 2.7/3.4; -a/-A 0 diffs (spec, rails, mastodon, discourse, edge files alone and with EmptyLines + InitialIndentation); native autocorrect on",
};

pub const COP_NAME: &str = "Layout/LeadingEmptyLines";
const MSG: &str = "Unnecessary blank line at the beginning of the source.";

pub struct LeadingEmptyLines;

impl super::NativeCop for LeadingEmptyLines {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity`/`AutoCorrect` are the runner's.
        Ok(Box::new(LeadingEmptyLines))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for LeadingEmptyLines {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if first_token_on_first_line(&file.source.raw) {
            return vec![];
        }
        check(file.tokens()).into_iter().collect()
    }
}

/// Whether the source surely has its first token (if any) on line 1
/// without lexing it: its first byte is printable ASCII and not `\`.
fn first_token_on_first_line(raw: &[u8]) -> bool {
    raw.first()
        .is_some_and(|&b| b.is_ascii_graphic() && b != b'\\')
}

/// Runs the cop over one file's tokens.
pub fn check(tokens: &Tokens<'_>) -> Option<Offense> {
    let token = tokens.as_slice().first()?;
    if tokens.line(token) <= 1 {
        return None;
    }
    Some(Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message: MSG.to_string(),
        begin: token.begin,
        end: token.end,
        correctable: true,
        edits: vec![Edit {
            begin: 0,
            end: token.begin,
            replacement: vec![],
            replacement_json: None,
        }],
        ..Offense::default()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceFile;

    fn run(src: &str) -> Option<(usize, usize, usize)> {
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        if first_token_on_first_line(&file.raw) {
            return None;
        }
        let tokens = Tokens::new(&file);
        check(&tokens).map(|o| (o.begin, o.end, o.edits[0].end))
    }

    #[test]
    fn no_offense() {
        assert_eq!(run(""), None);
        assert_eq!(run("\n"), None);
        assert_eq!(run("\n\n  \n"), None);
        assert_eq!(run("class Foo\nend\n"), None);
        assert_eq!(run("# something\n"), None);
        assert_eq!(run("  puts 1\n"), None);
        assert_eq!(run("\n__END__\nfoo\n"), None);
    }

    #[test]
    fn offenses() {
        assert_eq!(run("\nclass Foo\nend\n"), Some((1, 6, 1)));
        assert_eq!(run("\n\nputs 1\n"), Some((2, 6, 2)));
        assert_eq!(run("\n# something\n"), Some((1, 12, 1)));
        assert_eq!(run("\r\n  x\r\n"), Some((4, 5, 4)));
    }
}
