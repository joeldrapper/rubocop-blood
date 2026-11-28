//! `Layout/InitialIndentation`: the first non-comment token of a file
//! does not start its line (rubocop 1.92.3).
//!
//! A port of upstream's token-based cop, quirks included:
//!
//! * The token checked is the first of `processed_source.tokens` that is
//!   not a `tCOMMENT` (`=begin`/`=end` docs are `tCOMMENT` too). That can be
//!   a `tNL` the lexer emits after a comment, at the comment line's end; it
//!   then has a non-zero column but no space before it, so nothing is
//!   reported.
//! * A non-zero column alone is not enough: the space is what
//!   `range_with_surrounding_space(side: :left, newlines: false)` finds,
//!   spaces and tabs only, so a BOM (a character in column 0), a form feed
//!   or a lone CR (a character that does not end a line) right before the
//!   token means no offense. Spaces and tabs are single bytes, and a CRLF is
//!   neither, so walking back over the raw bytes is the same walk.
//! * The offense is the whole token's range (a multi-line string token
//!   included); the correction removes the spaces and tabs before it.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use crate::tokens::Tokens;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&InitialIndentation),
    status: super::Status::Ported,
    notes: "Token-based. Known gap with Parser-gem tokens (target Ruby < 3.3): a line of only spaces or tabs and `__END__` ends the file for Parser's lexer, so upstream sees no tokens; the native stream lexes it as an identifier and reports it if it is the first token.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/InitialIndentation";
const MSG: &str = "Indentation of first line in file detected.";

pub struct InitialIndentation;

impl super::NativeCop for InitialIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(InitialIndentation))
    }
}

impl super::ConfiguredCop for InitialIndentation {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.tokens()).into_iter().collect()
    }
}

/// Runs the cop over one file and its tokens.
pub fn check(src: &SourceFile, tokens: &Tokens<'_>) -> Option<Offense> {
    // `processed_source.tokens.find { |t| !t.comment? }`
    let token = tokens.as_slice().iter().find(|t| !t.comment())?;
    // `return if token.column.zero?`
    if tokens.line_col(token.begin).1 == 0 {
        return None;
    }
    // `range_with_surrounding_space(token.pos, side: :left, newlines: false)`
    let raw = &src.raw;
    let mut begin = token.begin;
    while begin > 0 && matches!(raw[begin - 1], b' ' | b'\t') {
        begin -= 1;
    }
    // `return if space_range == token.pos`
    if begin == token.begin {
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
            begin,
            end: token.begin,
            replacement: vec![],
            replacement_json: None,
        }],
        ..Default::default()
    })
}

#[cfg(test)]
mod tests;
