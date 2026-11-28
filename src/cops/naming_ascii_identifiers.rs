//! `Naming/AsciiIdentifiers`, on the token stream.
//!
//! Upstream (rubocop 1.92.3) walks `processed_source.tokens`, not the AST:
//! every `tIDENTIFIER` token, and every `tCONSTANT` token when
//! `AsciiConstants` is truthy, whose text is not `ascii_only?` is flagged at
//! its first run of non-ASCII characters (`/[^[:ascii:]]+/`). There is no
//! autocorrection. Parser-vs-Prism mapping:
//!
//! * No AST is involved: [`super::FileContext::tokens`] gives the Parser
//!   gem's token stream (types, ranges, texts) for the file's target Ruby and
//!   `ParserEngine`, so the token types upstream sees (`tIDENTIFIER` for a
//!   `def foo?` name under the Parser gem's lexer, `tFID`/`tLABEL` tokens that
//!   are never checked, ...) come out the same.
//! * One gap of the native stream is closed here: the Parser gem's lexer
//!   (`parser_whitequark`, the default below target Ruby 3.3) only starts a
//!   constant with an ASCII capital, so `Été`, `x.Ça` and `Été::Foo`'s
//!   `Été` are `tIDENTIFIER` there, while Prism (and so the native stream)
//!   lexes them as constants. Such a `tCONSTANT` is checked as a
//!   `tIDENTIFIER` (identifier message, whatever `AsciiConstants` says).
//! * The token's text lives in the buffer's source (UTF-8, LF line endings),
//!   while offsets are bytes of `SourceFile::raw`. When the raw bytes of the
//!   token are its text (UTF-8 or binary files) the run's byte offsets are
//!   used directly; otherwise (a transcoded magic-comment encoding) the run
//!   is located by character columns on the token's line, which a token never
//!   leaves.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::tokens::Kind;

pub const COP_NAME: &str = "Naming/AsciiIdentifiers";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AsciiIdentifiers),
    notes: "Token-based. 0 diffs: spec corpus, 5 repos (own and default config), \
            AsciiConstants: false.",
};

const IDENTIFIER_MSG: &str = "Use only ascii symbols in identifiers.";
const CONSTANT_MSG: &str = "Use only ascii symbols in constants.";

pub struct AsciiIdentifiers;

pub struct Cfg {
    ascii_constants: bool,
    /// `parser_whitequark`: the Parser gem's lexer.
    whitequark: bool,
}

impl super::NativeCop for AsciiIdentifiers {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            ascii_constants: cop_config.get("AsciiConstants").is_some_and(|v| v.truthy()),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let tokens = file.tokens();
        let mut offenses = Vec::new();
        for t in tokens.as_slice() {
            if !matches!(t.kind, Kind::tIDENTIFIER | Kind::tCONSTANT) {
                continue;
            }
            let text = tokens.text(t);
            if text.is_ascii() {
                continue;
            }
            let identifier = t.kind == Kind::tIDENTIFIER
                || (self.whitequark && text.first().is_some_and(|&b| b >= 0x80));
            // `should_check?`
            let message = if identifier {
                IDENTIFIER_MSG
            } else if self.ascii_constants {
                CONSTANT_MSG
            } else {
                continue;
            };
            let (begin, end) = first_offense_range(file, t.begin, t.end, &text);
            offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                message.to_string(),
                begin,
                end,
                None,
            ));
        }
        offenses
    }
}

/// `first_offense_range`: the first run of non-ASCII characters of the
/// token's text, as a byte range of the raw source.
fn first_offense_range(
    file: &super::FileContext<'_>,
    tok_begin: usize,
    tok_end: usize,
    text: &[u8],
) -> (usize, usize) {
    // In UTF-8 (and binary) text a non-ASCII character is exactly a run of
    // bytes >= 0x80, so the first such run of bytes is upstream's match.
    let start = text.iter().position(|&b| b >= 0x80).unwrap_or(text.len());
    let len = text[start..].iter().take_while(|&&b| b >= 0x80).count();
    let raw = &file.source.raw;
    if raw.get(tok_begin..tok_end) == Some(text) {
        return (tok_begin + start, tok_begin + start + len);
    }
    // Transcoded source: count characters instead.
    let chars = |b: &[u8]| -> usize {
        if file.source.encoding().is_binary() {
            b.len()
        } else {
            b.iter().filter(|&&c| (c & 0xC0) != 0x80).count()
        }
    };
    let before = chars(&text[..start]);
    let run = chars(&text[start..start + len]);
    let idx = file.source.line_index();
    let (line, col) = idx.line_col(tok_begin);
    let begin = file.source.byte_at(line - 1, col + before);
    let end = file.source.byte_at(line - 1, col + before + run);
    (begin, end)
}
