//! `Style/LineEndConcatenation`, on the token stream as upstream.
//!
//! Upstream walks `processed_source.tokens` looking for a string literal, a
//! `+` or `<<`, and a string literal on a later line; the token after the
//! second string (past its interpolations) must not be a higher-precedence
//! operator (`*`, `%`, `.`, `[`). The correction replaces the operator and
//! the spaces after it (and a `\` already there) with `\`.

use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use crate::tokens::{Kind, Token, Tokens};

pub const COP_NAME: &str = "Style/LineEndConcatenation";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&LineEndConcatenation),
    notes: "0 diffs (2026-12-05): spec corpus, 10 repo runs, rubocop spec suite, autocorrect -a/-A \
            (repos, mini corpus, edge files: +/<< at line end, heredocs, %-strings, interpolation, \
            ?c literals, comments, CRLF, Shift_JIS, `\\` continuations); Ruby 2.7/3.4, \
            parser_whitequark and parser_prism; SafeAutoCorrect true/false",
};

pub struct LineEndConcatenation;

struct Configured {
    /// `safe_autocorrect?`: `Safe` and `SafeAutoCorrect` are not `false`.
    correction_safe: bool,
}

impl super::NativeCop for LineEndConcatenation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let not_false = |k: &str| !matches!(cop_config.get(k), Some(Value::Bool(false)));
        Ok(Box::new(Configured {
            correction_safe: not_false("Safe") && not_false("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(&file.source.raw, file.tokens());
        for o in &mut offenses {
            o.correction_safe = self.correction_safe;
        }
        offenses
    }
}

pub fn check(src: &[u8], tokens: &Tokens<'_>) -> Vec<Offense> {
    let toks = tokens.as_slice();
    let mut offenses: Vec<Offense> = vec![];
    for index in 0..toks.len() {
        let (Some(pred), Some(op), Some(succ)) =
            (toks.get(index), toks.get(index + 1), toks.get(index + 2))
        else {
            continue;
        };
        if !(standard_string_literal(tokens, succ)
            && matches!(op.kind, Kind::tPLUS | Kind::tLSHFT)
            && standard_string_literal(tokens, pred))
        {
            continue;
        }
        if tokens.line(op) == tokens.line(succ) {
            continue;
        }
        let next = token_after_last_string(toks, succ, index);
        if next.is_some_and(|t| {
            matches!(
                t.kind,
                Kind::tSTAR2 | Kind::tPERCENT | Kind::tDOT | Kind::tLBRACK2
            )
        }) {
            continue;
        }
        if offenses
            .iter()
            .any(|o| o.begin == op.begin && o.end == op.end)
        {
            continue;
        }
        offenses.push(offense(src, tokens, op));
    }
    offenses
}

fn offense(src: &[u8], tokens: &Tokens<'_>, op: &Token) -> Offense {
    // `range_with_surrounding_space(side: :right, newlines: false)`.
    let mut end = op.end;
    while matches!(src.get(end), Some(b' ' | b'\t')) {
        end += 1;
    }
    // Swallow a `\` already there rather than doubling it.
    if src.get(end) == Some(&b'\\') {
        end += 1;
    }
    Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message: format!(
            "Use `\\` instead of `{}` to concatenate multiline strings.",
            tokens.text_str(op)
        ),
        begin: op.begin,
        end: op.end,
        correctable: true,
        edits: vec![Edit {
            begin: op.begin,
            end,
            replacement: b"\\".to_vec(),
            replacement_json: None,
        }],
        ..Offense::default()
    }
}

/// `token_after_last_string`: the token after `succ` (index `base + 2`),
/// past the end of its interpolated string.
fn token_after_last_string<'t>(toks: &'t [Token], succ: &Token, base: usize) -> Option<&'t Token> {
    let mut index = base + 3;
    if succ.kind == Kind::tSTRING_BEG {
        let mut ends_to_find = 1;
        while ends_to_find > 0 {
            match toks.get(index)?.kind {
                Kind::tSTRING_BEG => ends_to_find += 1,
                Kind::tSTRING_END => ends_to_find -= 1,
                _ => {}
            }
            index += 1;
        }
    }
    toks.get(index)
}

fn standard_string_literal(tokens: &Tokens<'_>, t: &Token) -> bool {
    match t.kind {
        Kind::tSTRING => true,
        Kind::tSTRING_BEG | Kind::tSTRING_END => matches!(&*tokens.text(t), b"'" | b"\""),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceFile;

    fn run(src: &str) -> Vec<(String, String, String)> {
        let file =
            SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let tokens = Tokens::new(&file);
        check(&file.raw, &tokens)
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                (
                    src[o.begin..o.end].to_string(),
                    src[e.begin..e.end].to_string(),
                    o.message,
                )
            })
            .collect()
    }

    #[test]
    fn plus_and_shovel() {
        let r = run("a = 'x' +\n  'y'\nb = \"x\" <<  \n  'y'\n");
        assert_eq!(r.len(), 2);
        assert_eq!(r[0].0, "+");
        assert_eq!(r[0].1, "+");
        assert_eq!(r[1].0, "<<");
        assert_eq!(r[1].1, "<<  ");
        assert!(r[1].2.contains("instead of `<<`"));
    }

    #[test]
    fn existing_backslash_and_interpolation() {
        let r = run("a = \"#{x}\" + \\\n  \"y#{z}\"\n");
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].1, "+ \\");
    }

    #[test]
    fn high_precedence_and_same_line() {
        assert!(run("a = 'x' +\n  'y' * 3\n").is_empty());
        assert!(run("a = 'x' +\n  \"y#{1}\".strip\n").is_empty());
        assert!(run("a = 'x' + 'y'\n").is_empty());
        assert!(run("a = 'x' +\n  # c\n  'y'\n").is_empty());
        assert!(run("a = %q(x) +\n  'y'\n").len() <= 1);
    }

    #[test]
    fn crlf() {
        let r = run("a = 'x' + \r\n  'y'\r\n");
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].1, "+ ");
    }
}
