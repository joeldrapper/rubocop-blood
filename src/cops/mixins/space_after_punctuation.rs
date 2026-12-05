//! `SpaceAfterPunctuation` (rubocop 1.92.3), shared by `Layout/SpaceAfterComma`
//! and `Layout/SpaceAfterSemicolon`.
//!
//! A cop implements [`SpaceAfterPunctuation`] the way upstream's including
//! classes define methods for the module to call:
//!
//! - [`SpaceAfterPunctuation::kind`] is `kind(token, next_token)`: the word
//!   for the message (`"comma"`, `"semicolon"`) when `token` is the cop's
//!   punctuation, `None` (upstream's `nil`) otherwise;
//! - [`SpaceAfterPunctuation::space_style_before_rcurly`] is the cop's
//!   `space_style_before_rcurly`: the `EnforcedStyle` of another cop
//!   (`Layout/SpaceInsideHashLiteralBraces`, `Layout/SpaceInsideBlockBraces`),
//!   read from the whole configuration with [`style_before_rcurly`] when the
//!   cop is configured (upstream's `config.for_cop(...)['EnforcedStyle'] ||
//!   'space'`);
//! - [`SpaceAfterPunctuation::space_missing`] (`space_missing?`) and
//!   [`SpaceAfterPunctuation::offset`] (`offset`) have upstream's default
//!   behaviour; a cop that overrides `space_missing?` with `super && ...`
//!   calls [`space_missing`] for the `super` part.
//!
//! [`SpaceAfterPunctuation::on_new_investigation`] then gives the offenses
//! upstream's `on_new_investigation` adds, each corrected as
//! `PunctuationCorrector.add_space` does (one `replace` of the token).

#![allow(dead_code)] // not every cop uses every part

use crate::config::{Config, Value};
use crate::cops::FileContext;
use crate::offense::{Edit, Offense, Severity};
use crate::tokens::{Kind, Token, Tokens};

/// `MSG`, with `%<token>s` filled in by [`message`].
pub const MSG: &str = "Space missing after %<token>s.";

/// `format(MSG, token: kind)`.
pub fn message(kind: &str) -> String {
    format!("Space missing after {kind}.")
}

/// `ALLOWED_TYPES` of `allowed_type?`: tokens a space is never required
/// before.
const ALLOWED_TYPES: [Kind; 4] = [
    Kind::tRPAREN,
    Kind::tRBRACK,
    Kind::tPIPE,
    Kind::tSTRING_DEND,
];

/// The hooks upstream's `SpaceAfterPunctuation` calls on the including cop,
/// and the module's own methods as provided ones.
pub trait SpaceAfterPunctuation {
    /// The qualified cop name, for the offenses.
    fn cop_name(&self) -> &'static str;

    /// `kind(token, next_token)`: the message's word for `token`, or `None`
    /// when the pair is not checked.
    fn kind(&self, tokens: &Tokens<'_>, token: &Token, next_token: &Token) -> Option<&'static str>;

    /// `space_style_before_rcurly`: the configured style of the space
    /// inside the braces the punctuation may precede (see
    /// [`style_before_rcurly`]).
    fn space_style_before_rcurly(&self) -> &str;

    /// `space_missing?(token1, token2)`.
    fn space_missing(&self, tokens: &Tokens<'_>, token1: &Token, token2: &Token) -> bool {
        space_missing(tokens, token1, token2, self.offset())
    }

    /// `offset`: the distance from the punctuation token where a space
    /// should be (1).
    fn offset(&self) -> usize {
        1
    }

    /// `space_required_before?(token)`.
    fn space_required_before(&self, token: &Token) -> bool {
        !(allowed_type(token)
            || (token.right_curly_brace() && self.space_forbidden_before_rcurly()))
    }

    /// `space_forbidden_before_rcurly?`.
    fn space_forbidden_before_rcurly(&self) -> bool {
        self.space_style_before_rcurly() == "no_space"
    }

    /// `each_missing_space(tokens)`: every token (index into
    /// `tokens.as_slice()`) with its kind, in token order.
    fn each_missing_space(&self, tokens: &Tokens<'_>) -> Vec<(usize, &'static str)> {
        let mut out = vec![];
        for (i, pair) in tokens.as_slice().windows(2).enumerate() {
            let (token1, token2) = (&pair[0], &pair[1]);
            let Some(kind) = self.kind(tokens, token1, token2) else {
                continue;
            };
            if !self.space_missing(tokens, token1, token2) {
                continue;
            }
            if !self.space_required_before(token2) {
                continue;
            }
            out.push((i, kind));
        }
        out
    }

    /// `on_new_investigation`: one offense per token missing its space,
    /// at the token, corrected with `PunctuationCorrector.add_space`
    /// (`corrector.replace(token.pos, "#{token.pos.source} ")`).
    fn on_new_investigation(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let tokens = file.tokens();
        let raw = &file.source.raw;
        self.each_missing_space(tokens)
            .into_iter()
            .map(|(i, kind)| {
                let token = &tokens.as_slice()[i];
                let mut replacement = raw[token.begin..token.end].to_vec();
                replacement.push(b' ');
                Offense {
                    cop_name: self.cop_name().to_string(),
                    severity: Severity::Convention,
                    message: message(kind),
                    begin: token.begin,
                    end: token.end,
                    correctable: true,
                    edits: vec![Edit {
                        begin: token.begin,
                        end: token.end,
                        replacement,
                        replacement_json: None,
                    }],
                    ..Default::default()
                }
            })
            .collect()
    }
}

/// The module's `space_missing?(token1, token2)`: `token2` begins on
/// `token1`'s line (`same_line?`, start lines), `offset` characters after
/// `token1`'s column.
pub fn space_missing(tokens: &Tokens<'_>, token1: &Token, token2: &Token, offset: usize) -> bool {
    let (line1, col1) = tokens.line_col(token1.begin);
    let (line2, col2) = tokens.line_col(token2.begin);
    line1 == line2 && col2 == col1 + offset
}

/// `allowed_type?(token)`.
pub fn allowed_type(token: &Token) -> bool {
    ALLOWED_TYPES.contains(&token.kind)
}

/// `config.for_cop(cop)['EnforcedStyle'] || 'space'`, the body of the
/// including cops' `space_style_before_rcurly`. Only a string can equal
/// `'no_space'`, so any other truthy value (a symbol, a number) comes back
/// as a text that never does.
pub fn style_before_rcurly(config: &Config, cop: &str) -> String {
    match config.for_cop_owned(cop).get("EnforcedStyle") {
        Some(Value::Str(s)) => s.clone(),
        Some(v) if v.truthy() => format!("{v:?}"),
        _ => "space".to_string(),
    }
}
