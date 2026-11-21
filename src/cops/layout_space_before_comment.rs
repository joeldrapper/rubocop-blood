//! `Layout/SpaceBeforeComment` (rubocop 1.92.3).
//!
//! Upstream's `on_new_investigation` over `processed_source.sorted_tokens`
//! ([`crate::tokens::Tokens::sorted`]): every comment token that starts
//! exactly where the previous sorted token ends, when that token begins on
//! the comment's line (`same_line?` compares `token.line`, the line a token
//! begins on). The offense is the comment's range and the correction is
//! `insert_before(range, ' ')`, built as a corrector so it combines with
//! other cops' insertions as upstream's does.

use super::FileContext;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceBeforeComment),
    status: super::Status::Verified,
    notes: "Token-based (`sorted_tokens`); no options of its own (Severity/AutoCorrect overrides and target Ruby 2.5/2.7/3.3/3.4 checked). Native autocorrect (`insert_before` corrector).",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceBeforeComment";
const MSG: &str = "Put a space before an end-of-line comment.";

/// The native-cop hook.
pub struct SpaceBeforeComment;

/// The cop has no options.
pub struct Cfg;

impl super::NativeCop for SpaceBeforeComment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let tokens = file.tokens();
        let len = file.source.raw.len();
        let mut offenses = Vec::new();
        let mut prev: Option<&crate::tokens::Token> = None;
        for token2 in tokens.sorted() {
            let Some(token1) = prev.replace(token2) else {
                continue;
            };
            if !token2.comment()
                || tokens.line(token1) != tokens.line(token2)
                || token1.end != token2.begin
            {
                continue;
            }
            let mut corrector = Corrector::new(len);
            if corrector
                .insert_before(token2.begin, token2.end, " ")
                .is_err()
            {
                continue;
            }
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: token2.begin,
                end: token2.end,
                correctable: true,
                corrector: Some(corrector),
                ..Default::default()
            });
        }
        offenses
    }
}
