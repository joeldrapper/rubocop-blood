//! `Layout/SpaceAfterSemicolon` (rubocop 1.92.3).
//!
//! Upstream's cop is [`SpaceAfterPunctuation`] over `processed_source.tokens`
//! with `kind` = `'semicolon'` for a `tSEMI`, `space_missing?` = the
//! module's check unless the next token is another `tSEMI` (`;;`), and
//! `space_style_before_rcurly` read from `Layout/SpaceInsideBlockBraces`
//! (so `;}` is accepted when that cop's `EnforcedStyle` is `no_space`).

use super::FileContext;
use super::mixins::space_after_punctuation::{self, SpaceAfterPunctuation};
use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use crate::tokens::{Token, Tokens};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceAfterSemicolon),
    status: super::Status::Verified,
    notes: "Shares `SpaceAfterPunctuation` (`src/cops/mixins`); `;}` follows `Layout/SpaceInsideBlockBraces`' `EnforcedStyle`.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceAfterSemicolon";

/// The native-cop hook.
pub struct SpaceAfterSemicolon;

/// The cop for one configuration.
#[derive(Debug, Clone)]
pub struct Cfg {
    /// `space_style_before_rcurly`.
    pub style_before_rcurly: String,
}

impl super::NativeCop for SpaceAfterSemicolon {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            style_before_rcurly: space_after_punctuation::style_before_rcurly(
                config,
                "Layout/SpaceInsideBlockBraces",
            ),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        self.on_new_investigation(file)
    }
}

impl SpaceAfterPunctuation for Cfg {
    fn cop_name(&self) -> &'static str {
        COP_NAME
    }

    fn kind(
        &self,
        _tokens: &Tokens<'_>,
        token: &Token,
        _next_token: &Token,
    ) -> Option<&'static str> {
        token.semicolon().then_some("semicolon")
    }

    fn space_style_before_rcurly(&self) -> &str {
        &self.style_before_rcurly
    }

    /// `super && !semicolon_sequence?(token1, token2)`.
    fn space_missing(&self, tokens: &Tokens<'_>, token1: &Token, token2: &Token) -> bool {
        space_after_punctuation::space_missing(tokens, token1, token2, self.offset())
            && !(token1.semicolon() && token2.semicolon())
    }
}
