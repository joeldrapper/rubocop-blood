//! `Layout/SpaceAfterComma` (rubocop 1.92.3).
//!
//! Upstream's cop is `SpaceAfterPunctuation` (`src/cops/mixins`) over
//! `processed_source.tokens` with two hooks: `kind` (a `tCOMMA` not followed
//! by a `tSEMI`) and `space_style_before_rcurly` (the `EnforcedStyle` of
//! `Layout/SpaceInsideHashLiteralBraces`, from the whole configuration).

use super::FileContext;
use super::mixins::space_after_punctuation::{SpaceAfterPunctuation, style_before_rcurly};
use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use crate::tokens::{Token, Tokens};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceAfterComma),
    status: super::Status::Verified,
    notes: "Shares `SpaceAfterPunctuation` (`src/cops/mixins`); native autocorrect.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceAfterComma";

/// The native-cop hook.
pub struct SpaceAfterComma;

#[derive(Debug, Clone, Default)]
pub struct Cfg {
    /// `space_style_before_rcurly`.
    pub rcurly_style: String,
}

impl super::NativeCop for SpaceAfterComma {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            rcurly_style: style_before_rcurly(config, "Layout/SpaceInsideHashLiteralBraces"),
        }))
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
        next_token: &Token,
    ) -> Option<&'static str> {
        (token.comma() && !next_token.semicolon()).then_some("comma")
    }

    fn space_style_before_rcurly(&self) -> &str {
        &self.rcurly_style
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        self.on_new_investigation(file)
    }
}
