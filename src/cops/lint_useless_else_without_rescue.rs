//! `Lint/UselessElseWithoutRescue`, native: it never reports on a file it
//! is given, and that is upstream's behaviour on every such file.
//!
//! Upstream (rubocop 1.92.3) does not look at the AST at all. In
//! `on_new_investigation` it reports each of the Parser gem's diagnostics
//! whose reason is `:useless_else` (at the diagnostic's location, with the
//! diagnostic's level as severity), and `maximum_target_ruby_version 2.5`
//! limits it to targets whose Parser grammar (2.5 and below) emits that
//! diagnostic as a warning instead of failing the parse.
//!
//! There is no Parser node shape to map onto Prism: the diagnostic comes
//! from Parser's builder (`begin_body` with an `else` and no `rescue`
//! bodies), for every body statement that takes one (`begin`, `def`,
//! `defs`, `class`, `sclass`, `module`, `do` blocks, with or without
//! `ensure`). Prism rejects every one of those sources
//! (`begin_lonely_else` or `unexpected_token_ignore`; its oldest grammar is
//! 3.3, where the construct is a syntax error), and the runner sends a file
//! Prism rejects to the Ruby bridge with every cop, this one included, so
//! upstream's own Parser run reports the offense. A file Prism accepts has
//! no `else` without `rescue`, so upstream reports nothing on it, and
//! neither does this cop.

use crate::config::{Config, CopConfig};
use crate::offense::Offense;

pub const COP_NAME: &str = "Lint/UselessElseWithoutRescue";

pub const COP: super::Cop = super::Cop {
    native: Some(&UselessElseWithoutRescue),
    status: super::Status::Verified,
    notes: "native no-op: every source with the offense is rejected by Prism, so the runner \
            bridges that file whole; 0 diffs: spec corpus (target 2.5), corpus (own and default \
            config)",
};

pub struct UselessElseWithoutRescue;

struct Cfg;

impl super::NativeCop for UselessElseWithoutRescue {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, _file: &super::FileContext<'_>) -> Vec<Offense> {
        vec![]
    }
}
