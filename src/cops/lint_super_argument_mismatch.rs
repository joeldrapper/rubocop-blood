//! `Lint/SuperArgumentMismatch`, native: it never reports, and that is
//! upstream's behaviour wherever rubocop-native runs.
//!
//! Upstream (rubocop 1.92.3) only looks at `super` nodes, and `on_super`
//! starts with `return unless project_index`. The project index exists only
//! when `AllCops/UseProjectIndex` is enabled *and* the `rubydex` gem is
//! installed. rubocop-native has no project index (the runner prints
//! upstream's "`rubydex` gem is not installed" warning when the option is
//! on, in `src/runner/mod.rs`), so upstream's `project_index` is always
//! `nil` here and the cop returns before inspecting anything. `ProjectIndexHelp#external_dependency_checksum`
//! is `nil` without an index too, and the cop reads no option of its own.
//!
//! Parser-vs-Prism mapping, for when an index exists: Parser's `super`
//! (explicit arguments) is Prism's SuperNode, and `zsuper` (bare `super`,
//! never checked) is ForwardingSuperNode. The offense would cover
//! `SuperNode#keyword_loc`. Everything past the node itself (the enclosing
//! class's declaration, its ancestry and the overridden method's signature)
//! comes from `rubydex`, which has no native counterpart, so none of it is
//! reachable.

use crate::config::{Config, CopConfig};
use crate::offense::Offense;

pub const COP_NAME: &str = "Lint/SuperArgumentMismatch";

pub const COP: super::Cop = super::Cop {
    native: Some(&SuperArgumentMismatch),
    status: super::Status::Verified,
    notes: "native no-op: upstream returns unless `project_index`, which needs rubydex (no \
            native index); 0 diffs: spec corpus, 5 repos (own and default config), \
            UseProjectIndex: true",
};

pub struct SuperArgumentMismatch;

struct Cfg;

impl super::NativeCop for SuperArgumentMismatch {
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
