//! `Lint/ArgumentMismatch`, native: it never reports, and that is upstream's
//! behaviour wherever rubocop-native runs the cop natively.
//!
//! Upstream (rubocop 1.92.3) checks `send`/`csend` nodes, and `on_send`
//! starts with `return unless checkable_call?(node)`, whose first condition
//! is `project_index`. The project index exists only when
//! `AllCops/UseProjectIndex` is enabled *and* the `rubydex` gem loads.
//! rubocop-native has no project index (the runner prints upstream's
//! "`rubydex` gem is not installed" warning when the option is on, in
//! `src/runner/mod.rs`), so with the option off (the default) upstream's
//! `project_index` is `nil` and the cop returns before inspecting anything.
//! `ProjectIndexHelp#external_dependency_checksum` is `nil` without an index
//! too, and the cop reads no option of its own.
//!
//! With `AllCops: UseProjectIndex` on, `configure` defers to the bridge, as
//! the other index-aware cops do (`Lint/InheritException`,
//! `Lint/DuplicateMethods`): that is where an index will reach the cop
//! (phase A of the project-index plan), and it keeps the native cop to the
//! one case it is known to match.
//!
//! Parser-vs-Prism mapping, for when an index exists natively: Parser's
//! `send`/`csend` with a `const` receiver is Prism's CallNode whose receiver
//! is a ConstantReadNode or ConstantPathNode; the offense would cover
//! `CallNode#message_loc` (`node.loc.selector`). Everything past the node
//! (resolving the receiver, its ancestry and the singleton method's
//! signature) comes from `rubydex`, which has no native counterpart.

use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::Offense;

pub const COP_NAME: &str = "Lint/ArgumentMismatch";

pub const COP: super::Cop = super::Cop {
    native: Some(&ArgumentMismatch),
    status: super::Status::Verified,
    notes: "native no-op: upstream returns unless `project_index`, which needs rubydex (no \
            native index); 0 diffs: spec corpus, 5 repos (default and own-enabled config); \
            UseProjectIndex goes to the bridge",
};

pub struct ArgumentMismatch;

struct Cfg;

impl super::NativeCop for ArgumentMismatch {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `checkable_call?`: everything the cop does needs `project_index`.
        // When the project asks for one, leave the cop to the bridge.
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    // `on_send`/`on_csend`: `checkable_call?` is false without an index.
    fn investigate(&self, _file: &super::FileContext<'_>) -> Vec<Offense> {
        vec![]
    }
}
