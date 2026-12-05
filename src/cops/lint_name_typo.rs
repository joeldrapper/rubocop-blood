//! `Lint/NameTypo`, native without a project index.
//!
//! Upstream (rubocop 1.92.3) is index-only: `on_const` and `on_send` (and
//! `on_csend`) both start with `check?`, which is
//! `project_index && defined?(DidYouMean::SpellChecker) &&
//! cop_config.fetch(key, true)`. Without an index (`AllCops/UseProjectIndex`
//! off, or on without the `rubydex` gem) `check?` is false before any option
//! is read, so the cop never registers an offense, never corrects (it has no
//! corrector at all) and never raises. rubocop-native has no project index,
//! so natively the cop reports nothing on any file, whatever `CheckConstants`,
//! `CheckMethods` and `AllowedNames` say (upstream does not read them either).
//!
//! Parser-vs-Prism mapping: none is needed, because without the index no
//! node is ever inspected. For the record, the index paths would match
//! Parser's `const` with a `const` namespace (Prism: a ConstantPathNode whose
//! parent is a ConstantReadNode/ConstantPathNode, excluding the name of a
//! ClassNode/ModuleNode/ConstantPathWriteNode target and anything inside
//! `defined?`) and `send`/`csend` on a `const` receiver (Prism: a CallNode
//! whose receiver is a ConstantReadNode/ConstantPathNode).
//!
//! With `AllCops: UseProjectIndex` truthy, `configure` returns `Err`, so the
//! cop runs in the bridge, which decides about the index exactly as upstream
//! does (see `docs/project-index.md`).

use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::Offense;

pub const COP_NAME: &str = "Lint/NameTypo";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NameTypo),
    notes: "index-only upstream: without a project index it never reports, so natively it reports nothing; zero diffs on the spec corpus, 10 real-world runs and CheckConstants/CheckMethods/AllowedNames variants; UseProjectIndex goes to the bridge",
};

pub struct NameTypo;

pub struct Cfg;

impl super::NativeCop for NameTypo {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // With the index requested, leave the decision (and the index-backed
        // analysis, should the bridge have one) to the bridge.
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
    fn investigate(&self, _file: &super::FileContext<'_>) -> Vec<Offense> {
        // `check?` is false without `project_index`.
        Vec::new()
    }
}
