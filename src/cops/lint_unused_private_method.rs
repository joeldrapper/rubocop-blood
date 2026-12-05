//! `Lint/UnusedPrivateMethod`: private instance methods that nothing in the
//! project references.
//!
//! Upstream's check runs entirely on the project-wide index (`rubydex`):
//! `on_def` starts with `return unless project_index`, and every other step
//! (resolving the enclosing namespace, `private?` visibility, the project's
//! method references, descendants and overridden ancestors) asks the index.
//! The index only exists when `AllCops/UseProjectIndex` is enabled and the
//! `rubydex` gem is installed; rubocop-native has no index (the runner prints
//! upstream's "`rubydex` gem is not installed" warning), so the port is that
//! early return: no offenses, for every file.
//!
//! Node shapes: none are inspected. Without the index upstream never reaches
//! `checkable_declaration` (`def` with its `any_def`/`any_block`/`sclass`
//! and `class`/`module` ancestors, which would be Prism's DefNode,
//! BlockNode/LambdaNode, SingletonClassNode, ClassNode and ModuleNode), nor
//! the per-file `sym`/`str`/`dsym`/`dstr` literal scans (SymbolNode,
//! StringNode, InterpolatedSymbolNode, InterpolatedStringNode), which are
//! lazy and only run once the index exists.
//!
//! Config: `AllowedNames` and `AllowedPatterns` are only read after the
//! index check (`allowed_name?`), so no value of either can change the
//! result or raise. `AllCops: UseProjectIndex` sends the cop to the bridge,
//! as the other index-aware cops do, so a bridge that has the index gets
//! the full check.

use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::Offense;

pub const COP_NAME: &str = "Lint/UnusedPrivateMethod";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnusedPrivateMethod),
    notes: "Index-only cop: without a project index (no rubydex) upstream reports nothing, \
            and so does the port. 0 diffs: spec corpus, 5 repos (own and default config), \
            stress configs at TargetRubyVersion 2.7 and 3.4, edge-case files, \
            AllowedNames/AllowedPatterns variants (incl. an invalid pattern); \
            UseProjectIndex goes to the bridge",
};

pub struct UnusedPrivateMethod;

pub struct Cfg;

impl super::NativeCop for UnusedPrivateMethod {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The whole check needs the project index: leave it to the bridge.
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
    /// `on_def`: `return unless project_index`, and there is no index.
    fn investigate(&self, _file: &super::FileContext<'_>) -> Vec<Offense> {
        Vec::new()
    }
}
