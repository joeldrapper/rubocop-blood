//! `Metrics/AbcSize`: see `metrics_method_complexity.rs`, which holds the
//! `MethodComplexity` mixin and the scoring shared by the three cops.

use super::mixins::method_complexity::{self as mc, Kind};

pub const COP_NAME: &str = "Metrics/AbcSize";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&AbcSize),
    notes: "0 diffs: spec corpus, 10 corpus variants, Max:0 stress (default, CountRepeatedAttributes false, Ruby 2.7, 3.4)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct AbcSize;

impl super::NativeCop for AbcSize {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        mc::configure(Kind::AbcSize, COP_NAME, cop_config, config)
    }
}
