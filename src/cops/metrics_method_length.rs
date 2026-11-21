//! `Metrics/MethodLength`: see `mixins/code_length.rs`, which holds the `CodeLength`
//! mixin and the line counting shared by the four length cops.

use super::mixins::code_length::{self as cl, Kind};

pub const COP_NAME: &str = "Metrics/MethodLength";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&MethodLength),
    notes: "0 diffs: spec corpus, 10 corpus variants, stress on the 5 default/ repos (Max: 0; CountComments; CountAsOne each type and all four; AllowedMethods/AllowedPatterns; Ruby 2.7 and 3.4). define_method(nil/true/false, or a number with AllowedPatterns) reproduces the upstream cop error.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MethodLength;

impl super::NativeCop for MethodLength {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        cl::configure(Kind::Method, COP_NAME, cop_config, config)
    }
}
