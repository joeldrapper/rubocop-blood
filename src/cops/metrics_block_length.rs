//! `Metrics/BlockLength`: see `mixins/code_length.rs`, which holds the `CodeLength`
//! mixin and the line counting shared by the four length cops.

use super::mixins::code_length::{self as cl, Kind};

pub const COP_NAME: &str = "Metrics/BlockLength";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&BlockLength),
    notes: "0 diffs: spec corpus, 10 corpus variants, stress on the 5 default/ repos (Max: 0; CountComments; CountAsOne each type and all four; AllowedMethods/AllowedPatterns; Ruby 2.7 and 3.4).",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct BlockLength;

impl super::NativeCop for BlockLength {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        cl::configure(Kind::Block, COP_NAME, cop_config, config)
    }
}
