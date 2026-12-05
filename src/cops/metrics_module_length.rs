//! `Metrics/ModuleLength`: see `mixins/code_length.rs`, which holds the `CodeLength`
//! mixin and the line counting shared by the four length cops.

use super::mixins::code_length::{self as cl, Kind};

pub const COP_NAME: &str = "Metrics/ModuleLength";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ModuleLength),
    notes: "0 diffs vs RuboCop 1.92.3: spec corpus (12 offenses), rubocop spec suite --only (13), 5 repos own+default config (502), Max 0 stress on the 5 default/ repos (Ruby 2.7 and 3.4 x CountComments, CountAsOne each type/all four/string form; parser_prism variants; Preview: true), edge corpus x 56 configs (Max 0/1, malformed CountAsOne/CountComments/YAML errors).",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ModuleLength;

impl super::NativeCop for ModuleLength {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        cl::configure(Kind::Module, COP_NAME, cop_config, config)
    }
}
