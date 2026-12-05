//! `Metrics/BlockLength`: see `mixins/code_length.rs`, which holds the `CodeLength`
//! mixin and the line counting shared by the four length cops.

use super::mixins::code_length::{self as cl, Kind};

pub const COP_NAME: &str = "Metrics/BlockLength";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BlockLength),
    notes: "Verified 0 diffs vs RuboCop 1.92.3: spec corpus (13); edge corpus with 3 configs (AllowedMethods incl. Recv.meth/.meth forms, AllowedPatterns, lambda/super/Class.new, Ruby 3.4, default *.gemspec Exclude; 14/17/9); 5 repos own+default config (19820); 18 stress variants on the 5 default/ repos (Max 0/5, CountComments, CountAsOne each type and all four, AllowedMethods, AllowedPatterns, deprecated IgnoredMethods/ExcludedMethods/IgnoredPatterns, Ruby 2.7/3.4, parser_prism).",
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
