//! `Metrics/ClassLength`: see `mixins/code_length.rs`, which holds the `CodeLength`
//! mixin and the line counting shared by the four length cops.
//!
//! Parser shapes this cop starts from, and their Prism nodes:
//!
//! * `on_class` (`class`): `ClassNode`.
//! * `on_sclass` (`sclass`), skipped under any `class` ancestor:
//!   `SingletonClassNode` (the mixin counts enclosing `ClassNode`s).
//! * `on_casgn`: `casgn` with an expression is `ConstantWriteNode` /
//!   `ConstantPathWriteNode`; a `casgn` under `or_asgn`/`and_asgn`/`op_asgn`
//!   is the `Constant(Path)(Or|And|Operator)WriteNode`; a `casgn` directly in
//!   the `mlhs` of a `masgn` is a `Constant(Path)TargetNode` in the
//!   `lefts`/`rights` of a `MultiWriteNode` (not one nested in a
//!   `MultiTargetNode` or a splat). The expression must be
//!   `class_definition?`: a `ClassNode`, a `SingletonClassNode`, or a
//!   `CallNode` `new` (not `&.`) on `Struct`/`Class`/`::Struct`/`::Class`
//!   with a literal `BlockNode` (`block`, `numblock` and `itblock`).
//!
//! `class_definition?` returns the captured body, so upstream skips an
//! assigned `Class.new`/`Struct.new` block or `sclass` with an empty body.
//! The mixin checks those too, which only matters when a length of 0 can
//! exceed `Max`: a negative `Max` is left to the bridge.

use super::mixins::code_length::{self as cl, Kind};

pub const COP_NAME: &str = "Metrics/ClassLength";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ClassLength),
    notes: "0 diffs: spec corpus 24, 5 repos own+default 3,778, 15 stress configs on default/ repos (Max 0/5/-1, CountComments, CountAsOne each/all, Ruby 2.7/3.4, parser_prism), edge files x 10 configs; negative Max goes to the bridge (empty assigned Class.new/sclass).",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ClassLength;

impl super::NativeCop for ClassLength {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // An empty assigned `Class.new` block or `sclass` is skipped
        // upstream (see above); with `Max >= 0` it can never be reported.
        if let Some(crate::config::value::Value::Int(max)) = cop_config.get("Max")
            && *max < 0
        {
            return Err(format!("negative Max {max}"));
        }
        cl::configure(Kind::Class, COP_NAME, cop_config, config)
    }
}
