//! `Layout/EmptyLinesAroundExceptionHandlingKeywords`: not native yet, so it runs in the Ruby bridge.
//!
//! To port it, replace this file with the native cop and point `COP` at
//! it (see the guide in `mod.rs` and `style_string_literals.rs`).

pub const COP: super::Cop = super::Cop::BRIDGE;
