//! `Layout/InitialIndentation` (rubocop 1.92.3).
//!
//! Upstream's `on_new_investigation`: the first non-comment token of
//! `processed_source.tokens` (from [`FileContext::tokens`]), when its column
//! is not zero, is reported if spaces or tabs precede it on its line
//! (`range_with_surrounding_space(side: :left, newlines: false)`), and the
//! correction removes them (`range_between(space_range.begin_pos,
//! token.begin_pos)`). A token preceded by something else (a byte order
//! mark, `\f`, `\v`) has a non-zero column but an empty space range, so it
//! is not reported, as upstream.

use super::FileContext;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&InitialIndentation),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 repos own + default config, TargetRubyVersion 2.7; \
            autocorrect -a/-A on rails, mastodon, discourse and the spec corpus",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/InitialIndentation";
const MSG: &str = "Indentation of first line in file detected.";

/// The native-cop hook.
pub struct InitialIndentation;

/// The cop has no parameters.
#[derive(Debug, Clone, Default)]
pub struct Cfg;

impl super::NativeCop for InitialIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        check(file)
    }
}

/// Runs the cop over one file.
pub fn check(file: &FileContext<'_>) -> Vec<Offense> {
    // first_token
    let Some(token) = file.tokens().as_slice().iter().find(|t| !t.comment()) else {
        return vec![];
    };
    let raw = &file.source.raw;
    let begin = token.begin;
    // `token.column.zero?`
    if begin == 0 || raw[begin - 1] == b'\n' {
        return vec![];
    }
    let Some(space_begin) = space_to_the_left(raw, begin) else {
        return vec![];
    };
    vec![Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message: MSG.to_string(),
        begin,
        end: token.end,
        correctable: true,
        edits: vec![Edit {
            begin: space_begin,
            end: begin,
            replacement: Vec::new(),
            replacement_json: None,
        }],
        ..Default::default()
    }]
}

/// The begin of `range_with_surrounding_space(side: :left, newlines: false)`
/// for a range beginning at `begin`: the spaces and tabs before it (line
/// continuations are not walked). `None` when there are none, i.e. the
/// space range equals the token's range.
fn space_to_the_left(raw: &[u8], begin: usize) -> Option<usize> {
    let mut pos = begin;
    while pos > 0 && matches!(raw[pos - 1], b' ' | b'\t') {
        pos -= 1;
    }
    (pos != begin).then_some(pos)
}

#[cfg(test)]
mod tests {
    use super::space_to_the_left;

    #[test]
    fn layout_initial_indentation_space_range() {
        assert_eq!(space_to_the_left(b"  def f", 2), Some(0));
        assert_eq!(space_to_the_left(b"# c\n \tx", 6), Some(4));
        assert_eq!(space_to_the_left("\u{feff}puts".as_bytes(), 3), None);
        assert_eq!(space_to_the_left("\u{feff}  puts".as_bytes(), 5), Some(3));
    }
}
