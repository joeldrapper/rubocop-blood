//! `Lint/RedundantCopDisableDirective`, native: it is computed by the runner,
//! as upstream computes it in `Runner#add_redundant_disables`, not by a cop
//! in the team.
//!
//! Upstream's cop has no `on_*` callbacks: in the inspection team its
//! `on_new_investigation` returns at once (`offenses_to_check` is `nil`), so
//! it never reports there. After all other cops have run on a file, the
//! runner mobilizes a team of just this cop, hands it the file's offenses
//! and reports what it finds (and, with `-a`/`-A`, corrects it and inspects
//! the file once more). rubocop-native does the same in Rust:
//!
//! - `crate::directives::redundant_check_runs` /
//!   `crate::directives::redundant_disables` (`src/directives/redundant.rs`)
//!   are `check_for_redundant_disables?`, the team's roundup of the cop and
//!   the cop itself, with its corrections;
//! - `src/runner/inspect.rs` runs them on the last pass of every file
//!   (`Runner#add_redundant_disables`, with `offenses_to_check` as upstream
//!   builds it from every iteration, the `Severity`/`AutoCorrect`
//!   overrides, message annotation, the extra inspection loop after a
//!   correction, and `--disable-uncorrectable` through
//!   `src/runner/todo.rs`) and leaves the cop out of the team, so it is
//!   never sent to the Ruby bridge, whatever else runs there.
//!
//! This entry registers the cop as native. Its [`super::ConfiguredCop`] is
//! the team's copy of upstream's cop: it reports nothing.

use crate::config::{Config, CopConfig};
use crate::offense::Offense;

pub const COP_NAME: &str = "Lint/RedundantCopDisableDirective";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantCopDisableDirective),
    notes: "Computed by the runner after the other cops (`Runner#add_redundant_disables`): `src/directives/redundant.rs`, `src/runner/inspect.rs`, `src/runner/todo.rs` (`--disable-uncorrectable`); never sent to the bridge. Upstream rejects `--only` naming it (exit 2, matched) and skips the pass under any other `--only`. Zero diffs in full runs (no --only, offenses + -a/-A bytes): 5 repos default/src (whole sinatra/rubocop-rspec/mastodon, every directive file of rails/discourse), spec corpus (own groups, and 67 groups with directives under their config + this cop and under default config), adversarial fixtures at Ruby 2.7 and 3.4 (disable/enable/todo, -next/next/push/pop, all, departments, unknown/misspelled/unqualified cops, duplicates, nested and repeated ranges, -- reasons, free comments, first/only/last line, no final newline, CRLF, BOM, Latin-1, Shift_JIS, binary, __END__, heredocs, line continuations, syntax error) with config-disabled/Exclude'd/pending/preview-disabled cops, NewCops, DisabledByDefault, this cop disabled/Excluded/Severity/AutoCorrect false/contextual, --except (cop, department, Lint, itself), --ignore-disable-comments, --enable/--disable-pending-cops, --disable-uncorrectable with -a/-A, -x",
};

pub struct RedundantCopDisableDirective;

/// The cop as the inspection team holds it: upstream's
/// `on_new_investigation` returns unless `offenses_to_check` is set, which
/// only `Runner#team_for_redundant_disables` does.
pub struct TeamCopy;

impl super::NativeCop for RedundantCopDisableDirective {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(TeamCopy))
    }

    /// The runner's pass corrects natively in every run.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for TeamCopy {
    fn investigate(&self, _file: &super::FileContext<'_>) -> Vec<Offense> {
        vec![]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cops::NativeCop;

    #[test]
    fn is_registered_as_native() {
        let cop = crate::cops::find(COP_NAME).expect("native");
        assert_eq!(cop.name(), COP_NAME);
        assert!(cop.native_autocorrect());
        assert!(RedundantCopDisableDirective.native_autocorrect());
    }
}
