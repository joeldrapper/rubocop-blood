//! Exit statuses, as `CLI`, `CLI::Command::ExecuteRunner` and `Runner`
//! decide them.
//!
//! - 0: every inspected file passed (or `--auto-gen-config`), no errors,
//!   no `--diff` output, and the `--report-unused-todo-entries` audit (if
//!   any) passed.
//! - 1: some offense was a failure (see [`considered_failure`]) *and*
//!   displayed (see [`offense_displayed`]), a cop errored, `--diff`
//!   produced a diff, or the todo audit found unused entries.
//! - 2: an error before or around inspection (options, config, cop names).
//! - 130: interrupted.
//!
//! `--format` has no say: an empty report still exits 0, and a formatter
//! that hides offenses (`quiet`, `files`) still exits 1 for them.
//! `--display-only-correctable` and friends do have a say, because a file's
//! pass/fail looks only at offenses that are displayed. `--fail-fast` stops
//! after the first failing file but the status is computed the same way.
//! `--max-offenses-per-cop` hides offenses from the report but not from
//! the status (the runner decides pass/fail before the limit is applied).

use super::options::{FailLevel, Options};
use crate::offense::Severity;

pub const STATUS_SUCCESS: i32 = 0;
pub const STATUS_OFFENSES: i32 = 1;
pub const STATUS_ERROR: i32 = 2;
/// `Signal.list['INT'] + 128`.
pub const STATUS_INTERRUPTED: i32 = 130;

/// What the status depends on for one offense.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OffenseFacts {
    pub severity: Severity,
    /// Suppressed by a directive (only present with `--display-suppressed`).
    pub disabled: bool,
    pub correctable: bool,
    /// Corrected in this run.
    pub corrected: bool,
    /// `Runner#supports_safe_autocorrect?`: correctable, the cop supports
    /// autocorrect, and the *default* config does not mark it unsafe.
    pub safe_correctable: bool,
}

/// `Severity.minimum_to_fail(options, config)`: `--fail-level`, else
/// `AllCops: FailLevel` (which the config resolves, `warning` under
/// preview), else `refactor`. `--fail-level autocorrect` keeps the
/// configured threshold.
pub fn minimum_severity_to_fail(opts: &Options, config_fail_level: Option<Severity>) -> Severity {
    match opts.fail_level {
        Some(FailLevel::Severity(s)) => s,
        Some(FailLevel::Autocorrect) | None => config_fail_level.unwrap_or(Severity::Refactor),
    }
}

/// `Runner#considered_failure?`.
pub fn considered_failure(opts: &Options, min: Severity, o: &OffenseFacts) -> bool {
    if o.disabled {
        return false;
    }
    if opts.fail_level == Some(FailLevel::Autocorrect) && o.correctable {
        return true;
    }
    !o.corrected && o.severity >= min
}

/// `Runner#offense_displayed?`.
pub fn offense_displayed(opts: &Options, min: Severity, o: &OffenseFacts) -> bool {
    if opts.display_only_fail_level_offenses {
        considered_failure(opts, min, o)
    } else if opts.display_only_safe_correctable {
        o.safe_correctable
    } else if opts.display_only_correctable {
        o.correctable
    } else {
        true
    }
}

/// Whether a file passed (`Runner#inspect_files`); `--fail-fast` stops at
/// the first file for which this is false.
pub fn file_passed(opts: &Options, min: Severity, offenses: &[OffenseFacts]) -> bool {
    !offenses
        .iter()
        .any(|o| considered_failure(opts, min, o) && offense_displayed(opts, min, o))
}

/// The outcome of an inspection run, for [`run_status`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RunOutcome {
    /// Interrupted (`Runner#aborting?`).
    pub aborting: bool,
    /// Every inspected file passed (`-L` counts as passed).
    pub all_passed: bool,
    /// Errors collected by the runner (cop crashes, infinite loops).
    pub errors: usize,
    /// Non-empty diffs under `--diff`.
    pub diffs: usize,
    /// The `--report-unused-todo-entries` audit's status, when it ran.
    pub todo_audit: Option<i32>,
}

/// `ExecuteRunner#execute_runner`'s status.
pub fn run_status(opts: &Options, r: &RunOutcome) -> i32 {
    let all_pass_or_excluded = (r.all_passed || opts.auto_gen_config) && r.diffs == 0;
    let status = if r.aborting {
        STATUS_INTERRUPTED
    } else if all_pass_or_excluded && r.errors == 0 {
        STATUS_SUCCESS
    } else {
        STATUS_OFFENSES
    };
    // merge_todo_audit_status
    if status == STATUS_INTERRUPTED || !opts.report_unused_todo_entries {
        return status;
    }
    match (status, r.todo_audit) {
        (STATUS_SUCCESS, Some(audit)) => audit,
        _ => status,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn off(severity: Severity) -> OffenseFacts {
        OffenseFacts {
            severity,
            disabled: false,
            correctable: false,
            corrected: false,
            safe_correctable: false,
        }
    }

    #[test]
    fn fail_levels() {
        let mut opts = Options::default();
        let min = minimum_severity_to_fail(&opts, None);
        assert_eq!(min, Severity::Refactor);
        assert!(!file_passed(&opts, min, &[off(Severity::Convention)]));
        assert!(file_passed(&opts, min, &[off(Severity::Info)]));

        opts.fail_level = Some(FailLevel::Severity(Severity::Warning));
        let min = minimum_severity_to_fail(&opts, Some(Severity::Info));
        assert!(file_passed(&opts, min, &[off(Severity::Convention)]));

        opts.fail_level = Some(FailLevel::Autocorrect);
        let min = minimum_severity_to_fail(&opts, Some(Severity::Fatal));
        let mut c = off(Severity::Info);
        c.correctable = true;
        assert!(!file_passed(&opts, min, &[c]));
        assert!(file_passed(&opts, min, &[off(Severity::Error)]));
    }

    #[test]
    fn display_filters_gate_failure() {
        let opts = Options {
            display_only_correctable: true,
            ..Default::default()
        };
        let min = minimum_severity_to_fail(&opts, None);
        assert!(file_passed(&opts, min, &[off(Severity::Error)]));
        let mut corrected = off(Severity::Error);
        corrected.corrected = true;
        assert!(file_passed(&Options::default(), min, &[corrected]));
    }

    #[test]
    fn statuses() {
        let mut opts = Options::default();
        let ok = RunOutcome {
            all_passed: true,
            ..Default::default()
        };
        assert_eq!(run_status(&opts, &ok), 0);
        assert_eq!(run_status(&opts, &RunOutcome { diffs: 1, ..ok }), 1);
        assert_eq!(run_status(&opts, &RunOutcome { errors: 1, ..ok }), 1);
        assert_eq!(
            run_status(
                &opts,
                &RunOutcome {
                    aborting: true,
                    ..ok
                }
            ),
            130
        );
        opts.auto_gen_config = true;
        assert_eq!(run_status(&opts, &RunOutcome::default()), 0);
        opts.report_unused_todo_entries = true;
        assert_eq!(
            run_status(
                &opts,
                &RunOutcome {
                    todo_audit: Some(1),
                    ..ok
                }
            ),
            1
        );
    }
}
