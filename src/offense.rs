//! Offenses as plain data.
//!
//! Formatters (src/formatter/) turn them into upstream's output formats;
//! `to_json` remains for the milestone 0 spike commands.

// Status fields are for the runner and formatters, integrated later.
#![allow(dead_code)]

use crate::source::{LineIndex, SourceFile};
use serde_json::{Value, json};
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    Info,
    Refactor,
    Convention,
    Warning,
    Error,
    Fatal,
}

impl Severity {
    pub fn name(self) -> &'static str {
        match self {
            Severity::Info => "info",
            Severity::Refactor => "refactor",
            Severity::Convention => "convention",
            Severity::Warning => "warning",
            Severity::Error => "error",
            Severity::Fatal => "fatal",
        }
    }

    /// `Severity#code`: the upper-cased first letter of the name.
    pub fn code(self) -> char {
        match self {
            Severity::Info => 'I',
            Severity::Refactor => 'R',
            Severity::Convention => 'C',
            Severity::Warning => 'W',
            Severity::Error => 'E',
            Severity::Fatal => 'F',
        }
    }

    pub fn parse(s: &str) -> Option<Severity> {
        Some(match s {
            "info" => Severity::Info,
            "refactor" => Severity::Refactor,
            "convention" => Severity::Convention,
            "warning" => Severity::Warning,
            "error" => Severity::Error,
            "fatal" => Severity::Fatal,
            _ => return None,
        })
    }
}

/// One replacement of the byte range `begin..end` by `replacement`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edit {
    pub begin: usize,
    pub end: usize,
    /// Exact bytes, in the source's encoding (not always UTF-8).
    pub replacement: Vec<u8>,
    /// A replacement that is not a string (a cop passed an array to
    /// `corrector.replace`, an upstream bug): upstream's `--format json`
    /// prints the object as JSON, kept here as that JSON text. Such an edit
    /// cannot be applied (upstream raises when it tries); `replacement` is
    /// empty.
    pub replacement_json: Option<String>,
}

impl Edit {
    /// The replacement as text, for display.
    pub fn replacement_str(&self) -> std::borrow::Cow<'_, str> {
        String::from_utf8_lossy(&self.replacement)
    }
}

/// An offense. Ranges are byte offsets into the file's source.
///
/// Upstream's `Offense#status` is spread over `correctable`, `corrected`,
/// `corrected_with_todo` and `disabled`:
///
/// | upstream status        | fields set                                        |
/// |------------------------|---------------------------------------------------|
/// | `:unsupported`         | none                                              |
/// | `:uncorrected`         | `correctable`                                     |
/// | `:corrected`           | `correctable`, `corrected`                        |
/// | `:corrected_with_todo` | `correctable`, `corrected`, `corrected_with_todo` |
/// | `:disabled` / `:todo`  | `disabled`                                        |
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Offense {
    pub cop_name: String,
    pub severity: Severity,
    /// The message as formatters print it: already annotated with the cop
    /// name, details and style guide URL when those are on.
    pub message: String,
    pub begin: usize,
    pub end: usize,
    /// The cop could correct it (status is not `:unsupported`).
    pub correctable: bool,
    /// Edits autocorrect would make (`Offense#corrections`, the corrector's
    /// flattened replacements). Empty when there is no correction.
    pub edits: Vec<Edit>,
    /// The offense's correction as a corrector, for a native cop whose
    /// correction is more than replacements (insertions combine with other
    /// cops' insertions where replacements of an empty range clobber).
    /// `None`: the correction is `edits`, each a `Corrector#replace`.
    pub corrector: Option<crate::corrector::Corrector>,
    /// Autocorrect fixed it (`[Corrected]`).
    pub corrected: bool,
    /// Fixed by disabling the cop in a TODO file (`--auto-gen-config`).
    pub corrected_with_todo: bool,
    /// Suppressed by a directive; formatters only see these with
    /// `--display-suppressed`.
    pub disabled: bool,
    /// The directive's justification, for disabled offenses in JSON.
    pub justification: Option<String>,
    /// `Offense#correction_safe` (JSON `correction.safe`).
    pub correction_safe: bool,
    /// A global offense (`add_global_offense`), which has no source range:
    /// reported at 1:1 with length 0 and no source line (upstream's
    /// `NO_LOCATION`). `begin` and `end` are 0.
    pub global: bool,
    /// The source the positions refer to when it is not the one the runner
    /// passes to `Formatter::file_finished`. With autocorrect, upstream
    /// reports the offenses of every iteration, each located in the source
    /// that iteration inspected, and formatters show lines of that source.
    pub source: Option<Arc<SourceFile>>,
    /// Where the node the cop was visiting when it added this offense
    /// starts, when that is not `begin` (upstream reports a cop error, such
    /// as a `ClobberingError` from the offense's correction, at the visited
    /// node: `ErrorWithAnalyzedFileLocation`).
    pub visited_at: Option<usize>,
    /// What correcting this offense does besides editing the source, as
    /// a corrector block with a side effect does upstream. The runner
    /// performs it when the cop corrects and the offense is not disabled
    /// by a directive; the offense's status is unchanged by it.
    pub effect: Option<Effect>,
}

/// A side effect of an offense's correction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Effect {
    /// `FileUtils.chmod('+x', file)` (`Lint/ScriptPermission`): the
    /// file's mode gains 0o111, following symlinks, ignoring the umask.
    ChmodPlusX,
}

impl Default for Offense {
    fn default() -> Offense {
        Offense {
            cop_name: String::new(),
            severity: Severity::Convention,
            message: String::new(),
            begin: 0,
            end: 0,
            correctable: false,
            edits: Vec::new(),
            corrector: None,
            corrected: false,
            corrected_with_todo: false,
            disabled: false,
            justification: None,
            correction_safe: true,
            global: false,
            source: None,
            visited_at: None,
            effect: None,
        }
    }
}

impl Offense {
    /// `Offense#correctable?`.
    pub fn is_correctable(&self) -> bool {
        self.correctable && !self.disabled
    }

    /// `Offense#corrected?`.
    pub fn is_corrected(&self) -> bool {
        self.corrected || self.corrected_with_todo
    }

    /// The offense in the shape of RuboCop's `--format json` offense hash
    /// (minus `correction`), for the spike commands. The formatters write
    /// JSON themselves (src/formatter/json.rs).
    pub fn to_json(&self, idx: &LineIndex) -> Value {
        let (start_line, start_col) = idx.line_col(self.begin);
        let (last_line, last_col) = idx.line_col(self.end);
        json!({
            "severity": self.severity.name(),
            "message": self.message,
            "cop_name": self.cop_name,
            "corrected": false,
            "correctable": self.correctable,
            "location": {
                "start_line": start_line,
                "start_column": start_col + 1,
                "last_line": last_line,
                "last_column": if last_col == 0 { 1 } else { last_col },
                "length": idx.char_len(self.begin, self.end),
                "line": start_line,
                "column": start_col + 1,
            }
        })
    }
}

/// Sorts offenses the way RuboCop does: by line, then column, then cop name.
pub fn sort(offenses: &mut [Offense]) {
    offenses.sort_by(|a, b| {
        (a.begin, &a.cop_name, &a.message).cmp(&(b.begin, &b.cop_name, &b.message))
    });
}
