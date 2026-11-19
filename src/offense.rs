//! Offenses as plain data, and RuboCop-compatible JSON output.

use crate::source::LineIndex;
use serde_json::{Value, json};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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
    pub replacement: String,
}

/// An offense. Ranges are byte offsets into the file's source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Offense {
    pub cop_name: String,
    pub severity: Severity,
    pub message: String,
    pub begin: usize,
    pub end: usize,
    pub correctable: bool,
    /// Edits autocorrect would make. Empty when there is no correction.
    pub edits: Vec<Edit>,
}

impl Offense {
    /// The offense in the shape of RuboCop's `--format json` offense hash
    /// (minus `correction`, which the spike does not compare yet).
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
