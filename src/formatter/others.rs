//! The smaller formatters: `emacs`, `files`, `offenses`, `worst`, `github`.

use super::color::{Color, Rainbow};
use super::path::{self, pathname_cmp, relative_path_from, smart_path};
use super::text::position;
use super::{Formatter, FormatterOptions, Output, pluralize};
use crate::offense::{Offense, Severity};
use crate::rstring::{RStr, RubyError};
use crate::source::SourceFile;
use std::collections::HashMap;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// `EmacsStyleFormatter`: `/abs/path:1:5: C: [Correctable] message`, with
/// newlines in the message turned into spaces. Never colored.
pub struct EmacsFormatter {
    out: Output,
}

impl EmacsFormatter {
    pub fn new(out: Output) -> EmacsFormatter {
        EmacsFormatter { out }
    }
}

impl Formatter for EmacsFormatter {
    fn started(&mut self, _target_files: &[PathBuf]) -> io::Result<()> {
        Ok(())
    }
    fn file_started(&mut self, _path: &Path) -> io::Result<()> {
        Ok(())
    }
    fn file_finished(
        &mut self,
        path: &Path,
        source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()> {
        let p = path::bytes(path);
        for o in offenses {
            let (line, col) = position(o, source);
            let prefix = if o.disabled {
                "[Suppressed] "
            } else if o.corrected_with_todo {
                "[Todo] "
            } else if o.is_corrected() {
                "[Corrected] "
            } else if o.is_correctable() {
                "[Correctable] "
            } else {
                ""
            };
            let message = match o.message_state {
                None => format!("{prefix}{}", o.message)
                    .replace('\n', " ")
                    .into_bytes(),
                Some(_) => emacs_message(prefix, o, &p).map_err(RubyError::into_io)?,
            };
            self.out.write_all(&p)?;
            let rest = format!(":{line}:{}: {}: ", col + 1, o.severity.code());
            self.out.write_all(rest.as_bytes())?;
            self.out.write_all(&message)?;
            self.out.write_all(b"\n")?;
        }
        Ok(())
    }
    fn finished(&mut self, _inspected_files: &[PathBuf]) -> io::Result<()> {
        self.out.flush()
    }
}

/// `EmacsStyleFormatter#message` for a message that is not plain text
/// (`"#{prefix}#{offense.message}"`, or the message itself, then
/// `tr("\n", ' ')`), checked as `printf` checks it after the path.
fn emacs_message(prefix: &str, o: &Offense, path: &[u8]) -> Result<Vec<u8>, RubyError> {
    let m = o.message_rstr();
    let m = if prefix.is_empty() {
        m
    } else {
        RStr::interp(&[&RStr::utf8(prefix), &m])?
    };
    m.check_regexp()?;
    let bytes: Vec<u8> = m
        .bytes
        .iter()
        .map(|&b| if b == b'\n' { b' ' } else { b })
        .collect();
    let m = m.rewritten(bytes);
    RStr::check_printf(&[
        &RStr::utf8(path),
        &RStr::utf8(o.severity.code().to_string()),
        &m,
    ])?;
    Ok(m.bytes)
}

/// `FileListFormatter`: the absolute path of each file with offenses.
pub struct FileListFormatter {
    out: Output,
}

impl FileListFormatter {
    pub fn new(out: Output) -> FileListFormatter {
        FileListFormatter { out }
    }
}

impl Formatter for FileListFormatter {
    fn started(&mut self, _target_files: &[PathBuf]) -> io::Result<()> {
        Ok(())
    }
    fn file_started(&mut self, _path: &Path) -> io::Result<()> {
        Ok(())
    }
    fn file_finished(
        &mut self,
        path: &Path,
        _source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()> {
        if offenses.is_empty() {
            return Ok(());
        }
        self.out.write_all(&path::bytes(path))?;
        self.out.write_all(b"\n")
    }
    fn finished(&mut self, _inspected_files: &[PathBuf]) -> io::Result<()> {
        self.out.flush()
    }
}

/// `OffenseCountFormatter`: offenses per cop, most first.
///
/// Not reproduced: on a terminal upstream also draws a ruby-progressbar
/// progress bar while files are inspected.
pub struct OffenseCountFormatter {
    out: Output,
    counts: HashMap<String, usize>,
    style_guide_links: HashMap<String, Option<String>>,
    offending_files_count: usize,
    display_style_guide: bool,
    global: Rainbow,
    cop_autocorrect: Option<super::CopAutocorrect>,
}

impl OffenseCountFormatter {
    pub fn new(out: Output, opts: &FormatterOptions) -> OffenseCountFormatter {
        OffenseCountFormatter {
            out,
            counts: HashMap::new(),
            style_guide_links: HashMap::new(),
            offending_files_count: 0,
            display_style_guide: opts.display_style_guide,
            global: Rainbow {
                enabled: opts.global_color,
            },
            cop_autocorrect: opts.cop_autocorrect.clone(),
        }
    }
}

/// `offense.message[/ \(http\S+\)\Z/]`, which raises on a broken UTF-8
/// message.
fn offense_style_guide_link(o: &Offense) -> Result<Option<String>, RubyError> {
    if o.message_state.is_some() {
        o.message_rstr().check_regexp()?;
    }
    // A link is ASCII, so the spelled message finds the same one.
    Ok(style_guide_link(&o.message))
}

/// `message[/ \(http\S+\)\Z/]`.
fn style_guide_link(message: &str) -> Option<String> {
    let s = message.strip_suffix('\n').unwrap_or(message);
    let i = s.rfind(|c: char| c.is_ascii_whitespace() || c == '\x0B')?;
    let tail = &s[i..];
    (tail.starts_with(" (http") && tail.len() > " (http".len() + 1 && tail.ends_with(')'))
        .then(|| tail.to_string())
}

/// Lines of a "count  name" table, as `report_summary` prints them for the
/// `offenses` and `worst` formatters.
fn count_table(
    out: &mut Output,
    rows: &[(usize, Vec<u8>)],
    total: usize,
    files: usize,
) -> io::Result<()> {
    out.write_all(b"\n")?;
    let width = total.to_string().len() + 2;
    for (count, name) in rows {
        out.write_all(format!("{:<width$}", count).as_bytes())?;
        out.write_all(name)?;
        out.write_all(b"\n")?;
    }
    out.write_all(b"--\n")?;
    out.write_all(format!("{total}  Total in {}\n\n", pluralize(files, "file", false)).as_bytes())
}

impl Formatter for OffenseCountFormatter {
    fn started(&mut self, _target_files: &[PathBuf]) -> io::Result<()> {
        self.counts.clear();
        self.offending_files_count = 0;
        self.style_guide_links.clear();
        Ok(())
    }
    fn file_started(&mut self, _path: &Path) -> io::Result<()> {
        Ok(())
    }
    fn file_finished(
        &mut self,
        _path: &Path,
        _source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()> {
        for o in offenses {
            *self.counts.entry(o.cop_name.clone()).or_default() += 1;
        }
        if self.display_style_guide {
            for o in offenses {
                let link = self
                    .style_guide_links
                    .entry(o.cop_name.clone())
                    .or_default();
                if link.is_none() {
                    *link = offense_style_guide_link(o).map_err(RubyError::into_io)?;
                }
            }
        }
        if !offenses.is_empty() {
            self.offending_files_count += 1;
        }
        Ok(())
    }
    fn finished(&mut self, _inspected_files: &[PathBuf]) -> io::Result<()> {
        let mut per_cop: Vec<(&String, usize)> = self.counts.iter().map(|(k, v)| (k, *v)).collect();
        per_cop.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));
        let total: usize = per_cop.iter().map(|(_, c)| c).sum();
        let rows: Vec<(usize, Vec<u8>)> = per_cop
            .iter()
            .map(|(cop, count)| {
                let mut info = cop.to_string();
                if let Some(safe) = self.cop_autocorrect.as_ref().and_then(|f| f(cop)) {
                    let label = format!(" [{} Correctable]", if safe { "Safe" } else { "Unsafe" });
                    info.push_str(&self.global.paint(&label, Color::Yellow));
                }
                if let Some(Some(link)) = self.style_guide_links.get(*cop) {
                    info.push_str(link);
                }
                (*count, info.into_bytes())
            })
            .collect();
        count_table(&mut self.out, &rows, total, self.offending_files_count)?;
        self.out.flush()
    }
}

/// `WorstOffendersFormatter`: offenses per file, most first.
pub struct WorstOffendersFormatter {
    out: Output,
    pwd: PathBuf,
    counts: Vec<(Vec<u8>, usize)>,
    binary_paths: Arc<std::collections::HashSet<PathBuf>>,
}

impl WorstOffendersFormatter {
    pub fn new(out: Output, opts: &FormatterOptions) -> WorstOffendersFormatter {
        WorstOffendersFormatter {
            out,
            pwd: opts.pwd.clone(),
            counts: Vec::new(),
            binary_paths: opts.binary_paths.clone(),
        }
    }
}

impl Formatter for WorstOffendersFormatter {
    fn started(&mut self, _target_files: &[PathBuf]) -> io::Result<()> {
        self.counts.clear();
        Ok(())
    }
    fn file_started(&mut self, _path: &Path) -> io::Result<()> {
        Ok(())
    }
    fn file_finished(
        &mut self,
        path: &Path,
        _source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()> {
        if offenses.is_empty() {
            return Ok(());
        }
        // `Pathname#relative_path_from` matches a regexp on the path's
        // basename, which raises on a UTF-8 string that is not valid (a
        // binary one, from the command line outside a UTF-8 locale, is fine).
        if std::str::from_utf8(&path::bytes(path)).is_err() && !self.binary_paths.contains(path) {
            return Err(RubyError::invalid_byte_sequence(crate::rstring::Enc::Utf8).into_io());
        }
        let rel = relative_path_from(&path::bytes(path), &path::bytes(&self.pwd));
        // A hash keyed by Pathname: a repeated file keeps its first place.
        match self.counts.iter_mut().find(|(p, _)| *p == rel) {
            Some(entry) => entry.1 = offenses.len(),
            None => self.counts.push((rel, offenses.len())),
        }
        Ok(())
    }
    fn finished(&mut self, _inspected_files: &[PathBuf]) -> io::Result<()> {
        let mut rows: Vec<(usize, Vec<u8>)> =
            self.counts.iter().map(|(p, c)| (*c, p.clone())).collect();
        rows.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| pathname_cmp(&a.1, &b.1)));
        let total = rows.iter().map(|(c, _)| c).sum();
        let files = rows.len();
        count_table(&mut self.out, &rows, total, files)?;
        self.out.flush()
    }
}

/// `GitHubActionsFormatter`: workflow commands, written at the end.
pub struct GitHubActionsFormatter {
    out: Output,
    pwd: PathBuf,
    minimum_severity_to_fail: Severity,
    /// The commands for every file with offenses, in order.
    report: Vec<u8>,
    /// What upstream's `finished` raises on the offense `report` stops
    /// before.
    report_error: Option<RubyError>,
}

impl GitHubActionsFormatter {
    pub fn new(out: Output, opts: &FormatterOptions) -> GitHubActionsFormatter {
        GitHubActionsFormatter {
            out,
            pwd: opts.pwd.clone(),
            minimum_severity_to_fail: opts.minimum_severity_to_fail,
            report: Vec::new(),
            report_error: None,
        }
    }
}

/// `github_escape(offense.message)` for a message that is not plain text,
/// checked as `printf` checks it after the severity and the path.
fn github_message(o: &Offense, severity: &str, path: &[u8]) -> Result<Vec<u8>, RubyError> {
    let m = o.message_rstr();
    m.check_regexp()?;
    let mut bytes = Vec::with_capacity(m.bytes.len());
    for &b in &m.bytes {
        match b {
            b'%' => bytes.extend_from_slice(b"%25"),
            b'\n' => bytes.extend_from_slice(b"%0A"),
            b'\r' => bytes.extend_from_slice(b"%0D"),
            _ => bytes.push(b),
        }
    }
    let m = m.rewritten(bytes);
    RStr::check_printf(&[&RStr::utf8(severity), &RStr::utf8(path), &m])?;
    Ok(m.bytes)
}

/// `github_escape`.
fn github_escape(s: &str) -> String {
    s.replace('%', "%25")
        .replace('\n', "%0A")
        .replace('\r', "%0D")
}

impl Formatter for GitHubActionsFormatter {
    fn started(&mut self, _target_files: &[PathBuf]) -> io::Result<()> {
        self.report.clear();
        Ok(())
    }
    fn file_started(&mut self, _path: &Path) -> io::Result<()> {
        Ok(())
    }
    fn file_finished(
        &mut self,
        path: &Path,
        source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()> {
        if self.report_error.is_some() {
            return Ok(());
        }
        let p = smart_path(path, &self.pwd);
        for o in offenses {
            let (line, col) = position(o, source);
            let severity = if o.severity < self.minimum_severity_to_fail {
                "warning"
            } else {
                "error"
            };
            let message = match o.message_state {
                None => github_escape(&o.message).into_bytes(),
                Some(_) => match github_message(o, severity, &p) {
                    Ok(m) => m,
                    Err(e) => {
                        // `finished` reports up to here, then raises.
                        self.report_error = Some(e);
                        return Ok(());
                    }
                },
            };
            self.report
                .extend_from_slice(format!("\n::{severity} file=").as_bytes());
            self.report.extend_from_slice(&p);
            self.report
                .extend_from_slice(format!(",line={line},col={}::", col + 1).as_bytes());
            self.report.extend_from_slice(&message);
        }
        Ok(())
    }
    fn finished(&mut self, _inspected_files: &[PathBuf]) -> io::Result<()> {
        let report = std::mem::take(&mut self.report);
        self.out.write_all(&report)?;
        if let Some(e) = self.report_error.take() {
            self.out.flush()?;
            return Err(e.into_io());
        }
        self.out.write_all(b"\n")?;
        self.out.flush()
    }
}

#[cfg(test)]
mod tests {
    use super::style_guide_link;

    #[test]
    fn style_guide_links() {
        assert_eq!(
            style_guide_link("Use x. (https://rubystyle.guide#x)").as_deref(),
            Some(" (https://rubystyle.guide#x)")
        );
        assert_eq!(style_guide_link("Use x. (https://a, https://b)"), None);
        assert_eq!(style_guide_link("Use x."), None);
    }
}
