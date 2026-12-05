//! `SimpleTextFormatter` and its subclasses `ClangStyleFormatter`,
//! `ProgressFormatter` (the default) and `QuietFormatter`.

use super::color::{Color, Rainbow};
use super::display_width;
use super::path::smart_path;
use super::{Formatter, FormatterOptions, Output, pluralize};
use crate::offense::{Offense, Severity};
use crate::rstring::{RStr, RubyError, unspell};
use crate::source::SourceFile;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Style {
    /// `simple`: a `== file ==` header, then `C:  1:  5: message` lines.
    Simple,
    /// `clang`: `file:1:5: C: message`, the source line and carets.
    Clang,
    /// `progress`: a mark per file, then the clang listing at the end.
    Progress,
    /// `quiet`: `simple` without the summary when there are no offenses.
    Quiet,
    /// `pacman`: a line of dots eaten file by file, the clang listing as it
    /// goes.
    Pacman,
}

/// `PacmanFormatter`'s progress line.
struct Pacman {
    line: String,
    total_files: usize,
    repetitions: usize,
    cols: usize,
    /// `PACMAN` and `PACDOT`, colored with the global Rainbow (the constants
    /// are built when the class is autoloaded, after the CLI has applied
    /// `--[no-]color`).
    pacman: String,
    pacdot: String,
}

const GHOST: &str = "\u{15E3}";

pub struct TextFormatter {
    style: Style,
    out: Output,
    rainbow: Rainbow,
    pwd: PathBuf,
    safe_autocorrect: bool,
    total_offense_count: usize,
    total_correction_count: usize,
    total_correctable_count: usize,
    /// `progress`: the offense listing, written by `finished`.
    report: Vec<u8>,
    any_offenses: bool,
    /// `progress`: what upstream's `finished` raises when it reports the
    /// offense `report` stops before.
    report_error: Option<RubyError>,
    pacman: Option<Pacman>,
}

/// `SimpleTextFormatter::COLOR_FOR_SEVERITY`.
pub(super) fn severity_color(s: Severity) -> Color {
    match s {
        Severity::Info => Color::Gray,
        Severity::Refactor | Severity::Convention => Color::Yellow,
        Severity::Warning => Color::Magenta,
        Severity::Error | Severity::Fatal => Color::Red,
    }
}

impl TextFormatter {
    pub fn new(
        style: Style,
        out: Output,
        rainbow: Rainbow,
        opts: &FormatterOptions,
    ) -> TextFormatter {
        let pacman = (style == Style::Pacman).then(|| {
            let global = Rainbow {
                enabled: opts.global_color,
            };
            // Rainbow(s).yellow.bright
            let bright = |s: &str| {
                if global.enabled {
                    super::color::wrap_with_sgr(&global.paint(s, Color::Yellow), "1")
                } else {
                    s.to_string()
                }
            };
            Pacman {
                line: String::new(),
                total_files: 0,
                repetitions: 0,
                cols: pacman_cols(out.tty),
                pacman: bright("\u{15E7}"),
                pacdot: bright("\u{2022}"),
            }
        });
        TextFormatter {
            style,
            out,
            rainbow,
            pwd: opts.pwd.clone(),
            safe_autocorrect: opts.safe_autocorrect,
            total_offense_count: 0,
            total_correction_count: 0,
            total_correctable_count: 0,
            report: Vec::new(),
            any_offenses: false,
            report_error: None,
            pacman,
        }
    }

    /// `PacmanFormatter#update_progress_line`.
    fn update_progress_line(&mut self) {
        let p = self.pacman.as_mut().expect("pacman");
        let n = if p.total_files <= p.cols {
            p.total_files
        } else if p.total_files / p.cols != p.repetitions {
            p.cols
        } else {
            p.total_files - p.cols * p.repetitions
        };
        p.line = p.pacdot.repeat(n);
    }

    /// `PacmanFormatter#step`: the first pacman or dot becomes `character`.
    fn step(&mut self, character: &str) -> io::Result<()> {
        let p = self.pacman.as_mut().expect("pacman");
        let at = [p.line.find(&p.pacman), p.line.find(&p.pacdot)]
            .into_iter()
            .flatten()
            .min();
        if let Some(i) = at {
            let len = if p.line[i..].starts_with(&p.pacman) {
                p.pacman.len()
            } else {
                p.pacdot.len()
            };
            p.line.replace_range(i..i + len, character);
        }
        self.out.write_all(p.line.as_bytes())?;
        self.out.write_all(b"\r")?;
        // Upstream tests the last character, so a colored ghost (which ends
        // in an escape sequence) never ends a line.
        if !(p.line.ends_with(GHOST) || p.line.ends_with('.')) {
            return Ok(());
        }
        p.repetitions += 1;
        self.out.write_all(b"\n")?;
        self.update_progress_line();
        Ok(())
    }

    fn count_stats(&mut self, offenses: &[Offense]) {
        self.total_offense_count += offenses.len();
        let corrected = offenses.iter().filter(|o| o.is_corrected()).count();
        self.total_correction_count += corrected;
        let correctable = offenses.iter().filter(|o| o.is_correctable()).count();
        // Upstream subtracts corrected from correctable; a corrected
        // offense is always correctable.
        self.total_correctable_count += correctable.saturating_sub(corrected);
    }

    fn colored_severity_code(&self, o: &Offense) -> String {
        self.rainbow
            .paint(&o.severity.code().to_string(), severity_color(o.severity))
    }

    /// `SimpleTextFormatter#message` of a message that is not plain text:
    /// the bytes `printf` writes after `printf_args` (the `%s` arguments
    /// before it), or what upstream raises, here or in that `printf`.
    fn message(&self, o: &Offense, printf_args: &[&RStr]) -> Result<Vec<u8>, RubyError> {
        // annotate_message: `gsub` checks the string first.
        let m = o.message_rstr();
        m.check_regexp()?;
        let annotated =
            m.rewritten(unspell(&annotate_message(&o.message, self.rainbow)).into_owned());
        // "#{message}#{annotate_message(offense.message)}"
        let prefix = RStr::utf8(self.status_prefix(o));
        let full = RStr::interp(&[&prefix, &annotated])?;
        let mut args = printf_args.to_vec();
        args.push(&full);
        RStr::check_printf(&args)?;
        Ok(full.bytes)
    }

    /// `SimpleTextFormatter#message`: status prefix and the message with
    /// backquoted parts highlighted (the backquotes are dropped).
    fn message_text(&self, o: &Offense) -> String {
        self.status_prefix(o) + &annotate_message(&o.message, self.rainbow)
    }

    fn status_prefix(&self, o: &Offense) -> String {
        if o.disabled {
            self.rainbow.paint("[Suppressed] ", Color::Magenta)
        } else if o.corrected_with_todo {
            self.rainbow.paint("[Todo] ", Color::Green)
        } else if o.is_corrected() {
            self.rainbow.paint("[Corrected] ", Color::Green)
        } else if o.is_correctable() {
            self.rainbow.paint("[Correctable] ", Color::Yellow)
        } else {
            String::new()
        }
    }

    /// `SimpleTextFormatter#report_file`.
    fn report_file_simple(
        &mut self,
        path: &Path,
        offenses: &[Offense],
        source: &SourceFile,
    ) -> io::Result<()> {
        // yellow("== #{smart_path(file)} ==")
        let p = smart_path(path, &self.pwd);
        if self.rainbow.enabled {
            self.out.write_all(b"\x1b[33m")?;
        }
        self.out.write_all(b"== ")?;
        self.out.write_all(&p)?;
        self.out.write_all(b" ==")?;
        if self.rainbow.enabled {
            self.out.write_all(b"\x1b[0m")?;
        }
        self.out.write_all(b"\n")?;
        for o in offenses {
            let (line, col) = position(o, source);
            let sev = self.colored_severity_code(o);
            let message = match o.message_state {
                None => self.message_text(o).into_bytes(),
                Some(_) => self
                    .message(o, &[&RStr::utf8(sev.as_bytes())])
                    .map_err(RubyError::into_io)?,
            };
            let s = format!("{}:{:>3}:{:>3}: ", sev, line, col + 1);
            self.out.write_all(s.as_bytes())?;
            self.out.write_all(&message)?;
            self.out.write_all(b"\n")?;
        }
        Ok(())
    }

    /// `ClangStyleFormatter#report_offense`, into `w`. Nothing is written
    /// for an offense whose message upstream raises on.
    fn report_offense(
        &self,
        w: &mut Vec<u8>,
        path: &Path,
        o: &Offense,
        source: &SourceFile,
    ) -> Result<(), RubyError> {
        let source = o.source.as_deref().unwrap_or(source);
        let p = smart_path(path, &self.pwd);
        let (line, col) = position(o, source);
        let mut colored_path = Vec::with_capacity(p.len() + 9);
        if self.rainbow.enabled {
            colored_path.extend_from_slice(b"\x1b[36m");
            colored_path.extend_from_slice(&p);
            colored_path.extend_from_slice(b"\x1b[0m");
        } else {
            colored_path.extend_from_slice(&p);
        }
        let sev = self.colored_severity_code(o);
        let message = match o.message_state {
            None => self.message_text(o).into_bytes(),
            Some(_) => {
                let path_arg = RStr::utf8(colored_path.clone());
                self.message(o, &[&path_arg, &RStr::utf8(sev.as_bytes())])?
            }
        };
        w.extend_from_slice(&colored_path);
        w.extend_from_slice(format!(":{}:{}: {}: ", line, col + 1, sev).as_bytes());
        w.extend_from_slice(&message);
        w.push(b'\n');
        if o.global {
            return Ok(());
        }
        let line0 = line - 1;
        let source_line = source.line_bytes(line0);
        if is_blank(&source_line) {
            return Ok(());
        }
        let (last_line, last_col) = source.line_index().line_col(o.end);
        // report_line
        w.extend_from_slice(&source_line);
        if last_line != line {
            w.push(b' ');
            w.extend_from_slice(self.rainbow.paint("...", Color::Yellow).as_bytes());
        }
        w.push(b'\n');
        // report_highlighted_area
        let binary = source.encoding().is_binary();
        let line_len = if binary {
            source_line.len()
        } else {
            source.line_text(line0).chars().count()
        };
        let column_length = if last_line == line {
            last_col.saturating_sub(col)
        } else {
            line_len.saturating_sub(col)
        };
        let (space, area) = if binary {
            let b = &source_line[..];
            let a = col.min(b.len());
            let e = (col + column_length).min(b.len());
            (
                (b[..a].iter().filter(|&&c| c == b'\t').count(), {
                    let no_tabs: Vec<u8> = b[..a].iter().copied().filter(|&c| c != b'\t').collect();
                    display_width::of_bytes(&no_tabs)
                }),
                display_width::of_bytes(&b[a..e]),
            )
        } else {
            let text = source.line_text(line0);
            let a = char_to_byte(&text, col);
            let e = char_to_byte(&text, col + column_length);
            let before = &text[..a];
            let no_tabs: String = before.chars().filter(|&c| c != '\t').collect();
            (
                (
                    before.chars().filter(|&c| c == '\t').count(),
                    display_width::of(&no_tabs),
                ),
                display_width::of(&text[a..e]),
            )
        };
        // to_whitespace: the tabs first, then a space per column of the rest.
        w.extend(std::iter::repeat_n(b'\t', space.0));
        w.extend(std::iter::repeat_n(b' ', space.1));
        w.extend(std::iter::repeat_n(b'^', area));
        w.push(b'\n');
        Ok(())
    }

    /// `ClangStyleFormatter#report_file`: the offenses up to one upstream
    /// raises on, then the exception.
    fn report_file_clang(
        &mut self,
        path: &Path,
        offenses: &[Offense],
        source: &SourceFile,
    ) -> io::Result<()> {
        let mut w = Vec::new();
        let mut result = Ok(());
        for o in offenses {
            if let Err(e) = self.report_offense(&mut w, path, o, source) {
                result = Err(e.into_io());
                break;
            }
        }
        self.out.write_all(&w)?;
        result
    }

    fn report_summary(&mut self, file_count: usize) -> io::Result<()> {
        if self.style == Style::Quiet && self.total_offense_count == 0 {
            return Ok(());
        }
        let summary = summary(
            file_count,
            self.total_offense_count,
            self.total_correction_count,
            self.total_correctable_count,
            self.rainbow,
            self.safe_autocorrect,
        );
        self.out.write_all(b"\n")?;
        self.out.write_all(summary.as_bytes())?;
        self.out.write_all(b"\n")
    }
}

/// (1-based line, 0-based column) of an offense; 1:0 for a global one.
pub(super) fn position(o: &Offense, source: &SourceFile) -> (usize, usize) {
    let source = o.source.as_deref().unwrap_or(source);
    if o.global {
        return (1, 0);
    }
    source.line_index().line_col(o.begin)
}

/// Byte offset of character `n` in `s`, clamped to its end.
fn char_to_byte(s: &str, n: usize) -> usize {
    s.char_indices().nth(n).map_or(s.len(), |(i, _)| i)
}

/// RuboCop's `String#blank?`: empty, or only whitespace (as `lstrip`
/// strips it: NUL, tab, LF, VT, FF, CR, space).
fn is_blank(line: &[u8]) -> bool {
    line.iter()
        .all(|b| matches!(b, b'\0' | b'\t' | b'\n' | 0x0B | 0x0C | b'\r' | b' '))
}

/// `annotate_message`: `msg.gsub(/`(.*?)`/m, yellow('\1'))`.
pub(super) fn annotate_message(msg: &str, rainbow: Rainbow) -> String {
    let mut out = String::with_capacity(msg.len() + 16);
    let mut rest = msg;
    while let Some(open) = rest.find('`') {
        let after = &rest[open + 1..];
        let Some(close) = after.find('`') else {
            break;
        };
        out.push_str(&rest[..open]);
        out.push_str(&rainbow.paint(&after[..close], Color::Yellow));
        rest = &after[close + 1..];
    }
    out.push_str(rest);
    out
}

/// `SimpleTextFormatter::Report#summary`.
pub(super) fn summary(
    file_count: usize,
    offense_count: usize,
    correction_count: usize,
    correctable_count: usize,
    rainbow: Rainbow,
    safe_autocorrect: bool,
) -> String {
    let files = pluralize(file_count, "file", false);
    let offenses = rainbow.paint(
        &pluralize(offense_count, "offense", true),
        if offense_count == 0 {
            Color::Green
        } else {
            Color::Red
        },
    );
    let corrections = || {
        rainbow.paint(
            &pluralize(correction_count, "offense", false),
            if correction_count == offense_count {
                Color::Green
            } else {
                Color::Cyan
            },
        )
    };
    let correctable = || {
        if safe_autocorrect {
            format!(
                "{} can be corrected with `rubocop -A`",
                rainbow.paint(
                    &pluralize(correctable_count, "more offense", false),
                    Color::Yellow
                )
            )
        } else {
            format!(
                "{} autocorrectable",
                rainbow.paint(
                    &pluralize(correctable_count, "offense", false),
                    Color::Yellow
                )
            )
        }
    };
    if correction_count > 0 {
        if correctable_count > 0 {
            format!(
                "{files} inspected, {offenses} detected, {} corrected, {}",
                corrections(),
                correctable()
            )
        } else {
            format!(
                "{files} inspected, {offenses} detected, {} corrected",
                corrections()
            )
        }
    } else if correctable_count > 0 {
        format!("{files} inspected, {offenses} detected, {}", correctable())
    } else {
        format!("{files} inspected, {offenses} detected")
    }
}

/// `PacmanFormatter#cols`: the terminal's width, else 80.
///
/// Not reproduced: upstream asks the terminal (`IO#winsize`); this reads
/// `COLUMNS` instead.
fn pacman_cols(tty: bool) -> usize {
    if !tty {
        return 80;
    }
    std::env::var("COLUMNS")
        .ok()
        .and_then(|c| c.parse().ok())
        .filter(|&c| c > 0)
        .unwrap_or(80)
}

impl Formatter for TextFormatter {
    fn started(&mut self, target_files: &[PathBuf]) -> io::Result<()> {
        self.total_offense_count = 0;
        self.total_correction_count = 0;
        self.total_correctable_count = 0;
        if self.style == Style::Progress {
            let s = format!(
                "Inspecting {}\n",
                pluralize(target_files.len(), "file", false)
            );
            self.out.write_all(s.as_bytes())?;
        }
        if let Some(p) = self.pacman.as_mut() {
            p.total_files = target_files.len();
            let s = format!("Eating {}\n", pluralize(target_files.len(), "file", false));
            self.out.write_all(s.as_bytes())?;
            self.update_progress_line();
        }
        Ok(())
    }

    fn file_started(&mut self, _path: &Path) -> io::Result<()> {
        if let Some(p) = &self.pacman {
            let pacman = p.pacman.clone();
            self.step(&pacman)?;
        }
        Ok(())
    }

    fn file_finished(
        &mut self,
        path: &Path,
        source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()> {
        match self.style {
            Style::Progress => {
                if !offenses.is_empty() {
                    self.count_stats(offenses);
                    self.any_offenses = true;
                    // `finished` reports the files; the report stops where
                    // upstream's raises.
                    if self.report_error.is_none() {
                        let mut report = std::mem::take(&mut self.report);
                        for o in offenses {
                            if let Err(e) = self.report_offense(&mut report, path, o, source) {
                                self.report_error = Some(e);
                                break;
                            }
                        }
                        self.report = report;
                    }
                }
                // report_file_as_mark
                let mark = match offenses.iter().max_by_key(|o| o.severity) {
                    None => self.rainbow.paint(".", Color::Green),
                    Some(o) => self.colored_severity_code(o),
                };
                self.out.write_all(mark.as_bytes())
            }
            Style::Pacman => {
                if !offenses.is_empty() {
                    self.count_stats(offenses);
                }
                // next_step: the ghost takes the last offense's color.
                match offenses.last() {
                    None => self.step(".")?,
                    Some(o) => {
                        let ghost = self.rainbow.paint(GHOST, severity_color(o.severity));
                        self.step(&ghost)?;
                    }
                }
                self.report_file_clang(path, offenses, source)
            }
            _ if offenses.is_empty() => Ok(()),
            Style::Simple | Style::Quiet => {
                self.count_stats(offenses);
                self.report_file_simple(path, offenses, source)
            }
            Style::Clang => {
                self.count_stats(offenses);
                self.report_file_clang(path, offenses, source)
            }
        }
    }

    fn finished(&mut self, inspected_files: &[PathBuf]) -> io::Result<()> {
        if self.style == Style::Progress {
            self.out.write_all(b"\n")?;
            if self.any_offenses {
                self.out.write_all(b"\nOffenses:\n\n")?;
                let report = std::mem::take(&mut self.report);
                self.out.write_all(&report)?;
            }
            if let Some(e) = self.report_error.take() {
                self.out.flush()?;
                return Err(e.into_io());
            }
        }
        self.report_summary(inspected_files.len())?;
        self.out.flush()
    }
}
