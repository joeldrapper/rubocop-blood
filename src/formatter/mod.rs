//! Output formatters, byte-identical to RuboCop 1.92.3's
//! (lib/rubocop/formatter/*.rb), as streaming writers.
//!
//! The runner builds a [`FormatterSet`] from the `-f`/`-o` pairs (see
//! [`FormatterSet::from_specs`]) and calls the [`Formatter`] methods in
//! target-file order. Built in: `progress` (the default), `json`, `simple`,
//! `clang`, `emacs`, `files`, `quiet`, `offenses`, `worst`, `github`, `pacman`.
//! The other upstream formatters (`autogenconf`, `fuubar`, `html`, `junit`,
//! `markdown`, `sarif`, `tap`) and custom formatter classes give
//! [`FormatterError::NotImplemented`].

// The runner (milestone 1 integration) is the user of this API.
#![allow(dead_code)]

mod color;
pub(crate) mod display_width;
mod json;
mod others;
mod path;
mod text;

pub use json::JsonMetadata;

use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use color::Rainbow;
use std::cell::RefCell;
use std::fmt;
use std::io::{self, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

/// The formatter API (upstream's `BaseFormatter`).
pub trait Formatter {
    fn started(&mut self, target_files: &[PathBuf]) -> io::Result<()>;
    fn file_started(&mut self, path: &Path) -> io::Result<()>;
    /// Errors and warnings the runner collected for a file (cop errors,
    /// infinite loops ...), uncolored, before `file_finished`. Only `json`
    /// reports them.
    fn file_problems(
        &mut self,
        _path: &Path,
        _errors: &[String],
        _warnings: &[String],
    ) -> io::Result<()> {
        Ok(())
    }
    fn file_finished(
        &mut self,
        path: &Path,
        source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()>;
    fn finished(&mut self, inspected_files: &[PathBuf]) -> io::Result<()>;
}

/// Whether a cop supports autocorrect and if so whether it is safe: `None`
/// when it does not, else `Some(safe)`. Upstream (`OffenseCountFormatter#cop_information`)
/// instantiates the cop without the project config: `correctable?` is
/// `support_autocorrect?` (or `--disable-uncorrectable`), `safe` is the
/// default config's `Safe && SafeAutoCorrect`.
pub type CopAutocorrect = Arc<dyn Fn(&str) -> Option<bool> + Send + Sync>;

/// What upstream formatters read from the CLI options.
#[derive(Clone)]
pub struct FormatterOptions {
    /// `--color` (`Some(true)`) / `--no-color` (`Some(false)`).
    pub color: Option<bool>,
    /// `Rainbow.enabled` after the CLI has applied `--[no-]color`; see
    /// [`global_color`]. Used for text upstream colors with the global
    /// `Rainbow()` rather than the formatter's own (the `offenses`
    /// formatter's "[Safe Correctable]").
    pub global_color: bool,
    /// `options[:safe_autocorrect]` (`-a`): the summary then says "can be
    /// corrected with `rubocop -A`".
    pub safe_autocorrect: bool,
    /// `--display-style-guide` (`offenses` formatter: append the link).
    pub display_style_guide: bool,
    /// `PathUtil.pwd`: paths under it are shown relative to it.
    pub pwd: PathBuf,
    /// JSON `metadata`.
    pub metadata: JsonMetadata,
    /// `Severity.minimum_to_fail` (`--fail-level`, else `AllCops:
    /// FailLevel`, default refactor): the `github` formatter reports
    /// offenses below it as warnings.
    pub minimum_severity_to_fail: Severity,
    /// For the `offenses` formatter: whether a cop supports autocorrect and
    /// whether that is safe (`None`: not correctable; `Some(safe)`).
    pub cop_autocorrect: Option<CopAutocorrect>,
    /// Target files that are not valid UTF-8 but that upstream holds as
    /// binary strings ([`crate::discovery::find_targets`]).
    pub binary_paths: Arc<std::collections::HashSet<PathBuf>>,
}

impl Default for FormatterOptions {
    fn default() -> Self {
        FormatterOptions {
            color: None,
            global_color: global_color(None),
            safe_autocorrect: false,
            display_style_guide: false,
            pwd: std::env::current_dir().unwrap_or_default(),
            metadata: JsonMetadata::default(),
            minimum_severity_to_fail: Severity::Refactor,
            cop_autocorrect: None,
            binary_paths: Arc::default(),
        }
    }
}

/// `Rainbow.enabled` as upstream ends up with it: on when stdout and stderr
/// are terminals and `TERM` isn't `dumb`, or `CLICOLOR_FORCE=1`; then
/// `--color` / `--no-color` override it.
pub fn global_color(color: Option<bool>) -> bool {
    if let Some(c) = color {
        return c;
    }
    let force = std::env::var("CLICOLOR_FORCE").as_deref() == Ok("1");
    let tty = io::stdout().is_terminal() && io::stderr().is_terminal();
    let dumb = std::env::var("TERM").as_deref() == Ok("dumb");
    force || (tty && !dumb)
}

/// Where a formatter writes.
pub struct Output {
    writer: Box<dyn Write>,
    /// `output.tty?`: color defaults on only for terminals.
    tty: bool,
    /// The formatter is the only one writing to this stream, so it may
    /// stream output that upstream writes all at once (`json`).
    exclusive: bool,
}

impl Output {
    pub fn new(writer: Box<dyn Write>, tty: bool, exclusive: bool) -> Output {
        Output {
            writer,
            tty,
            exclusive,
        }
    }

    /// An in-memory output (tests).
    pub fn buffer(buf: SharedBuffer) -> Output {
        Output::new(Box::new(buf), false, true)
    }
}

impl Write for Output {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.writer.write(buf)
    }
    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        self.writer.write_all(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.writer.flush()
    }
}

/// A byte buffer several writers can share (tests, capturing output).
#[derive(Clone, Default)]
pub struct SharedBuffer(pub Rc<RefCell<Vec<u8>>>);

impl SharedBuffer {
    pub fn take(&self) -> Vec<u8> {
        std::mem::take(&mut self.0.borrow_mut())
    }
}

impl Write for SharedBuffer {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.borrow_mut().extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Standard output or error shared by every formatter writing to it, so
/// their output interleaves in call order as upstream's (all of them write
/// to the same `$stdout`). Buffered; flushed after every write on a
/// terminal, as Ruby flushes a tty, so progress marks show as files finish.
#[derive(Clone)]
pub struct StdStream {
    inner: Rc<RefCell<io::BufWriter<Box<dyn Write>>>>,
    tty: bool,
    /// Warnings go to stderr too, so no formatter has it to itself.
    stderr: bool,
}

impl StdStream {
    pub fn stdout() -> StdStream {
        StdStream {
            inner: Rc::new(RefCell::new(io::BufWriter::with_capacity(
                64 * 1024,
                Box::new(io::stdout()),
            ))),
            tty: io::stdout().is_terminal(),
            stderr: false,
        }
    }

    /// `--stderr`: upstream sets `$stdout = $stderr`.
    pub fn stderr() -> StdStream {
        StdStream {
            inner: Rc::new(RefCell::new(io::BufWriter::with_capacity(
                64 * 1024,
                Box::new(io::stderr()),
            ))),
            tty: io::stderr().is_terminal(),
            stderr: true,
        }
    }

    pub fn is_tty(&self) -> bool {
        self.tty
    }
}

impl Write for StdStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let mut w = self.inner.borrow_mut();
        let n = w.write(buf)?;
        if self.tty {
            w.flush()?;
        }
        Ok(n)
    }
    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        let mut w = self.inner.borrow_mut();
        w.write_all(buf)?;
        if self.tty {
            w.flush()?;
        }
        Ok(())
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.borrow_mut().flush()
    }
}

/// Why a formatter could not be created.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormatterError {
    /// No built-in formatter matches. `suggestion` is DidYouMean's.
    NotFound {
        name: String,
        suggestion: Option<&'static str>,
    },
    /// The key matches more than one formatter.
    Ambiguous(String),
    /// An upstream formatter (or a custom formatter class, `Foo::Bar`)
    /// rubocop-native does not implement.
    NotImplemented(String),
    /// `-o FILE` could not be created.
    Io(String),
}

impl fmt::Display for FormatterError {
    /// Upstream's message (before the CLI colors it red).
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FormatterError::NotFound { name, suggestion } => {
                write!(f, "Formatter \"{name}\" not found.")?;
                if let Some(s) = suggestion {
                    write!(f, " Did you mean? \"{s}\"")?;
                }
                Ok(())
            }
            FormatterError::Ambiguous(name) => {
                write!(f, "Cannot determine formatter for \"{name}\"")
            }
            FormatterError::NotImplemented(name) => {
                write!(f, "Formatter \"{name}\" is not implemented")
            }
            FormatterError::Io(msg) => f.write_str(msg),
        }
    }
}

/// `FormatterSet::BUILTIN_FORMATTERS_FOR_KEYS`: the bracketed prefix is the
/// short key.
const BUILTIN: [(&str, &str); 18] = [
    ("[a]utogenconf", "autogenconf"),
    ("[c]lang", "clang"),
    ("[e]macs", "emacs"),
    ("[fi]les", "files"),
    ("[fu]ubar", "fuubar"),
    ("[g]ithub", "github"),
    ("[h]tml", "html"),
    ("[j]son", "json"),
    ("[ju]nit", "junit"),
    ("[m]arkdown", "markdown"),
    ("[o]ffenses", "offenses"),
    ("[pa]cman", "pacman"),
    ("[p]rogress", "progress"),
    ("[q]uiet", "quiet"),
    ("[sa]rif", "sarif"),
    ("[s]imple", "simple"),
    ("[t]ap", "tap"),
    ("[w]orst", "worst"),
];

/// The built-in formatter a `-f` key names (`FormatterSet#builtin_formatter_class`):
/// a short key in brackets (`p`, `pa`, `j`, `ju` ...) or the full name.
pub fn resolve_name(key: &str) -> Result<&'static str, FormatterError> {
    if key.starts_with(|c: char| c.is_ascii_uppercase()) || key.starts_with("::") {
        return Err(FormatterError::NotImplemented(key.to_string()));
    }
    let matches: Vec<&'static str> = BUILTIN
        .iter()
        .filter(|(k, name)| k.starts_with(&format!("[{key}]")) || key == *name)
        .map(|(_, name)| *name)
        .collect();
    match matches.as_slice() {
        [] => {
            let names: Vec<&'static str> = BUILTIN.iter().map(|(_, n)| *n).collect();
            Err(FormatterError::NotFound {
                name: key.to_string(),
                suggestion: did_you_mean(key, &names),
            })
        }
        [one] => Ok(one),
        _ => Err(FormatterError::Ambiguous(key.to_string())),
    }
}

/// Creates the formatter a `-f` key names, writing to `output`.
pub fn create(
    key: &str,
    output: Output,
    opts: &FormatterOptions,
) -> Result<Box<dyn Formatter>, FormatterError> {
    let name = resolve_name(key)?;
    let rainbow = Rainbow::for_output(opts.color, output.tty, opts.global_color);
    Ok(match name {
        "progress" => Box::new(text::TextFormatter::new(
            text::Style::Progress,
            output,
            rainbow,
            opts,
        )),
        "simple" => Box::new(text::TextFormatter::new(
            text::Style::Simple,
            output,
            rainbow,
            opts,
        )),
        "clang" => Box::new(text::TextFormatter::new(
            text::Style::Clang,
            output,
            rainbow,
            opts,
        )),
        "quiet" => Box::new(text::TextFormatter::new(
            text::Style::Quiet,
            output,
            rainbow,
            opts,
        )),
        "pacman" => Box::new(text::TextFormatter::new(
            text::Style::Pacman,
            output,
            rainbow,
            opts,
        )),
        "json" => Box::new(json::JsonFormatter::new(output, opts)),
        "emacs" => Box::new(others::EmacsFormatter::new(output)),
        "files" => Box::new(others::FileListFormatter::new(output)),
        "offenses" => Box::new(others::OffenseCountFormatter::new(output, opts)),
        "worst" => Box::new(others::WorstOffendersFormatter::new(output, opts)),
        "github" => Box::new(others::GitHubActionsFormatter::new(output, opts)),
        other => return Err(FormatterError::NotImplemented(other.to_string())),
    })
}

/// Several formatters fed the same events, as upstream's `FormatterSet`.
pub struct FormatterSet {
    formatters: Vec<Box<dyn Formatter>>,
    streams: Vec<StdStream>,
}

impl FormatterSet {
    pub fn new() -> FormatterSet {
        FormatterSet {
            formatters: Vec::new(),
            streams: Vec::new(),
        }
    }

    /// Builds the set from the `-f KEY [-o FILE]` pairs in command-line
    /// order (upstream: `@options[:formatters] || [['progress']]`, where a
    /// lone `-o` before any `-f` applies to the default formatter). A pair
    /// without a file writes to `stream` (stdout, or stderr with
    /// `--stderr`); a file's directory is created first (`mkdir_p`) and the
    /// file truncated.
    pub fn from_specs(
        specs: &[(String, Option<PathBuf>)],
        opts: &FormatterOptions,
        stream: StdStream,
    ) -> Result<FormatterSet, FormatterError> {
        let mut set = FormatterSet::new();
        let on_stream = specs.iter().filter(|(_, p)| p.is_none()).count();
        for (key, path) in specs {
            // Fail on an unknown key before creating its file.
            resolve_name(key)?;
            let output = match path {
                None => Output::new(
                    Box::new(stream.clone()),
                    stream.is_tty(),
                    on_stream == 1 && !stream.stderr,
                ),
                Some(p) => {
                    if let Some(dir) = p.parent().filter(|d| !d.as_os_str().is_empty()) {
                        std::fs::create_dir_all(dir)
                            .map_err(|e| FormatterError::Io(io_message(e, dir)))?;
                    }
                    let file = std::fs::File::create(p)
                        .map_err(|e| FormatterError::Io(io_message(e, p)))?;
                    Output::new(Box::new(io::BufWriter::new(file)), false, true)
                }
            };
            set.add(create(key, output, opts)?);
        }
        if on_stream > 0 {
            set.streams.push(stream);
        }
        Ok(set)
    }

    pub fn add(&mut self, formatter: Box<dyn Formatter>) {
        self.formatters.push(formatter);
    }

    pub fn is_empty(&self) -> bool {
        self.formatters.is_empty()
    }

    /// Flushes every output (upstream closes `-o` files at exit).
    pub fn close(&mut self) -> io::Result<()> {
        // Dropping the formatters flushes their BufWriters on files.
        self.formatters.clear();
        for s in &mut self.streams {
            s.flush()?;
        }
        Ok(())
    }
}

impl Default for FormatterSet {
    fn default() -> Self {
        FormatterSet::new()
    }
}

fn io_message(e: io::Error, path: &Path) -> String {
    format!("{e} @ rb_sysopen - {}", path.display())
}

impl Formatter for FormatterSet {
    fn started(&mut self, target_files: &[PathBuf]) -> io::Result<()> {
        self.formatters
            .iter_mut()
            .try_for_each(|f| f.started(target_files))
    }
    fn file_started(&mut self, path: &Path) -> io::Result<()> {
        self.formatters
            .iter_mut()
            .try_for_each(|f| f.file_started(path))
    }
    fn file_problems(
        &mut self,
        path: &Path,
        errors: &[String],
        warnings: &[String],
    ) -> io::Result<()> {
        self.formatters
            .iter_mut()
            .try_for_each(|f| f.file_problems(path, errors, warnings))
    }
    fn file_finished(
        &mut self,
        path: &Path,
        source: &SourceFile,
        offenses: &[Offense],
    ) -> io::Result<()> {
        self.formatters
            .iter_mut()
            .try_for_each(|f| f.file_finished(path, source, offenses))
    }
    fn finished(&mut self, inspected_files: &[PathBuf]) -> io::Result<()> {
        self.formatters
            .iter_mut()
            .try_for_each(|f| f.finished(inspected_files))
    }
}

/// `TextUtil.pluralize`.
pub(crate) fn pluralize(n: usize, thing: &str, no_for_zero: bool) -> String {
    if n == 0 && no_for_zero {
        format!("no {thing}s")
    } else if n == 1 {
        format!("1 {thing}")
    } else {
        format!("{n} {thing}s")
    }
}

/// `DidYouMean::SpellChecker#correct(...).first`, as `NameSimilarity`
/// uses it.
fn did_you_mean(input: &str, dictionary: &[&'static str]) -> Option<&'static str> {
    let normalize = |s: &str| s.to_lowercase().replace('@', "");
    let input_n = normalize(input);
    let input_len = input_n.chars().count();
    let threshold = if input_len > 3 { 0.834 } else { 0.77 };
    let mut words: Vec<&'static str> = dictionary
        .iter()
        .copied()
        .filter(|w| *w != input)
        .filter(|w| jaro_winkler(&normalize(w), &input_n) >= threshold)
        .collect();
    words.sort_by(|a, b| {
        jaro_winkler(a, &input_n)
            .partial_cmp(&jaro_winkler(b, &input_n))
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    words.reverse();
    let max = (input_len as f64 * 0.25).ceil() as usize;
    if let Some(w) = words
        .iter()
        .find(|w| levenshtein(&normalize(w), &input_n) <= max)
    {
        return Some(w);
    }
    words.into_iter().find(|w| {
        let w = normalize(w);
        levenshtein(&w, &input_n) < input_len.min(w.chars().count())
    })
}

fn jaro(a: &str, b: &str) -> f64 {
    let (mut s1, mut s2): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    if s1.len() > s2.len() {
        std::mem::swap(&mut s1, &mut s2);
    }
    let (l1, l2) = (s1.len(), s2.len());
    let range = (l2 / 2).saturating_sub(1);
    let mut f1 = vec![false; l1];
    let mut f2 = vec![false; l2];
    let mut m = 0.0;
    for i in 0..l1 {
        let last = i + range;
        let mut j = i.saturating_sub(range);
        while j <= last && j < l2 {
            if !f2[j] && s1[i] == s2[j] {
                f2[j] = true;
                f1[i] = true;
                m += 1.0;
                break;
            }
            j += 1;
        }
    }
    let mut t = 0.0;
    let mut k = 0;
    for i in 0..l1 {
        if f1[i] {
            let mut j = k;
            let mut index = k;
            while j < l2 {
                index = j;
                if f2[j] {
                    k = j + 1;
                    break;
                }
                j += 1;
            }
            if s1[i] != s2[index] {
                t += 1.0;
            }
        }
    }
    let t = (t / 2.0_f64).floor();
    if m == 0.0 {
        0.0
    } else {
        (m / l1 as f64 + m / l2 as f64 + (m - t) / m) / 3.0
    }
}

fn jaro_winkler(a: &str, b: &str) -> f64 {
    let d = jaro(a, b);
    if d <= 0.7 {
        return d;
    }
    let b: Vec<char> = b.chars().collect();
    let mut prefix = 0;
    for (i, c) in a.chars().enumerate() {
        if b.get(i) == Some(&c) && i < 4 {
            prefix += 1;
        } else {
            break;
        }
    }
    d + prefix as f64 * 0.1 * (1.0 - d)
}

fn levenshtein(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    if a.is_empty() {
        return b.len();
    }
    if b.is_empty() {
        return a.len();
    }
    let mut d: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.iter().enumerate() {
        let mut prev = d[0];
        d[0] = i + 1;
        for j in 0..b.len() {
            let cur = d[j + 1];
            let cost = usize::from(*ca != b[j]);
            d[j + 1] = (d[j + 1] + 1).min(d[j] + 1).min(prev + cost);
            prev = cur;
        }
    }
    d[b.len()]
}

#[cfg(test)]
mod tests;
