//! Target file discovery: a port of RuboCop 1.92.3's `TargetFinder`
//! (`Runner#find_target_files`), with the same results in the same order
//! as `rubocop -L`.

// The runner (integration) is the consumer of this API.
#![allow(dead_code)]

use crate::config::fnmatch::{self, FNM_DOTMATCH, FNM_EXTGLOB, FNM_PATHNAME};
use crate::config::pathutil::{self, Env};
use crate::config::value::hget;
use crate::config::{Config, ConfigError, ConfigStore, Value};
use crate::rstring::{
    cmp_unspelled, fs_path, is_path_raw_char, os_path, os_text, path_bytes, path_is_raw,
    sorted_names,
};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The `TargetFinder` options (`@options` upstream).
#[derive(Clone, Debug, Default)]
pub struct DiscoveryOptions {
    pub force_exclusion: bool,
    pub ignore_parent_exclusion: bool,
    /// `--only-recognized-file-types`: explicit paths must be Ruby files.
    pub only_recognized_file_types: bool,
    /// `--stdin`: every explicit path counts as a Ruby file.
    pub stdin: bool,
    /// `--fail-fast`: most recently modified files first.
    pub fail_fast: bool,
    pub debug: bool,
}

/// `TargetFinder#find(args, mode)`: the files a run inspects, as absolute
/// paths. No arguments means the working directory.
///
/// Paths are held as [`os_text`] spellings, so names that are not valid
/// UTF-8 are found and kept exactly (upstream inspects them); they go back
/// to the filesystem through [`fs_path`].
pub fn find_target_files(
    store: &ConfigStore,
    args: &[PathBuf],
    opts: &DiscoveryOptions,
) -> Result<Vec<PathBuf>, ConfigError> {
    Ok(find_targets(store, args, opts)?.0)
}

/// [`find_target_files`], and of those that are not valid UTF-8, the ones
/// upstream holds as binary strings (named on the command line, or found
/// below a binary base directory, outside a UTF-8 locale): the
/// `worst` formatter's `Pathname#relative_path_from` takes those, and
/// raises on the others.
pub fn find_targets(
    store: &ConfigStore,
    args: &[PathBuf],
    opts: &DiscoveryOptions,
) -> Result<(Vec<PathBuf>, std::collections::HashSet<PathBuf>), ConfigError> {
    let mut finder = Finder::new(store, opts);
    let files = finder.find(args)?;
    let mut binary = std::collections::HashSet::new();
    let files = files
        .iter()
        .map(|(f, bin)| {
            // See `Finder::explicit`.
            let p = finder
                .explicit
                .get(f)
                .cloned()
                .unwrap_or_else(|| os_path(f));
            if *bin && path_is_raw(f) {
                binary.insert(p.clone());
            }
            p
        })
        .collect();
    Ok((files, binary))
}

struct Finder<'a> {
    store: &'a ConfigStore,
    opts: &'a DiscoveryOptions,
    env: Env,
    all_cops_include: Option<Vec<String>>,
    interpreters: HashMap<String, Option<Arc<onig::Regex>>>,
    /// `TargetFinder` methods loaded plugins redefined, by the number of
    /// loaded plugins and features it was asked at.
    patched: Option<(usize, Vec<String>)>,
    /// What a plugin's `ruby_file?` said about a file.
    plugin_ruby: HashMap<String, bool>,
    /// Files named on the command line whose valid UTF-8 names hold
    /// U+F780..U+F7FF, by their expanded spelling: their real paths.
    explicit: HashMap<String, PathBuf>,
}

const DIR_FLAGS: u32 = FNM_DOTMATCH | FNM_PATHNAME | FNM_EXTGLOB;

impl<'a> Finder<'a> {
    fn new(store: &'a ConfigStore, opts: &'a DiscoveryOptions) -> Finder<'a> {
        let o = store.options();
        Finder {
            store,
            opts,
            env: Env {
                cwd: os_text(o.cwd.as_os_str()),
                home: o.home.as_ref().map(|h| os_text(h.as_os_str())),
            },
            all_cops_include: None,
            interpreters: HashMap::new(),
            patched: None,
            plugin_ruby: HashMap::new(),
            explicit: HashMap::new(),
        }
    }

    fn real(&self, path: &str) -> PathBuf {
        if pathutil::is_absolute(path) {
            os_path(path)
        } else {
            os_path(&self.env.cwd).join(os_path(path))
        }
    }

    /// The files, each with whether upstream holds its path as a binary
    /// string.
    fn find(&mut self, args: &[PathBuf]) -> Result<Vec<(String, bool)>, ConfigError> {
        let locale_utf8 = default_external() == External::Utf8;
        if args.is_empty() {
            let cwd = self.env.cwd.clone();
            // `PathUtil.pwd` (`Dir.pwd`) is binary outside a UTF-8 locale.
            let utf8 = locale_utf8;
            let files = self.target_files_in_dir(&cwd, utf8)?;
            return Ok(files.into_iter().map(|f| (f, !utf8)).collect());
        }
        let mut seen_args: Vec<String> = vec![];
        let mut files = vec![];
        for original in args {
            let arg = os_text(original.as_os_str());
            if seen_args.contains(&arg) {
                continue;
            }
            seen_args.push(arg.clone());
            if self.real(&arg).is_dir() {
                // `arg.chomp('/')` drops one trailing slash, so `/` becomes
                // `""`, which expands to the working directory (upstream quirk).
                let chomped = arg.strip_suffix('/').unwrap_or(&arg);
                let base = self.env.expand(chomped);
                // `ARGV` is binary outside a UTF-8 locale when not ASCII.
                let utf8 = locale_utf8 || path_bytes(&base).is_ascii();
                let found = self.target_files_in_dir(&base, utf8)?;
                files.extend(found.into_iter().map(|f| (f, !utf8)));
            } else {
                // A valid UTF-8 name is its own text, also where it holds
                // U+F780..U+F7FF and doesn't exist (a `--stdin` name), which
                // the filesystem can't tell from raw bytes.
                if original.to_str().is_some() && arg.chars().any(is_path_raw_char) {
                    let expanded = self.env.expand(&arg);
                    let cwd = format!("{}/", self.env.cwd);
                    let path = match expanded.strip_prefix(&cwd) {
                        Some(rest) if !pathutil::is_absolute(&arg) => {
                            fs_path(&self.env.cwd).join(rest)
                        }
                        _ => PathBuf::from(&expanded),
                    };
                    self.explicit.insert(expanded, path);
                }
                let found = self.process_explicit_path(&arg)?;
                files.extend(found.into_iter().map(|f| (f, !locale_utf8)));
            }
        }
        let mut out = Vec::with_capacity(files.len());
        let mut seen = std::collections::HashSet::new();
        for (f, binary) in files {
            let f = self.env.expand(&f);
            if seen.insert(f.clone()) {
                out.push((f, binary));
            }
        }
        Ok(out)
    }

    /// `TargetFinder#target_files_in_dir`. `utf8`: whether upstream holds
    /// `base_dir` as a UTF-8 string (else binary), which decides whether a
    /// directory below it that is not valid UTF-8 makes it raise.
    fn target_files_in_dir(
        &mut self,
        base_dir: &str,
        utf8: bool,
    ) -> Result<Vec<String>, ConfigError> {
        let all_files = self.find_files(base_dir, utf8)?;
        let config = self.store.for_path(&fs_path(base_dir))?;
        self.prefetch_plugin_ruby_files(&all_files)?;
        let mut target = vec![];
        if is_hidden_dir(base_dir) {
            for f in all_files {
                if self.ruby_file(&f)? {
                    target.push(f);
                }
            }
        } else {
            for f in all_files {
                if self.inspectable(&f, base_dir, &config)? {
                    target.push(f);
                }
            }
        }
        if self.opts.fail_fast {
            // Upstream sorts by -mtime with an unstable sort; ties keep
            // bytewise order here.
            target.sort_by(|a, b| cmp_unspelled(a, b));
            let mtime = |p: &String| {
                fs::metadata(fs_path(p))
                    .and_then(|m| m.modified())
                    .ok()
                    .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                    .map(|d| d.as_secs() as i64)
                    .unwrap_or(0)
            };
            target.sort_by_key(|p| std::cmp::Reverse(mtime(p)));
        } else {
            target.sort_by(|a, b| cmp_unspelled(a, b));
        }
        Ok(target)
    }

    /// `TargetFinder#find_files`: every file under the wanted directories
    /// (the result is sorted by the caller, so the order here is free).
    fn find_files(&mut self, base_dir: &str, utf8: bool) -> Result<Vec<String>, ConfigError> {
        let exclude = self.combined_exclude_glob_patterns(base_dir)?;
        let mut dirs = vec![];
        // What `Dir.glob` finds is binary below a binary base directory,
        // else UTF-8.
        wanted_dirs(base_dir, true, utf8, &exclude, &mut dirs)?;
        let mut files = vec![];
        for dir in dirs {
            for name in entries(&dir) {
                let path = pathutil::join(&dir, &name);
                if fs::metadata(fs_path(&path)).is_ok_and(|m| m.is_file()) {
                    files.push(path);
                }
            }
        }
        Ok(files)
    }

    /// `TargetFinder#combined_exclude_glob_patterns`.
    fn combined_exclude_glob_patterns(&self, base_dir: &str) -> Result<String, ConfigError> {
        let config = self.store.for_path(&fs_path(base_dir))?;
        let prefix = format!("{base_dir}/");
        let patterns: Vec<String> = hget(config.for_all_cops(), "Exclude")
            .map(Value::to_array)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|p| match p {
                Value::Str(s) if s.ends_with("/**/*") => Some(s.replacen(&prefix, "", 1)),
                _ => None,
            })
            .collect();
        Ok(format!("{base_dir}/{{{}}}", patterns.join(",")))
    }

    /// `TargetFinder#to_inspect?`.
    fn inspectable(
        &mut self,
        file: &str,
        base_dir: &str,
        config: &Config,
    ) -> Result<bool, ConfigError> {
        if config.file_to_exclude(&fs_path(file)) {
            return Ok(false);
        }
        if !hidden_file_in_dir(file, base_dir) && self.ruby_file(file)? {
            return Ok(true);
        }
        Ok(config.file_to_include(&fs_path(file)))
    }

    /// `TargetFinder#process_explicit_path`.
    fn process_explicit_path(&mut self, path: &str) -> Result<Vec<String>, ConfigError> {
        let mut files = if path.contains('*') {
            fnmatch::glob_from(&self.env.cwd, path, 0)
        } else {
            vec![path.to_string()]
        };
        if self.opts.only_recognized_file_types || self.opts.force_exclusion {
            self.prefetch_plugin_ruby_files(&files)?;
            let mut kept = vec![];
            for f in files {
                if self.included_file(&f)? {
                    kept.push(f);
                }
            }
            files = kept;
        }
        files.retain(|f| !self.real(f).is_dir());
        if !self.opts.force_exclusion {
            return Ok(files);
        }
        // `without_excluded`: the working directory's configuration, or each
        // file's own with --ignore-parent-exclusion.
        let mut kept = vec![];
        for f in files {
            let config = if self.opts.ignore_parent_exclusion {
                self.store.for_path(&fs_path(&f))?
            } else {
                self.store.for_path(Path::new("."))?
            };
            if !config.file_to_exclude(&fs_path(&self.env.expand(&f))) {
                kept.push(f);
            }
        }
        Ok(kept)
    }

    fn included_file(&mut self, file: &str) -> Result<bool, ConfigError> {
        if self.ruby_file(file)? {
            return Ok(true);
        }
        Ok(self
            .store
            .for_pwd()?
            .file_to_include(&fs_path(&self.env.expand(file))))
    }

    /// `TargetFinder#ruby_file?`.
    fn ruby_file(&mut self, file: &str) -> Result<bool, ConfigError> {
        if self.opts.stdin {
            return Ok(true);
        }
        let ext = pathutil::extname(file);
        let base = pathutil::basename(file);
        let include = self.all_cops_include()?;
        // `ruby_extensions`: `**/*.ext` patterns, minus the `**/*`.
        if include
            .iter()
            .any(|p| p.starts_with("**/*.") && p.replacen("**/*", "", 1) == ext)
        {
            return Ok(true);
        }
        // `ruby_filenames`: the other patterns, minus their first `**/`.
        if include
            .iter()
            .any(|p| !p.starts_with("**/*.") && p.replacen("**/", "", 1) == base)
        {
            return Ok(true);
        }
        if self.ruby_executable(file, &ext)? {
            return Ok(true);
        }
        self.plugin_ruby_file(file)
    }

    /// Whether a loaded plugin redefined `TargetFinder#name` (only possible
    /// once Ruby runs).
    fn patched(&mut self, name: &str) -> Result<bool, ConfigError> {
        if !self.store.started_ruby() {
            return Ok(false);
        }
        let count = self.store.loaded_extension_count();
        if self.patched.as_ref().is_none_or(|(n, _)| *n != count) {
            let resp = self
                .store
                .ruby_request(serde_json::json!({"op": "target_finder"}))?;
            let names = resp
                .get("patched")
                .and_then(|p| p.as_array())
                .map(|a| {
                    a.iter()
                        .filter_map(|v| v.as_str().map(str::to_string))
                        .collect()
                })
                .unwrap_or_default();
            self.patched = Some((count, names));
        }
        Ok(self
            .patched
            .as_ref()
            .is_some_and(|(_, names)| names.iter().any(|n| n == name)))
    }

    /// Asks a plugin's `ruby_file?` (e.g. rubocop-md's Markdown files)
    /// about many files in one request.
    fn prefetch_plugin_ruby_files(&mut self, files: &[String]) -> Result<(), ConfigError> {
        if !self.patched("ruby_file?")? {
            return Ok(());
        }
        let todo: Vec<&String> = files
            .iter()
            .filter(|f| !self.plugin_ruby.contains_key(*f))
            .collect();
        if todo.is_empty() {
            return Ok(());
        }
        let resp = self
            .store
            .ruby_request(serde_json::json!({"op": "plugin_ruby_files", "files": todo}))?;
        let answers = resp
            .get("ruby")
            .and_then(|r| r.as_array())
            .cloned()
            .unwrap_or_default();
        for (f, a) in todo.into_iter().zip(answers) {
            self.plugin_ruby
                .insert(f.clone(), a.as_bool().unwrap_or(false));
        }
        Ok(())
    }

    fn plugin_ruby_file(&mut self, file: &str) -> Result<bool, ConfigError> {
        if !self.patched("ruby_file?")? {
            return Ok(false);
        }
        if !self.plugin_ruby.contains_key(file) {
            self.prefetch_plugin_ruby_files(&[file.to_string()])?;
        }
        Ok(self.plugin_ruby.get(file).copied().unwrap_or(false))
    }

    fn all_cops_include(&mut self) -> Result<&Vec<String>, ConfigError> {
        if self.all_cops_include.is_none() {
            let config = self.store.for_pwd()?;
            let list = match hget(config.for_all_cops(), "Include") {
                Some(Value::Array(a)) => a.iter().map(Value::to_s).collect(),
                Some(other) => {
                    return Err(ConfigError::other(
                        "NoMethodError",
                        format!("undefined method `map' for {}", other.inspect()),
                    ));
                }
                None => {
                    return Err(ConfigError::other(
                        "NoMethodError",
                        "undefined method `map' for nil".to_string(),
                    ));
                }
            };
            self.all_cops_include = Some(list);
        }
        Ok(self.all_cops_include.as_ref().unwrap())
    }

    /// `TargetFinder#ruby_executable?`: no extension and a first line
    /// matching `#!.*(interpreters)`.
    fn ruby_executable(&mut self, file: &str, ext: &str) -> Result<bool, ConfigError> {
        if !ext.is_empty() {
            return Ok(false);
        }
        let real = self.real(file);
        let Ok(meta) = fs::metadata(&real) else {
            return Ok(false);
        };
        if meta.len() == 0 {
            return Ok(false);
        }
        let line = match read_first_line(&real) {
            Ok(l) => l,
            Err(e) => return Err(io_error(&e, file)),
        };
        let Some(line) = decode_line(&line) else {
            if self.opts.debug {
                self.store.ctx().warn(
                    crate::config::Color::None,
                    &format!(
                        "Unprocessable file {file}: ArgumentError, invalid byte sequence in {}",
                        default_external().name()
                    ),
                );
            }
            return Ok(false);
        };
        let re = self.interpreter_regex(file)?;
        Ok(re.is_some_and(|re| re.find(&line).is_some()))
    }

    fn interpreter_regex(&mut self, file: &str) -> Result<Option<Arc<onig::Regex>>, ConfigError> {
        let config = self.store.for_path(&fs_path(file))?;
        let interpreters: Vec<String> = hget(config.for_all_cops(), "RubyInterpreters")
            .map(Value::to_array)
            .unwrap_or_default()
            .iter()
            .map(Value::to_s)
            .collect();
        let source = format!("#!.*({})", interpreters.join("|"));
        if let Some(re) = self.interpreters.get(&source) {
            return Ok(re.clone());
        }
        let re = match crate::config::regex::compile(&source, 0) {
            Ok(re) => Some(Arc::new(re)),
            Err(e) => {
                return Err(ConfigError::other(
                    "RegexpError",
                    format!("{e}: /{source}/"),
                ));
            }
        };
        self.interpreters.insert(source, re.clone());
        Ok(re)
    }
}

/// `TargetFinder#wanted_dir_patterns`, as the directories it yields: the
/// base, then each subdirectory (hidden ones too) not excluded by the
/// combined `dir/**/*` patterns and not a symlink into an excluded place or
/// back into its parent, depth first.
fn wanted_dirs(
    base_dir: &str,
    top: bool,
    utf8: bool,
    exclude: &str,
    out: &mut Vec<String>,
) -> Result<(), ConfigError> {
    // Upstream escapes glob characters in each directory with `gsub`,
    // which raises on a path that is not valid UTF-8.
    if utf8 && path_is_raw(base_dir) {
        return Err(ConfigError::other(
            "ArgumentError",
            "invalid byte sequence in UTF-8",
        ));
    }
    out.push(base_dir.to_string());
    let mut subdirs = vec![];
    for name in entries(base_dir) {
        let dir = pathutil::join(base_dir, &name);
        if !fs::metadata(fs_path(&dir)).is_ok_and(|m| m.is_dir()) {
            continue;
        }
        let slashed = format!("{dir}/");
        if fnmatch::fnmatch(exclude, &slashed, DIR_FLAGS) {
            continue;
        }
        if symlink_excluded_or_infinite_loop(base_dir, top, &dir, exclude)? {
            continue;
        }
        subdirs.push(dir);
    }
    for dir in subdirs {
        wanted_dirs(&dir, false, utf8, exclude, out)?;
    }
    Ok(())
}

fn symlink_excluded_or_infinite_loop(
    base_dir: &str,
    top: bool,
    dir: &str,
    exclude: &str,
) -> Result<bool, ConfigError> {
    let dir_real = match fs::canonicalize(fs_path(dir)) {
        Ok(p) => os_text(p.as_os_str()),
        Err(e) => return Err(io_error(&e, dir)),
    };
    if !fs::symlink_metadata(fs_path(dir)).is_ok_and(|m| m.file_type().is_symlink()) {
        return Ok(false);
    }
    if fnmatch::fnmatch(exclude, &format!("{dir_real}/"), DIR_FLAGS) {
        return Ok(true);
    }
    // Upstream takes the realpath of the glob-escaped base directory (with
    // the trailing slash glob gave it below the top), which does not exist
    // when escaping changed it.
    let escaped = escape_glob(base_dir);
    if escaped != base_dir {
        let slash = if top { "" } else { "/" };
        return Err(ConfigError::other(
            "Errno::ENOENT",
            format!("No such file or directory @ rb_check_realpath_internal - {escaped}{slash}"),
        ));
    }
    let base_real = match fs::canonicalize(fs_path(base_dir)) {
        Ok(p) => os_text(p.as_os_str()),
        Err(e) => return Err(io_error(&e, base_dir)),
    };
    // A plain string prefix test, as upstream does.
    Ok(base_real.starts_with(&dir_real))
}

fn escape_glob(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if matches!(c, '\\' | '{' | '}' | '[' | ']' | '*' | '?') {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

/// A directory's entries ([`os_text`] spellings), sorted bytewise, without
/// `.` and `..`; nothing for a directory that cannot be read (as `Dir.glob`
/// skips it).
fn entries(dir: &str) -> Vec<String> {
    let Ok(rd) = fs::read_dir(fs_path(dir)) else {
        return vec![];
    };
    sorted_names(rd.filter_map(|e| e.ok()).map(|e| e.file_name()).collect())
}

/// `TargetFinder#hidden_dir?`.
fn is_hidden_dir(dir: &str) -> bool {
    let base = pathutil::basename(dir);
    base.starts_with('.') && base != "." && base != ".."
}

/// `TargetFinder#hidden_file_in_dir?`.
fn hidden_file_in_dir(file: &str, base_dir: &str) -> bool {
    let base = if base_dir.ends_with('/') {
        base_dir.to_string()
    } else {
        format!("{base_dir}/")
    };
    let relative = file.strip_prefix(&base).unwrap_or(file);
    relative.starts_with('.') || relative.contains("/.")
}

/// `File.open(file, &:readline)`: up to and including the first newline.
fn read_first_line(path: &Path) -> std::io::Result<Vec<u8>> {
    use std::io::{BufRead, BufReader};
    let mut reader = BufReader::new(fs::File::open(path)?);
    let mut line = vec![];
    reader.read_until(b'\n', &mut line)?;
    Ok(line)
}

/// Ruby's `Encoding.default_external`, from the locale.
#[derive(Clone, Copy, PartialEq, Eq)]
enum External {
    Utf8,
    Ascii,
    /// Some other (single-byte, assumed) charset: every byte sequence valid.
    Other,
}

impl External {
    fn name(self) -> &'static str {
        match self {
            External::Utf8 => "UTF-8",
            External::Ascii => "US-ASCII",
            External::Other => "ASCII-8BIT",
        }
    }
}

/// Whether Ruby's `Encoding.default_external` is UTF-8 (a UTF-8 locale).
pub(crate) fn locale_is_utf8() -> bool {
    default_external() == External::Utf8
}

fn default_external() -> External {
    static EXTERNAL: std::sync::OnceLock<External> = std::sync::OnceLock::new();
    *EXTERNAL.get_or_init(locale_external)
}

fn locale_external() -> External {
    let locale = ["LC_ALL", "LC_CTYPE", "LANG"]
        .iter()
        .filter_map(|k| std::env::var(k).ok())
        .find(|v| !v.is_empty())
        .unwrap_or_default();
    if locale.is_empty() || locale == "C" || locale == "POSIX" {
        return External::Ascii;
    }
    let lower = locale.to_ascii_lowercase();
    if lower.contains("utf-8") || lower.contains("utf8") {
        External::Utf8
    } else {
        External::Other
    }
}

/// The line as a string, or `None` where matching it would raise
/// "invalid byte sequence" in Ruby.
fn decode_line(line: &[u8]) -> Option<String> {
    match default_external() {
        External::Ascii if !line.is_ascii() => None,
        External::Utf8 => std::str::from_utf8(line).ok().map(str::to_string),
        _ => Some(String::from_utf8_lossy(line).into_owned()),
    }
}

/// A Ruby `SystemCallError` for an I/O failure upstream does not rescue.
fn io_error(e: &std::io::Error, path: &str) -> ConfigError {
    let class = match e.raw_os_error() {
        Some(2) => "Errno::ENOENT",
        Some(13) => "Errno::EACCES",
        Some(1) => "Errno::EPERM",
        Some(21) => "Errno::EISDIR",
        Some(40) => "Errno::ELOOP",
        _ => "SystemCallError",
    };
    let text = e.to_string();
    let text = text.split(" (os error").next().unwrap_or(&text).to_string();
    ConfigError::other(class, format!("{text} - {path}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hidden_paths() {
        assert!(hidden_file_in_dir("/r/.a/b.rb", "/r"));
        assert!(hidden_file_in_dir("/r/a/.b.rb", "/r/"));
        assert!(!hidden_file_in_dir("/r/a/b.rb", "/r"));
        assert!(is_hidden_dir("/r/.git"));
        assert!(!is_hidden_dir("/r/."));
    }

    /// Differential harness (run by hand, `--ignored`): lists the target
    /// files for `$RN_LIST_ROOT` (the working directory) and the arguments
    /// in `$RN_LIST_ARGS` (newline separated) into `$RN_LIST_OUT`, relative
    /// to the working directory as `rubocop -L` prints them. Options from
    /// `RN_FORCE_EXCLUSION`, `RN_IGNORE_PARENT_EXCLUSION`, `RN_ONLY_RECOGNIZED`.
    #[test]
    #[ignore]
    fn list_target_files() {
        let (Ok(root), Ok(out)) = (std::env::var("RN_LIST_ROOT"), std::env::var("RN_LIST_OUT"))
        else {
            eprintln!("set RN_LIST_ROOT and RN_LIST_OUT");
            return;
        };
        let args: Vec<PathBuf> = std::env::var("RN_LIST_ARGS")
            .unwrap_or_default()
            .lines()
            .filter(|l| !l.is_empty())
            .map(PathBuf::from)
            .collect();
        let flag = |k: &str| std::env::var(k).is_ok();
        let mut copts = crate::config::ConfigOptions::new(PathBuf::from(&root));
        copts.ignore_parent_exclusion = flag("RN_IGNORE_PARENT_EXCLUSION");
        let opts = DiscoveryOptions {
            force_exclusion: flag("RN_FORCE_EXCLUSION"),
            ignore_parent_exclusion: flag("RN_IGNORE_PARENT_EXCLUSION"),
            only_recognized_file_types: flag("RN_ONLY_RECOGNIZED"),
            ..DiscoveryOptions::default()
        };
        let t0 = std::time::Instant::now();
        let env = Env {
            cwd: root.clone(),
            home: None,
        };
        let text = match ConfigStore::new(copts).and_then(|s| find_target_files(&s, &args, &opts)) {
            Ok(files) => files
                .iter()
                .map(|f| env.relative_to_pwd(&f.to_string_lossy()) + "\n")
                .collect::<String>(),
            Err(e) => format!("ERROR {}\n", e.message),
        };
        std::fs::write(&out, text).unwrap();
        eprintln!("listed in {:?}", t0.elapsed());
    }

    fn list(fixture: &str, args: &[&str], opts: &DiscoveryOptions) -> Vec<String> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/config")
            .join(fixture);
        let mut copts = crate::config::ConfigOptions::new(root.clone());
        copts.home = None;
        let store = ConfigStore::new(copts).unwrap();
        let args: Vec<PathBuf> = args.iter().map(PathBuf::from).collect();
        let files = find_target_files(&store, &args, opts).unwrap();
        assert!(!store.started_ruby());
        let prefix = format!("{}/", root.display());
        files
            .iter()
            .map(|f| {
                f.to_string_lossy()
                    .strip_prefix(&prefix)
                    .unwrap()
                    .to_string()
            })
            .collect()
    }

    // Expected lists are `rubocop _1.92.3_ -L` in the fixture.
    #[test]
    fn lists_a_directory_like_upstream() {
        let files = list("globs", &[], &DiscoveryOptions::default());
        assert_eq!(
            files,
            [
                ".hidden/h.rb",
                "app/controllers/c.rb",
                "app/models/m.rb",
                "bin/tool",
                "config.ru",
                "keep/skip/k.rb",
                "other/skip/s.rb",
                "tasks/t.rake",
            ]
        );
    }

    #[test]
    fn lists_explicit_paths_like_upstream() {
        let args = [
            "bin/tool",
            "bin/shell",
            "README.md",
            "tasks/*",
            ".hidden",
            "other/skip/s.rb",
        ];
        let files = list("globs", &args, &DiscoveryOptions::default());
        assert_eq!(
            files,
            [
                "bin/tool",
                "bin/shell",
                "README.md",
                "tasks/t.rake",
                ".hidden/h.rb",
                "other/skip/s.rb",
            ]
        );
        let force = DiscoveryOptions {
            force_exclusion: true,
            ..DiscoveryOptions::default()
        };
        let args = [
            "bin/tool",
            "bin/shell",
            "README.md",
            "tasks/*",
            "vendor/v.rb",
            "other/skip/s.rb",
        ];
        assert_eq!(
            list("globs", &args, &force),
            ["bin/tool", "tasks/t.rake", "other/skip/s.rb"]
        );
    }

    #[test]
    fn escapes_glob_characters() {
        assert_eq!(escape_glob("/a/{b}[c]*?"), "/a/\\{b\\}\\[c\\]\\*\\?");
    }
}
