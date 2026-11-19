//! The `rubocop` command line: option parsing as RuboCop 1.92.3 does it.
//!
//! Upstream runs two passes over `ARGV` before inspecting anything:
//!
//! 1. `RuboCop::Server::CLI` ([`server`]) removes the exact spellings of the
//!    server flags and may end the process (`--start-server`, errors).
//! 2. `RuboCop::Options#parse` ([`options`]) prepends the words of the
//!    `.rubocop` file in the working directory and of `$RUBOCOP_OPTS`, runs
//!    OptionParser ([`optparse`]) and `OptionsValidator`.
//!
//! [`parse`] does both and returns either the typed [`Options`] or a
//! [`CliExit`]: what upstream prints and its exit status, for `--help`,
//! parse errors and validator errors. It does not read stdin for `--stdin`
//! and does not run the exiting commands (`-v`, `-V`, `--show-cops`, ...),
//! which upstream only reaches after loading the configuration; see
//! [`Options::exiting_command`], [`version`] and [`status`].
//!
//! Known divergences from upstream:
//! - Errors upstream only reports with a Ruby backtrace (an unmatched quote
//!   in `RUBOCOP_OPTS`/`.rubocop`) print the message without the backtrace.
//! - `--plugin`/`--require` are recorded, not loaded, so their load errors
//!   and warnings come later (from the bridge).
//! - Arguments that are not valid UTF-8 are matched lossily; positional
//!   paths and path values keep their original bytes.
//!
//! # Flags the runner has to honour, by milestone
//!
//! Milestone 1 (inspection and output): paths, `--stdin` (read stdin,
//! report under the path), `-c`, `--force-default-config`,
//! `--ignore-parent-exclusion`, `--force-exclusion`,
//! `--only-recognized-file-types`, `--ignore-unrecognized-cops`, `--only`,
//! `--except`, `-l`, `--safe`, `--only-guide-cops`, `--disable-pending-cops`,
//! `--enable-pending-cops`, `--disable-all-cops`, `--enable-all-cops`,
//! `--[no-]preview`, `--ignore-disable-comments`, `--display-suppressed`,
//! `-f`/`-o` (and `output_path`), `-D`, `-E`, `-S`, `--stderr`,
//! `--display-time`, `--display-only-failed`,
//! `--display-only-fail-level-offenses`, `--display-only-correctable`,
//! `--display-only-safe-correctable`, `--max-offenses-per-cop`,
//! `--fail-level`, `-F`, `-P`/`--no-parallel` (worker count; also
//! `parallel_by_default`), `--[no-]color`, `-d`, `-L`, `-v`, `-V`,
//! `--changed`, `--editor-mode`, `--raise-cop-error`, `--init`,
//! `--show-cops`, `--show-docs-url`, `--explain`, `--list-enabled-cops-for`,
//! `--plugin`, `-r` (forwarded to the bridge), `warnings`.
//!
//! Milestone 2 (autocorrect): `-a`, `-A`, `-x`, the deprecated spellings
//! (already folded into `autocorrect`/`safe_autocorrect`/`autocorrect_all`),
//! `--disable-uncorrectable`, `--diff`, `--stdin` with autocorrect (prints
//! `====================` and the corrected source).
//!
//! Later: result cache (`-C`, `--cache-root`); server (`server`,
//! `--[no-]server`, `--start-server`, `--stop-server`, `--restart-server`,
//! `--server-status`, `--no-detach`); config generation
//! (`--auto-gen-config`, `--regenerate-todo`, `--exclude-limit`,
//! `--no-exclude-limit`, `--[no-]offense-counts`,
//! `--[no-]auto-gen-only-exclude`, `--[no-]auto-gen-timestamp`,
//! `--[no-]auto-gen-enforced-style`, `--report-unused-todo-entries`);
//! `--lsp`; `--mcp`; `--profile`, `--memory`.

// The runner that consumes this module is integrated separately.
#![allow(dead_code, unused_imports)]

pub mod options;
pub mod optparse;
mod rainbow;
pub mod server;
mod shellwords;
mod spell;
pub mod status;
mod table;
pub mod version;

#[cfg(all(test, unix))]
mod raw_arg_tests {
    use super::*;
    use std::os::unix::ffi::{OsStrExt, OsStringExt};

    #[test]
    fn distinct_invalid_arguments_stay_distinct() {
        let a = OsString::from_vec(b"a\xff.rb".to_vec());
        let b = OsString::from_vec(b"a\xfe.rb".to_vec());
        let (ta, tb) = (arg_text(&a), arg_text(&b));
        assert_ne!(ta, tb);
        assert_eq!(arg_path(&ta).as_os_str().as_bytes(), a.as_bytes());
        assert_eq!(arg_path(&tb).as_os_str().as_bytes(), b.as_bytes());
    }
}

#[cfg(test)]
mod difftest;

use std::collections::HashMap;
use std::ffi::OsString;
use std::io::IsTerminal;
use std::path::PathBuf;

pub use options::{ExitingCommand, FailLevel, FormatterSpec, Options};
pub use server::{ServerArgs, ServerCommand};

/// The process ends here: print `stdout` and `stderr`, exit with `status`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CliExit {
    pub stdout: String,
    pub stderr: String,
    pub status: i32,
}

/// What parsing reads from the process besides the arguments.
#[derive(Clone, Debug)]
pub struct ParseEnv {
    /// `$RUBOCOP_OPTS`.
    pub rubocop_opts: Option<String>,
    /// The working directory (`.rubocop`, `.rubocop_todo.yml` and
    /// `--changed PATH` are relative to it).
    pub cwd: PathBuf,
    /// `$POSIXLY_CORRECT` is set: options end at the first non-option.
    pub posixly_correct: bool,
    /// Rainbow's global default: stdout and stderr are terminals and
    /// `$TERM` is not `dumb`, or `$CLICOLOR_FORCE` is `1`.
    pub color: bool,
}

impl ParseEnv {
    pub fn from_process() -> ParseEnv {
        let tty = std::io::stdout().is_terminal() && std::io::stderr().is_terminal();
        let dumb = std::env::var_os("TERM").is_some_and(|t| t == "dumb");
        let force = std::env::var_os("CLICOLOR_FORCE").is_some_and(|v| v == "1");
        ParseEnv {
            rubocop_opts: std::env::var_os("RUBOCOP_OPTS")
                .map(|v| v.to_string_lossy().into_owned()),
            cwd: std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            posixly_correct: std::env::var_os("POSIXLY_CORRECT").is_some(),
            color: (tty && !dumb) || force,
        }
    }
}

/// Default arguments: `ArgumentsFile` and `ArgumentsEnv`.
pub(crate) mod default_args {
    use super::{ParseEnv, shellwords};

    /// `ArgumentsEnv.read_as_arguments`.
    pub fn from_env(env: &ParseEnv) -> Result<Vec<String>, String> {
        match env.rubocop_opts.as_deref() {
            None | Some("") => Ok(vec![]),
            Some(s) => shellwords::split(s),
        }
    }

    /// `ArgumentsFile.read_as_arguments`: `.rubocop` in the working
    /// directory (not the project root, not home), if it is not a directory.
    pub fn from_file(env: &ParseEnv) -> Result<Vec<String>, String> {
        let path = env.cwd.join(".rubocop");
        if !path.exists() || path.is_dir() {
            return Ok(vec![]);
        }
        let bytes = std::fs::read(&path).map_err(|e| e.to_string())?;
        shellwords::split(&String::from_utf8_lossy(&bytes))
    }
}

/// First of the 256 private-use characters that stand for the bytes of an
/// argument that are not valid UTF-8.
const RAW_BYTE_BASE: u32 = 0xF700;

/// An argument as text: valid UTF-8 as is, each invalid byte as
/// `RAW_BYTE_BASE + byte`. Lossless on Unix, unlike `to_string_lossy`.
fn arg_text(a: &std::ffi::OsStr) -> String {
    if let Some(s) = a.to_str() {
        return s.to_owned();
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let mut out = String::new();
        for chunk in a.as_bytes().utf8_chunks() {
            out.push_str(chunk.valid());
            for &b in chunk.invalid() {
                out.push(char::from_u32(RAW_BYTE_BASE + b as u32).unwrap());
            }
        }
        out
    }
    #[cfg(not(unix))]
    {
        a.to_string_lossy().into_owned()
    }
}

/// The path an `arg_text` spelling (or a substring of one) stands for.
fn arg_path(s: &str) -> PathBuf {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        let mut bytes = Vec::with_capacity(s.len());
        for c in s.chars() {
            match c as u32 {
                n @ RAW_BYTE_BASE..=0xF7FF => bytes.push((n - RAW_BYTE_BASE) as u8),
                _ => bytes.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes()),
            }
        }
        PathBuf::from(OsString::from_vec(bytes))
    }
    #[cfg(not(unix))]
    {
        PathBuf::from(s)
    }
}

/// Parses the command line (without the program name) with the process's
/// environment.
pub fn parse(args: &[OsString]) -> Result<Options, CliExit> {
    parse_with(args, &ParseEnv::from_process())
}

/// [`parse`] with an explicit environment.
pub fn parse_with(args: &[OsString], env: &ParseEnv) -> Result<Options, CliExit> {
    // Text for matching; original bytes for paths. Invalid UTF-8 bytes are
    // spelled as private-use characters (see `arg_text`), so distinct
    // arguments stay distinct and their bytes can be recovered.
    let mut originals: HashMap<String, OsString> = HashMap::new();
    let mut argv: Vec<String> = Vec::with_capacity(args.len());
    for a in args {
        let s = arg_text(a);
        if a.to_str().is_none() {
            originals.entry(s.clone()).or_insert_with(|| a.clone());
        }
        argv.push(s);
    }
    let any_invalid = !originals.is_empty();
    let to_path = |s: &str| match originals.get(s) {
        Some(o) => PathBuf::from(o),
        None if any_invalid => arg_path(s),
        None => PathBuf::from(s),
    };

    let server = server::preprocess(&mut argv, env)?;
    if server.command.is_some_and(ServerCommand::exits) {
        return Ok(Options {
            server,
            ..Options::default()
        });
    }

    let no_color_in_argv = argv.iter().any(|a| a == "--no-color");
    let mut ctx = options::Ctx {
        env,
        opts_color: env.color && !no_color_in_argv,
        side: options::Side::default(),
    };
    match options::parse_raw(&mut ctx, argv, 0) {
        Ok((raw, rest)) => Ok(options::to_options(raw, rest, ctx.side, server, &to_path)),
        Err(mut exit) => {
            exit.stderr.insert_str(0, &ctx.side.stderr);
            Err(exit)
        }
    }
}

/// `Rainbow(s).red` when `enabled`.
pub fn paint_red(enabled: bool, s: &str) -> String {
    rainbow::paint(enabled, s, rainbow::Sgr::Red)
}

/// `Rainbow(s).yellow` when `enabled`.
pub fn paint_yellow(enabled: bool, s: &str) -> String {
    rainbow::paint(enabled, s, rainbow::Sgr::Yellow)
}

/// The `--help` text (as `rubocop --help` prints it on stdout).
pub fn help_text(color: bool) -> String {
    options::build_parser(color).help()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::offense::Severity;

    fn env() -> ParseEnv {
        ParseEnv {
            rubocop_opts: None,
            // No `.rubocop` or `.rubocop_todo.yml` here.
            cwd: PathBuf::from("/nonexistent-rubocop-native-cwd"),
            posixly_correct: false,
            color: false,
        }
    }

    fn p(args: &[&str]) -> Options {
        let args: Vec<OsString> = args.iter().map(OsString::from).collect();
        parse_with(&args, &env()).unwrap_or_else(|e| panic!("{args:?}: {e:?}"))
    }

    #[test]
    fn formatters_and_outputs() {
        let o = p(&["-fj", "-o", "out.json", "--format", "p", "a.rb"]);
        assert_eq!(
            o.formatters.unwrap(),
            vec![
                FormatterSpec {
                    key: "j".into(),
                    output: Some("out.json".into())
                },
                FormatterSpec {
                    key: "p".into(),
                    output: None
                },
            ]
        );
        assert_eq!(o.format.as_deref(), Some("p"));
        assert_eq!(o.paths, vec![PathBuf::from("a.rb")]);
        let o = p(&["-o", "x.txt"]);
        assert_eq!(o.output_path, Some("x.txt".into()));
        assert!(o.formatters.is_none());
        // Upstream quirk: `=` is part of a short option's attached value.
        assert_eq!(p(&["-f=j"]).format.as_deref(), Some("=j"));
    }

    #[test]
    fn cop_selection() {
        let o = p(&["--only", "A,B", "-l"]);
        assert_eq!(o.only.unwrap(), vec!["Lint/Syntax", "A", "B", "Lint"]);
        let o = p(&["-x"]);
        assert_eq!(o.only.unwrap(), vec!["Layout"]);
        assert!(o.autocorrect && o.fix_layout && !o.safe_autocorrect);
        let o = p(&["--except=Style,,Layout,"]);
        assert_eq!(o.except.unwrap(), vec!["Style", "", "Layout"]);
        assert_eq!(p(&["--show-cops"]).show_cops, Some(vec![]));
        assert_eq!(
            p(&["--show-cops", "A,B"]).show_cops,
            Some(vec!["A".into(), "B".into()])
        );
    }

    #[test]
    fn autocorrect_modes() {
        let o = p(&["--diff"]);
        assert!(o.diff && o.autocorrect && o.safe_autocorrect && !o.autocorrect_all);
        let o = p(&["-A", "--diff"]);
        assert!(o.autocorrect && o.autocorrect_all && !o.safe_autocorrect);
        let o = p(&["--auto-correct"]);
        assert!(o.autocorrect && o.safe_autocorrect);
        assert_eq!(
            o.warnings,
            "--auto-correct is deprecated; use --autocorrect instead.\n"
        );
        assert!(o.keys.contains(&"autocorrect") && !o.keys.contains(&"auto_correct"));
    }

    #[test]
    fn values_and_paths() {
        let o = p(&["--fail-level", "W", "--stdin", "foo.rb"]);
        assert_eq!(o.fail_level, Some(FailLevel::Severity(Severity::Warning)));
        assert_eq!(o.stdin, Some("foo.rb".into()));
        assert_eq!(o.paths, vec![PathBuf::from("foo.rb")]);
        assert_eq!(
            p(&["--fail-level=a"]).fail_level,
            Some(FailLevel::Autocorrect)
        );
        let o = p(&["a", "--", "-b", "--lint"]);
        assert_eq!(
            o.paths,
            vec![PathBuf::from("a"), "-b".into(), "--lint".into()]
        );
        assert!(!o.lint);
        let o = p(&["--no-color", "-P", "--no-display-cop-names", "--preview"]);
        assert_eq!(o.color, Some(false));
        assert_eq!(o.parallel, Some(true));
        assert_eq!(o.display_cop_names, Some(false));
        assert_eq!(o.preview, Some(true));
        let o = p(&[
            "--auto-gen-config",
            "--no-exclude-limit",
            "--exclude-limit",
            "7",
        ]);
        assert!(o.no_exclude_limit && o.auto_gen_config);
        assert_eq!(o.exclude_limit.as_deref(), Some("7"));
        assert_eq!(
            p(&["--max-offenses-per-cop", "12"]).max_offenses_per_cop,
            Some(12)
        );
        assert_eq!(p(&["--changed"]).changed.as_deref(), Some("HEAD"));
        let o = p(&["--plugin", "a", "-r", "b", "--plugin=c"]);
        assert_eq!(o.plugins, vec!["a", "c"]);
        assert_eq!(o.requires, vec!["b"]);
        assert_eq!(p(&["--profile"]).cache, Some(false));
    }

    #[test]
    fn parallel_by_default() {
        let mut o = p(&["--format", "json", "-a", "--only", "Foo"]);
        assert!(o.parallel_by_default(None));
        assert_eq!(o.parallel, Some(true));
        let mut o = p(&["-o", "x.txt"]);
        assert!(!o.parallel_by_default(None));
        let mut o = p(&[]);
        assert!(!o.parallel_by_default(Some(false)));
        assert!(o.validate_vs_config(false, false).is_ok());
        let o = p(&["-P"]);
        assert_eq!(o.validate_vs_config(false, false).unwrap_err().status, 2);
    }

    #[test]
    fn server_prepass() {
        let o = p(&["--start-server", "--foo"]);
        assert_eq!(o.server.command, Some(ServerCommand::StartServer));
        assert!(o.server.detach);
        let o = p(&["--server", "--no-detach", "a.rb"]);
        assert_eq!(o.server.command, Some(ServerCommand::Server));
        assert!(!o.server.detach);
        assert_eq!(o.paths, vec![PathBuf::from("a.rb")]);
        // Abbreviations are not the server pre-pass's business.
        assert_eq!(p(&["--serv"]).server_flag, Some(true));
        let mut e = env();
        e.rubocop_opts = Some("--server".into());
        let o = parse_with(&[], &e).unwrap();
        assert_eq!(o.server.command, Some(ServerCommand::Server));
        assert_eq!(o.server_flag, Some(true));
    }

    #[test]
    fn regenerate_todo_merges_recorded_command() {
        let dir =
            std::env::temp_dir().join(format!("rubocop-native-cli-regen-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop_todo.yml"),
            "# generated by\n# `rubocop --auto-gen-config --exclude-limit 5 --no-offense-counts`\n",
        )
        .unwrap();
        let mut e = env();
        e.cwd = dir.clone();
        let args: Vec<OsString> = ["--regenerate-todo", "--exclude-limit", "9"]
            .iter()
            .map(OsString::from)
            .collect();
        let o = parse_with(&args, &e).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        assert!(o.auto_gen_config && o.regenerate_todo);
        assert_eq!(o.offense_counts, Some(false));
        assert_eq!(o.exclude_limit.as_deref(), Some("9"));
        assert_eq!(
            &o.keys[..4],
            &[
                "auto_gen_config",
                "exclude_limit",
                "offense_counts",
                "regenerate_todo"
            ]
        );
    }

    #[cfg(unix)]
    #[test]
    fn non_utf8_paths_keep_their_bytes() {
        use std::os::unix::ffi::OsStringExt;
        let raw = OsString::from_vec(b"caf\xe9.rb".to_vec());
        let o = parse_with(&[raw.clone(), "-c".into(), raw.clone()], &env()).unwrap();
        assert_eq!(o.paths, vec![PathBuf::from(raw.clone())]);
        assert_eq!(o.config, Some(PathBuf::from(raw)));
    }

    #[test]
    fn help_is_stable() {
        let h = help_text(false);
        assert!(h.starts_with("Usage: rubocop [options] [file1, file2, ...]\n\nBasic Options:\n"));
        assert!(h.contains(
            "        --display-only-fail-level-offenses\n                                     Only output offense messages at\n"
        ));
        assert!(help_text(true).starts_with("\x1b[1mUsage"));
    }
}
