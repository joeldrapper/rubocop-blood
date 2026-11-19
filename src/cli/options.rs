//! `RuboCop::Options#parse` and `RuboCop::OptionsValidator`, producing the
//! typed [`Options`].
//!
//! Upstream keeps options in a Hash whose key order and key presence matter
//! (`@options.key?(:x)` in the validator, `@options.keys` for the
//! "Incompatible cli options" list and for `parallel_by_default!`). Parsing
//! therefore works on an ordered map ([`Raw`]) with upstream's semantics,
//! and converts to [`Options`] at the end.

use std::path::PathBuf;
use std::process::Command;

use super::optparse::{ErrKind, OptionParser, ParseError, Stop, Style, Value};
use super::rainbow::{Sgr, paint, warn_line};
use super::server::ServerArgs;
use super::table::{ENTRIES, Entry, FAIL_LEVELS, Kind, help_text};
use super::{CliExit, ParseEnv, default_args};
use crate::offense::Severity;

pub const E_STDIN_NO_PATH: &str = "-s/--stdin requires exactly one path, relative to the root of the project. RuboCop will use this path to determine which cops are enabled (via eg. Include/Exclude), and so that certain cops like Naming/FileName can be checked.";

/// `Options::EXITING_OPTIONS`.
const EXITING_OPTIONS: &[&str] = &[
    "version",
    "verbose_version",
    "show_cops",
    "list_enabled_cops_for",
    "show_docs_url",
    "explain",
    "lsp",
    "mcp",
];

/// `CLI::DEFAULT_PARALLEL_OPTIONS`.
const DEFAULT_PARALLEL_OPTIONS: &[&str] = &[
    "color",
    "config",
    "debug",
    "display_cop_names",
    "display_style_guide",
    "display_time",
    "display_only_fail_level_offenses",
    "display_only_failed",
    "editor_mode",
    "except",
    "extra_details",
    "fail_level",
    "fix_layout",
    "force_exclusion",
    "format",
    "formatters",
    "ignore_disable_comments",
    "lint",
    "max_offenses_per_cop",
    "only",
    "only_guide_cops",
    "out",
    "preview",
    "report_unused_todo_entries",
    "require",
    "safe",
    "autocorrect",
    "safe_autocorrect",
    "autocorrect_all",
];

/// `--fail-level`: a severity, or the `autocorrect` pseudo level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FailLevel {
    Severity(Severity),
    Autocorrect,
}

/// One `-f`/`--format`, with the `-o`/`--out` paths that followed it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatterSpec {
    /// As given: a builtin key or abbreviation (`p`, `progress`, `ju`) or a class name.
    pub key: String,
    /// The first `-o` after this `-f` (upstream ignores any further ones).
    pub output: Option<PathBuf>,
}

/// Every RuboCop 1.92.3 command-line option, typed.
///
/// `bool` fields are upstream's truthiness of `@options[:key]`; `Option`
/// fields are `None` when the key is absent. Each field names its flag.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Options {
    // Basic Options
    /// `-l`, `--lint`
    pub lint: bool,
    /// `-x`, `--fix-layout`
    pub fix_layout: bool,
    /// `--safe`
    pub safe: bool,
    /// `--except`: cop or department names as given (not yet qualified).
    pub except: Option<Vec<String>>,
    /// `--only` (with `Lint/Syntax` prepended, as upstream does), plus
    /// `Lint` from `-l` and `Layout` from `-x`.
    pub only: Option<Vec<String>>,
    /// `--only-guide-cops`
    pub only_guide_cops: bool,
    /// `-F`, `--fail-fast`
    pub fail_fast: bool,
    /// `--disable-pending-cops`
    pub disable_pending_cops: bool,
    /// `--enable-pending-cops`
    pub enable_pending_cops: bool,
    /// `--disable-all-cops`
    pub disable_all_cops: bool,
    /// `--enable-all-cops`
    pub enable_all_cops: bool,
    /// `--[no-]preview`
    pub preview: Option<bool>,
    /// `--ignore-disable-comments`
    pub ignore_disable_comments: bool,
    /// `--force-exclusion`
    pub force_exclusion: bool,
    /// `--only-recognized-file-types`
    pub only_recognized_file_types: bool,
    /// `--ignore-parent-exclusion`
    pub ignore_parent_exclusion: bool,
    /// `--ignore-unrecognized-cops`
    pub ignore_unrecognized_cops: bool,
    /// `--force-default-config`
    pub force_default_config: bool,
    /// `--changed [REVISION]`: the revision (`HEAD` by default). A path given
    /// as the argument has been moved to `paths`.
    pub changed: Option<String>,
    /// `-s`, `--stdin FILE`: the path to report. `paths` is `[this]`. The
    /// runner reads the source from standard input (upstream does so at the
    /// end of `Options#parse`, `$stdin.binmode.read`).
    pub stdin: Option<PathBuf>,
    /// `--editor-mode`
    pub editor_mode: bool,
    /// `-P`, `--[no-]parallel`. Already dropped (with a warning) when combined
    /// with `-F`, `--profile`, `--memory` or `--cache false`.
    pub parallel: Option<bool>,
    /// `--raise-cop-error`
    pub raise_cop_error: bool,
    /// `--fail-level SEVERITY`
    pub fail_level: Option<FailLevel>,
    // Caching
    /// `-C`, `--cache FLAG` (validated to be `true` or `false`; `--profile`
    /// sets it to false when not given).
    pub cache: Option<bool>,
    /// `--cache-root DIR`
    pub cache_root: Option<PathBuf>,
    // LSP / MCP
    /// `--lsp`
    pub lsp: bool,
    /// `--mcp`
    pub mcp: bool,
    // Server Options. Exact spellings on the command line are consumed by
    // the server pre-pass (see `server`); these fields only see
    // abbreviations and flags that came from `RUBOCOP_OPTS` / `.rubocop`.
    /// `--[no-]server`
    pub server_flag: Option<bool>,
    /// `--restart-server`
    pub restart_server: bool,
    /// `--start-server`
    pub start_server: bool,
    /// `--stop-server`
    pub stop_server: bool,
    /// `--server-status`
    pub server_status: bool,
    /// `--no-detach`
    pub no_detach: bool,
    /// What `RuboCop::Server::CLI` decided before option parsing.
    pub server: ServerArgs,
    // Output Options
    /// `-f`, `--format` with `-o`, `--out`. `None` when no `-f` was given:
    /// the runner applies the default (`AllCops: DefaultFormatter` or
    /// `progress`, `autogenconf` under `--auto-gen-config`) with `output_path`.
    pub formatters: Option<Vec<FormatterSpec>>,
    /// The last `-f` value as given (upstream's `@options[:format]`, which
    /// `--display-only-failed` and the integration-formatter checks read).
    pub format: Option<String>,
    /// The last `-o` value.
    pub out: Option<PathBuf>,
    /// `-o` given before any `-f`: the output of the default formatter.
    pub output_path: Option<PathBuf>,
    /// `-D`, `--[no-]display-cop-names`
    pub display_cop_names: Option<bool>,
    /// `-E`, `--extra-details`
    pub extra_details: bool,
    /// `-S`, `--display-style-guide`
    pub display_style_guide: bool,
    /// `--stderr`
    pub stderr: bool,
    /// `--display-time`
    pub display_time: bool,
    /// `--display-only-failed`
    pub display_only_failed: bool,
    /// `--display-only-fail-level-offenses`
    pub display_only_fail_level_offenses: bool,
    /// `--display-only-correctable`
    pub display_only_correctable: bool,
    /// `--display-only-safe-correctable`
    pub display_only_safe_correctable: bool,
    /// `--display-suppressed`
    pub display_suppressed: bool,
    /// `--max-offenses-per-cop COUNT`, as upstream's `max.to_i` reads it
    /// (validation only requires *some line* to be a positive integer).
    pub max_offenses_per_cop: Option<i64>,
    // Autocorrection
    /// Autocorrection is on (`-a`, `-A`, `-x`, the deprecated spellings, or
    /// implied by `--diff`).
    pub autocorrect: bool,
    /// `-a`, `--autocorrect` (and deprecated spellings, and `--diff`).
    pub safe_autocorrect: bool,
    /// `-A`, `--autocorrect-all`
    pub autocorrect_all: bool,
    /// `--disable-uncorrectable`
    pub disable_uncorrectable: bool,
    /// `--diff`
    pub diff: bool,
    // Config Generation
    /// `--auto-gen-config` (also set by `--regenerate-todo`)
    pub auto_gen_config: bool,
    /// `--regenerate-todo`. The options of the command recorded in
    /// `.rubocop_todo.yml` have been merged in already.
    pub regenerate_todo: bool,
    /// `--report-unused-todo-entries`
    pub report_unused_todo_entries: bool,
    /// `--exclude-limit COUNT` as given (validated: some line is all digits).
    pub exclude_limit: Option<String>,
    /// `--no-exclude-limit`
    pub no_exclude_limit: bool,
    /// `--[no-]offense-counts`
    pub offense_counts: Option<bool>,
    /// `--[no-]auto-gen-only-exclude`
    pub auto_gen_only_exclude: Option<bool>,
    /// `--[no-]auto-gen-timestamp`
    pub auto_gen_timestamp: Option<bool>,
    /// `--[no-]auto-gen-enforced-style`
    pub auto_gen_enforced_style: Option<bool>,
    // Additional Modes
    /// `-L`, `--list-target-files`
    pub list_target_files: bool,
    /// `--list-enabled-cops-for PATH`
    pub list_enabled_cops_for: Option<PathBuf>,
    /// `--show-cops [COP1,COP2,...]` (empty: all cops)
    pub show_cops: Option<Vec<String>>,
    /// `--show-docs-url [COP1,COP2,...]` (empty: the base URL)
    pub show_docs_url: Option<Vec<String>>,
    /// `--explain COP1,COP2,...`
    pub explain: Option<Vec<String>>,
    // General Options
    /// `--init`
    pub init: bool,
    /// `-c`, `--config FILE`
    pub config: Option<PathBuf>,
    /// `-d`, `--debug`
    pub debug: bool,
    /// Every `--plugin FILE`, in order (upstream loads each as it parses).
    pub plugins: Vec<String>,
    /// Every `-r`, `--require FILE`, in order (upstream requires each as it parses).
    pub requires: Vec<String>,
    /// `--[no-]color`
    pub color: Option<bool>,
    /// `-v`, `--version`
    pub version: bool,
    /// `-V`, `--verbose-version`
    pub verbose_version: bool,
    // Profiling Options
    /// `--profile`
    pub profile: bool,
    /// `--memory`
    pub memory: bool,

    /// The paths to inspect.
    pub paths: Vec<PathBuf>,
    /// Text upstream wrote to stderr while parsing (deprecation notices,
    /// "-P/--parallel is being ignored ..."). The runner prints it first.
    pub warnings: String,
    /// Upstream's option keys, in order (`@options.keys`).
    pub keys: Vec<&'static str>,
}

/// The CLI subcommand an option selects, in `CLI#run`'s order of checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitingCommand {
    Version,
    ShowCops,
    ListEnabledCopsFor,
    ShowDocsUrl,
    Explain,
    Lsp,
    Mcp,
}

impl Options {
    /// `handle_exiting_options`: the command to run instead of inspecting.
    /// (At most one: the validator rejects combinations.) Upstream runs it
    /// after loading the configuration for the working directory, so a
    /// broken config still fails `-v`.
    pub fn exiting_command(&self) -> Option<ExitingCommand> {
        if self.version || self.verbose_version {
            Some(ExitingCommand::Version)
        } else if self.show_cops.is_some() {
            Some(ExitingCommand::ShowCops)
        } else if self.list_enabled_cops_for.is_some() {
            Some(ExitingCommand::ListEnabledCopsFor)
        } else if self.show_docs_url.is_some() {
            Some(ExitingCommand::ShowDocsUrl)
        } else if self.explain.is_some() {
            Some(ExitingCommand::Explain)
        } else if self.lsp {
            Some(ExitingCommand::Lsp)
        } else if self.mcp {
            Some(ExitingCommand::Mcp)
        } else {
            None
        }
    }

    /// `CLI#validate_options_vs_config`: `-P` with `AllCops: UseCache: false`.
    pub fn validate_vs_config(&self, use_cache: bool, color: bool) -> Result<(), CliExit> {
        if self.parallel == Some(true) && !use_cache {
            return Err(CliExit::option_argument_error(
                "-P/--parallel uses caching to speed up execution, so combining with AllCops: UseCache: false is not allowed.",
                color,
            ));
        }
        Ok(())
    }

    /// `CLI#parallel_by_default!`: turns `parallel` on when every given
    /// option is in `DEFAULT_PARALLEL_OPTIONS` and `AllCops: UseCache` is
    /// not `false`. Returns whether it did (upstream then prints
    /// "Use parallel by default." under `--debug`).
    pub fn parallel_by_default(&mut self, use_cache: Option<bool>) -> bool {
        if self
            .keys
            .iter()
            .all(|k| DEFAULT_PARALLEL_OPTIONS.contains(k))
            && use_cache != Some(false)
        {
            self.parallel = Some(true);
            if !self.keys.contains(&"parallel") {
                self.keys.push("parallel");
            }
            true
        } else {
            false
        }
    }
}

// ---------------------------------------------------------------------------
// Upstream's options Hash.

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum V {
    Bool(bool),
    Str(String),
    List(Vec<String>),
    Formatters(Vec<Vec<String>>),
    Sym(&'static str),
    Nil,
}

impl V {
    fn truthy(&self) -> bool {
        !matches!(self, V::Bool(false) | V::Nil)
    }
}

impl From<Value> for V {
    fn from(v: Value) -> V {
        match v {
            Value::True => V::Bool(true),
            Value::False => V::Bool(false),
            Value::Nil => V::Nil,
            Value::Str(s) => V::Str(s),
            Value::Sym(s) => V::Sym(s),
        }
    }
}

/// An insertion-ordered Hash with Symbol keys.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Raw(Vec<(&'static str, V)>);

impl Raw {
    fn get(&self, k: &str) -> Option<&V> {
        self.0.iter().find(|(key, _)| *key == k).map(|(_, v)| v)
    }
    fn get_mut(&mut self, k: &str) -> Option<&mut V> {
        self.0.iter_mut().find(|(key, _)| *key == k).map(|(_, v)| v)
    }
    fn has(&self, k: &str) -> bool {
        self.get(k).is_some()
    }
    fn truthy(&self, k: &str) -> bool {
        self.get(k).is_some_and(V::truthy)
    }
    fn set(&mut self, k: &'static str, v: V) {
        match self.get_mut(k) {
            Some(slot) => *slot = v,
            None => self.0.push((k, v)),
        }
    }
    fn delete(&mut self, k: &str) -> Option<V> {
        let i = self.0.iter().position(|(key, _)| *key == k)?;
        Some(self.0.remove(i).1)
    }
    fn str(&self, k: &str) -> Option<&str> {
        match self.get(k) {
            Some(V::Str(s)) => Some(s),
            _ => None,
        }
    }
    /// `self.merge(other)`.
    fn merge(mut self, other: Raw) -> Raw {
        for (k, v) in other.0 {
            self.set(k, v);
        }
        self
    }
}

// ---------------------------------------------------------------------------
// Parsing.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Act {
    Help,
    CompletionBash,
    CompletionZsh,
    OfficiousVersion,
    Terminate,
    Opt(usize),
}

/// Errors an option's block can raise.
pub(crate) enum ActErr {
    /// `OptionArgumentError`: printed in red, exit 2.
    Arg(String),
    /// Something that ends the process right away (`--help`, completion).
    Exit(CliExit),
}

/// `define_options`. `color` is the Options instance's Rainbow (off when
/// `ARGV` includes `--no-color`), which colors the banner and headings.
pub(crate) fn build_parser(color: bool) -> OptionParser<Act> {
    let banner = paint(
        color,
        "Usage: rubocop [options] [file1, file2, ...]",
        Sgr::Bright,
    );
    let mut p = OptionParser::new(banner);
    p.officious("help", Style::NoArg, Act::Help);
    p.officious("*-completion-bash", Style::Required, Act::CompletionBash);
    p.officious("*-completion-zsh", Style::Optional, Act::CompletionZsh);
    p.officious("version", Style::Optional, Act::OfficiousVersion);
    p.default_terminator(Act::Terminate);
    for (i, e) in ENTRIES.iter().enumerate() {
        match e {
            Entry::Section(h) => {
                p.separator(&format!("\n{}:\n", paint(color, h, Sgr::Bright)));
            }
            Entry::Opt(d) => {
                let kw = (d.kind == Kind::FailLevel).then_some(FAIL_LEVELS);
                p.on(d.short, d.long, &help_text(d.key), kw, Act::Opt(i));
            }
        }
    }
    p
}

/// Things that outlive one `Options#parse` (the nested parse behind
/// `--regenerate-todo` shares them).
#[derive(Default)]
pub(crate) struct Side {
    pub plugins: Vec<String>,
    pub requires: Vec<String>,
    pub stderr: String,
}

pub(crate) struct Ctx<'a> {
    pub env: &'a ParseEnv,
    /// Rainbow for the Options instance (help, deprecation warnings).
    pub opts_color: bool,
    pub side: Side,
}

fn parse_error_exit(e: &ParseError) -> CliExit {
    CliExit {
        stdout: String::new(),
        stderr: format!("{}\nFor usage information, use --help\n", e.message()),
        status: 2,
    }
}

/// `Options#parse(command_line_args)`, minus reading stdin. Returns the
/// options Hash and the remaining arguments.
pub(crate) fn parse_raw(
    ctx: &mut Ctx,
    command_line: Vec<String>,
    depth: usize,
) -> Result<(Raw, Vec<String>), CliExit> {
    // `rescue StandardError => e; warn e.message; warn e.backtrace` in
    // CLI#run. The backtrace is not reproduced.
    let crash = |msg: String| CliExit {
        stdout: String::new(),
        stderr: warn_line(&msg),
        status: 2,
    };
    let mut args = default_args::from_file(ctx.env).map_err(crash)?;
    args.extend(default_args::from_env(ctx.env).map_err(crash)?);
    args.extend(command_line);

    let parser = build_parser(ctx.opts_color);
    let mut raw = Raw::default();
    let mut path_given_to_changed: Option<String> = None;
    let result = parser.parse(args, ctx.env.posixly_correct, |p, act, val| {
        run_action(
            ctx,
            p,
            act,
            val,
            &mut raw,
            &mut path_given_to_changed,
            depth,
        )
    });
    let mut args = match result {
        Ok(args) => args,
        Err(Stop::Parse(e)) => return Err(parse_error_exit(&e)),
        Err(Stop::Action(ActErr::Arg(msg))) => {
            return Err(CliExit::option_argument_error(&msg, ctx.env.color));
        }
        Err(Stop::Action(ActErr::Exit(x))) => return Err(x),
        Err(Stop::Terminate) => unreachable!("handled by the parser"),
    };

    if let Some(p) = path_given_to_changed {
        args.insert(0, p);
    }
    // imply_autocorrect_for_diff
    if raw.truthy("diff") && !raw.truthy("autocorrect") {
        raw.set("safe_autocorrect", V::Bool(true));
        raw.set("autocorrect", V::Bool(true));
    }
    validate_compatibility(&mut raw, &mut ctx.side, ctx.env.color)?;
    if raw.truthy("stdin") {
        if !args.is_empty() {
            return Err(CliExit::option_argument_error(
                E_STDIN_NO_PATH,
                ctx.env.color,
            ));
        }
        args = vec![raw.str("stdin").unwrap_or_default().to_string()];
    }
    Ok((raw, args))
}

#[allow(clippy::too_many_arguments)]
fn run_action(
    ctx: &mut Ctx,
    parser: &OptionParser<Act>,
    act: Act,
    val: Value,
    raw: &mut Raw,
    path_given_to_changed: &mut Option<String>,
    depth: usize,
) -> Result<(), Stop<ActErr>> {
    let exit = |stdout: String, stderr: String, status: i32| {
        Err(Stop::Action(ActErr::Exit(CliExit {
            stdout,
            stderr,
            status,
        })))
    };
    let i = match act {
        Act::Help => return exit(parser.help(), String::new(), 0),
        Act::CompletionBash => {
            let word = match &val {
                Value::Str(s) => s.clone(),
                _ => String::new(),
            };
            // `puts list` (an empty Array prints nothing).
            let out = parser
                .candidate(&word)
                .iter()
                .map(|l| format!("{l}\n"))
                .collect();
            return exit(out, String::new(), 0);
        }
        Act::CompletionZsh => {
            // `parser.compsys(STDOUT, arg)` passes nil explicitly, so the
            // program name default does not apply.
            let name = match &val {
                Value::Str(s) => s.clone(),
                _ => String::new(),
            };
            return exit(parser.compsys(&name), String::new(), 0);
        }
        Act::OfficiousVersion => {
            return exit(String::new(), "rubocop: version unknown\n".into(), 1);
        }
        Act::Terminate => return Err(Stop::Terminate),
        Act::Opt(i) => i,
    };
    let Entry::Opt(def) = &ENTRIES[i] else {
        unreachable!()
    };
    let key = def.key;
    // `@options[long_opt_symbol] = arg`
    raw.set(key, V::from(val.clone()));
    let arg_err = |m: String| Err(Stop::Action(ActErr::Arg(m)));
    match def.kind {
        Kind::Plain => {}
        Kind::Lint | Kind::FixLayout => {
            let dept = if def.kind == Kind::Lint {
                "Lint"
            } else {
                "Layout"
            };
            match raw.get_mut("only") {
                Some(V::List(l)) => l.push(dept.into()),
                _ => raw.set("only", V::List(vec![dept.into()])),
            }
            if def.kind == Kind::FixLayout {
                raw.set("autocorrect", V::Bool(true));
            }
        }
        Kind::CopList => {
            let Value::Str(list) = val else {
                return arg_err(format!("--{key} argument should be [COP1,COP2,...]."));
            };
            let mut names = if list.is_empty() {
                vec![String::new()]
            } else {
                ruby_split_comma(&list)
            };
            if key == "only" && !names.iter().any(|n| n == "Lint/Syntax") {
                names.insert(0, "Lint/Syntax".into());
            }
            raw.set(key, V::List(names));
        }
        Kind::Changed => {
            let mut revision = match val {
                Value::Str(s) => Some(s),
                _ => None,
            };
            if let Some(r) = &revision
                && path_given_to_changed_p(ctx.env, r).map_err(|m| Stop::Action(ActErr::Arg(m)))?
            {
                *path_given_to_changed = revision.take();
            }
            raw.set("changed", V::Str(revision.unwrap_or_else(|| "HEAD".into())));
        }
        Kind::FailLevel => {}
        Kind::CacheRoot => {
            if raw.str("cache") == Some("false") {
                return arg_err("--cache-root cannot be used with --cache false".into());
            }
        }
        Kind::Format => {
            let Value::Str(k) = val else { unreachable!() };
            match raw.get_mut("formatters") {
                Some(V::Formatters(f)) => f.push(vec![k]),
                _ => raw.set("formatters", V::Formatters(vec![vec![k]])),
            }
        }
        Kind::Out => {
            let Value::Str(path) = val else {
                unreachable!()
            };
            match raw.get_mut("formatters") {
                Some(V::Formatters(f)) => f.last_mut().unwrap().push(path),
                _ => raw.set("output_path", V::Str(path)),
            }
        }
        Kind::MaxOffenses => {
            let s = raw.str(key).unwrap_or_default();
            if !any_line(s, |l| {
                let b = l.as_bytes();
                !b.is_empty() && (b'1'..=b'9').contains(&b[0]) && b.iter().all(u8::is_ascii_digit)
            }) {
                return Err(Stop::Parse(ParseError::new(
                    ErrKind::InvalidArgument,
                    vec!["--max-offenses-per-cop must be a positive integer".into()],
                )));
            }
        }
        Kind::SafeAutocorrect => raw.set("safe_autocorrect", V::Bool(true)),
        Kind::DeprecatedSafe | Kind::DeprecatedAll => {
            let (old, new, new_key) = match key {
                "auto_correct" => ("--auto-correct", "--autocorrect", "autocorrect"),
                "safe_auto_correct" => ("--safe-auto-correct", "--autocorrect", "autocorrect"),
                _ => ("--auto-correct-all", "--autocorrect-all", "autocorrect_all"),
            };
            let msg = format!("{old} is deprecated; use {new} instead.");
            ctx.side
                .stderr
                .push_str(&warn_line(&paint(ctx.opts_color, &msg, Sgr::Yellow)));
            let v = raw.delete(key).unwrap_or(V::Nil);
            raw.set(new_key, v);
            if def.kind == Kind::DeprecatedSafe {
                raw.set("safe_autocorrect", V::Bool(true));
            } else {
                raw.set("autocorrect", V::Bool(true));
            }
        }
        Kind::AutocorrectAll => raw.set("autocorrect", V::Bool(true)),
        Kind::RegenerateTodo => {
            let regen = config_regeneration(ctx, depth)?;
            *raw = regen.merge(std::mem::take(raw));
        }
        Kind::ExcludeLimit => {
            let s = raw.str(key).unwrap_or_default();
            if !any_line(s, |l| {
                !l.is_empty() && l.bytes().all(|b| b.is_ascii_digit())
            }) {
                return Err(Stop::Parse(ParseError::new(
                    ErrKind::MissingArgument,
                    vec![],
                )));
            }
        }
        Kind::ShowList => {
            let list = match val {
                Value::Str(s) => ruby_split_comma(&s),
                _ => vec![],
            };
            raw.set(key, V::List(list));
        }
        Kind::Explain => {
            let Value::Str(s) = val else { unreachable!() };
            raw.set(key, V::List(ruby_split_comma(&s)));
        }
        Kind::Plugin | Kind::Require => {
            // TODO(bridge): upstream loads the plugin / requires the file
            // right here, so a LoadError surfaces before later options are
            // parsed, and `-r` of a plugin-capable gem warns
            // "<gem> gem supports plugin, use `--plugin` instead of `--require`."
            let Value::Str(f) = val else { unreachable!() };
            if def.kind == Kind::Plugin {
                ctx.side.plugins.push(f);
            } else {
                ctx.side.requires.push(f);
            }
        }
        Kind::Profile => {
            raw.set("profile", V::Bool(true));
            if !raw.has("cache") {
                raw.set("cache", V::Str("false".into()));
            }
        }
    }
    Ok(())
}

/// Ruby's `/^...$/.match?(s)`: some line of `s` satisfies `pred`.
fn any_line(s: &str, pred: impl Fn(&str) -> bool) -> bool {
    s.split('\n').any(pred)
}

/// Ruby's `str.split(',')` (trailing empty fields dropped).
fn ruby_split_comma(s: &str) -> Vec<String> {
    let mut parts: Vec<String> = s.split(',').map(str::to_string).collect();
    while parts.last().is_some_and(String::is_empty) {
        parts.pop();
    }
    parts
}

/// `OptionsValidator#path_given_to_changed?`.
fn path_given_to_changed_p(env: &ParseEnv, revision: &str) -> Result<bool, String> {
    if revision.is_empty() || !env.cwd.join(revision).exists() {
        return Ok(false);
    }
    // ChangedFiles.revision?: git rev-parse --verify --quiet REV^{commit}
    let is_revision = Command::new("git")
        .args(["rev-parse", "--verify", "--quiet"])
        .arg(format!("{revision}^{{commit}}"))
        .current_dir(&env.cwd)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success());
    if !is_revision {
        return Ok(true);
    }
    Err(format!(
        "--changed got `{revision}`, which is both a path and a git revision. Write `./{revision}` for the path, or `--changed={revision}^0` for the revision."
    ))
}

/// `ConfigRegeneration#options`: the options of the command recorded in the
/// second line of `.rubocop_todo.yml`, parsed like a command line.
fn config_regeneration(ctx: &mut Ctx, depth: usize) -> Result<Raw, Stop<ActErr>> {
    let default = || {
        let mut r = Raw::default();
        r.set("auto_gen_config", V::Bool(true));
        r
    };
    let path = ctx.env.cwd.join(".rubocop_todo.yml");
    let Ok(text) = std::fs::read(&path) else {
        return Ok(default());
    };
    if text.is_empty() {
        return Ok(default());
    }
    let text = String::from_utf8_lossy(&text);
    let mut lines = text.split_inclusive('\n');
    let first = lines.next();
    let line = lines.next().or(first).unwrap_or_default();
    // /(?<=`rubocop )(.*?)(?=`)/
    let Some(start) = line.find("`rubocop ") else {
        return Ok(default());
    };
    let after = &line[start + "`rubocop ".len()..];
    let Some(end) = after
        .find(['`', '\n'])
        .filter(|&e| after.as_bytes()[e] == b'`')
    else {
        return Ok(default());
    };
    let words: Vec<String> = after[..end]
        .split_whitespace()
        .map(str::to_string)
        .collect();
    if depth > 16 {
        // Upstream recurses until the stack overflows.
        return Err(Stop::Action(ActErr::Exit(CliExit {
            stdout: String::new(),
            stderr: "stack level too deep\n".into(),
            status: 2,
        })));
    }
    match parse_raw(ctx, words, depth + 1) {
        Ok((raw, _)) => Ok(raw),
        Err(x) => Err(Stop::Action(ActErr::Exit(x))),
    }
}

/// `OptionsValidator#validate_compatibility`.
fn validate_compatibility(raw: &mut Raw, side: &mut Side, color: bool) -> Result<(), CliExit> {
    validate_inner(raw, side).map_err(|(msg, double_red)| {
        if double_red {
            // Rainbow(<<~MESSAGE).red, which CLI#run wraps in red once more.
            CliExit::option_argument_error(&paint(color, &msg, Sgr::Red), color)
        } else {
            CliExit::option_argument_error(&msg, color)
        }
    })
}

/// The checks, in upstream's order. `Err` is an `OptionArgumentError`
/// message and whether it was already red.
fn validate_inner(raw: &mut Raw, side: &mut Side) -> Result<(), (String, bool)> {
    let list_has = |k: &str, names: &[&str]| match raw.get(k) {
        Some(V::List(l)) => l.iter().any(|n| names.contains(&n.as_str())),
        _ => false,
    };
    if list_has(
        "only",
        &[
            "Lint/RedundantCopDisableDirective",
            "RedundantCopDisableDirective",
        ],
    ) {
        return Err((
            "Lint/RedundantCopDisableDirective cannot be used with --only.".into(),
            false,
        ));
    }
    if list_has("except", &["Lint/Syntax", "Syntax"]) {
        return Err(("Syntax checking cannot be turned off.".into(), false));
    }
    if raw.has("cache") && !matches!(raw.str("cache"), Some("true" | "false")) {
        return Err(("-C/--cache argument must be true or false".into(), false));
    }
    // validate_auto_gen_config
    if !raw.has("auto_gen_config") {
        for k in [
            "exclude_limit",
            "offense_counts",
            "auto_gen_timestamp",
            "auto_gen_only_exclude",
        ] {
            if raw.has(k) {
                return Err((
                    format!(
                        "--{} can only be used together with --auto-gen-config.",
                        k.replace('_', "-")
                    ),
                    false,
                ));
            }
        }
    }
    // validate_autocorrect
    if raw.has("safe_autocorrect") && raw.has("autocorrect_all") {
        return Err((
            "Error: Both safe and unsafe autocorrect options are specified, use only one.\n".into(),
            true,
        ));
    }
    if !raw.has("autocorrect") && raw.has("disable_uncorrectable") {
        return Err((
            "--disable-uncorrectable can only be used together with --autocorrect.".into(),
            false,
        ));
    }
    // validate_display_only_failed
    if raw.has("display_only_failed") && raw.str("format") != Some("junit") {
        return Err((
            "--display-only-failed can only be used together with --format junit.".into(),
            false,
        ));
    }
    let display_only_correctable =
        raw.has("display_only_correctable") || raw.has("display_only_safe_correctable");
    if raw.has("display_only_failed") && display_only_correctable {
        return Err((
            "--display-only-failed cannot be used together with other display options.".into(),
            false,
        ));
    }
    if raw.has("autocorrect") && display_only_correctable {
        return Err((
            "--autocorrect cannot be used with --display-only-[safe-]correctable.".into(),
            false,
        ));
    }
    if raw.has("lsp") && raw.has("editor_mode") {
        return Err((
            "Do not specify `--editor-mode` as it is redundant in `--lsp`.".into(),
            false,
        ));
    }
    if raw.has("diff") && raw.has("auto_gen_config") {
        return Err((
            "--diff cannot be used with --auto-gen-config.".into(),
            false,
        ));
    }
    if raw.has("changed") && raw.has("stdin") {
        return Err(("--changed cannot be used with --stdin.".into(), false));
    }
    if raw.has("enable_all_cops") && raw.has("disable_all_cops") {
        return Err((
            "--enable-all-cops cannot be used together with --disable-all-cops.".into(),
            false,
        ));
    }
    // disable_parallel_when_invalid_option_combo
    if raw.truthy("parallel") {
        let mut invalid = vec![];
        if raw.has("fail_fast") {
            invalid.push("-F/--fail-fast");
        }
        if raw.truthy("profile") {
            invalid.push("--profile");
        }
        if raw.truthy("memory") {
            invalid.push("--memory");
        }
        // `@options > { cache: 'false' }`: a proper superset.
        if raw.str("cache") == Some("false") && raw.0.len() > 1 {
            invalid.push("--cache false");
        }
        if !invalid.is_empty() {
            raw.delete("parallel");
            side.stderr.push_str(&format!(
                "-P/--parallel is being ignored because it is not compatible with {}.\n",
                invalid.join(", ")
            ));
        }
    }
    let incompatible: Vec<&str> = raw
        .0
        .iter()
        .map(|(k, _)| *k)
        .filter(|k| EXITING_OPTIONS.contains(k))
        .collect();
    if incompatible.len() > 1 {
        let list: Vec<String> = incompatible.iter().map(|k| format!(":{k}")).collect();
        return Err((
            format!("Incompatible cli options: [{}]", list.join(", ")),
            false,
        ));
    }
    Ok(())
}

impl CliExit {
    /// `rescue OptionArgumentError => e; warn Rainbow(e.message).red; STATUS_ERROR`.
    pub(crate) fn option_argument_error(msg: &str, color: bool) -> CliExit {
        CliExit {
            stdout: String::new(),
            stderr: warn_line(&paint(color, msg, Sgr::Red)),
            status: 2,
        }
    }
}

// ---------------------------------------------------------------------------
// Typed conversion.

/// Ruby's `String#to_i`.
fn ruby_to_i(s: &str) -> i64 {
    let t = s.trim_start_matches([' ', '\t', '\n', '\u{0b}', '\u{0c}', '\r']);
    let (neg, digits) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
    let mut n: i64 = 0;
    let mut prev_digit = false;
    for c in digits.chars() {
        if let Some(d) = c.to_digit(10) {
            n = n.saturating_mul(10).saturating_add(d as i64);
            prev_digit = true;
        } else if c == '_' && prev_digit {
            prev_digit = false;
        } else {
            break;
        }
    }
    if neg { -n } else { n }
}

pub(crate) fn to_options(
    raw: Raw,
    args: Vec<String>,
    side: Side,
    server: ServerArgs,
    to_path: &dyn Fn(&str) -> PathBuf,
) -> Options {
    let b = |k: &str| raw.truthy(k);
    let ob = |k: &str| match raw.get(k) {
        Some(V::Bool(v)) => Some(*v),
        Some(V::Nil) | None => None,
        Some(_) => Some(true),
    };
    let list = |k: &str| match raw.get(k) {
        Some(V::List(l)) => Some(l.clone()),
        _ => None,
    };
    let s = |k: &str| raw.str(k).map(str::to_string);
    let p = |k: &str| raw.str(k).map(to_path);
    let fail_level = match raw.get("fail_level") {
        Some(V::Sym("autocorrect")) => Some(FailLevel::Autocorrect),
        Some(V::Sym(name)) => Severity::parse(name).map(FailLevel::Severity),
        _ => None,
    };
    let formatters = match raw.get("formatters") {
        Some(V::Formatters(f)) => Some(
            f.iter()
                .map(|v| FormatterSpec {
                    key: v[0].clone(),
                    output: v.get(1).map(|o| to_path(o)),
                })
                .collect(),
        ),
        _ => None,
    };
    Options {
        lint: b("lint"),
        fix_layout: b("fix_layout"),
        safe: b("safe"),
        except: list("except"),
        only: list("only"),
        only_guide_cops: b("only_guide_cops"),
        fail_fast: b("fail_fast"),
        disable_pending_cops: b("disable_pending_cops"),
        enable_pending_cops: b("enable_pending_cops"),
        disable_all_cops: b("disable_all_cops"),
        enable_all_cops: b("enable_all_cops"),
        preview: ob("preview"),
        ignore_disable_comments: b("ignore_disable_comments"),
        force_exclusion: b("force_exclusion"),
        only_recognized_file_types: b("only_recognized_file_types"),
        ignore_parent_exclusion: b("ignore_parent_exclusion"),
        ignore_unrecognized_cops: b("ignore_unrecognized_cops"),
        force_default_config: b("force_default_config"),
        changed: s("changed"),
        stdin: p("stdin"),
        editor_mode: b("editor_mode"),
        parallel: ob("parallel"),
        raise_cop_error: b("raise_cop_error"),
        fail_level,
        cache: raw.str("cache").map(|c| c == "true"),
        cache_root: p("cache_root"),
        lsp: b("lsp"),
        mcp: b("mcp"),
        server_flag: ob("server"),
        restart_server: b("restart_server"),
        start_server: b("start_server"),
        stop_server: b("stop_server"),
        server_status: b("server_status"),
        // `--no-detach` stores false; what matters is that it was given.
        no_detach: raw.has("no_detach"),
        server,
        formatters,
        format: s("format"),
        out: p("out"),
        output_path: p("output_path"),
        display_cop_names: ob("display_cop_names"),
        extra_details: b("extra_details"),
        display_style_guide: b("display_style_guide"),
        stderr: b("stderr"),
        display_time: b("display_time"),
        display_only_failed: b("display_only_failed"),
        display_only_fail_level_offenses: b("display_only_fail_level_offenses"),
        display_only_correctable: b("display_only_correctable"),
        display_only_safe_correctable: b("display_only_safe_correctable"),
        display_suppressed: b("display_suppressed"),
        max_offenses_per_cop: raw.str("max_offenses_per_cop").map(ruby_to_i),
        autocorrect: b("autocorrect"),
        safe_autocorrect: b("safe_autocorrect"),
        autocorrect_all: b("autocorrect_all"),
        disable_uncorrectable: b("disable_uncorrectable"),
        diff: b("diff"),
        auto_gen_config: b("auto_gen_config"),
        regenerate_todo: b("regenerate_todo"),
        report_unused_todo_entries: b("report_unused_todo_entries"),
        exclude_limit: s("exclude_limit"),
        // `--no-exclude-limit` stores false; DisabledConfigFormatter checks `== false`.
        no_exclude_limit: raw.get("no_exclude_limit") == Some(&V::Bool(false)),
        offense_counts: ob("offense_counts"),
        auto_gen_only_exclude: ob("auto_gen_only_exclude"),
        auto_gen_timestamp: ob("auto_gen_timestamp"),
        auto_gen_enforced_style: ob("auto_gen_enforced_style"),
        list_target_files: b("list_target_files"),
        list_enabled_cops_for: p("list_enabled_cops_for"),
        show_cops: list("show_cops"),
        show_docs_url: list("show_docs_url"),
        explain: list("explain"),
        init: b("init"),
        config: p("config"),
        debug: b("debug"),
        plugins: side.plugins,
        requires: side.requires,
        color: ob("color"),
        version: b("version"),
        verbose_version: b("verbose_version"),
        profile: b("profile"),
        memory: b("memory"),
        paths: args.iter().map(|a| to_path(a)).collect(),
        warnings: side.stderr,
        keys: raw.0.iter().map(|(k, _)| *k).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ruby_helpers() {
        assert_eq!(ruby_split_comma("a,,b,,"), vec!["a", "", "b"]);
        assert_eq!(ruby_split_comma(","), Vec::<String>::new());
        assert_eq!(ruby_to_i("12x"), 12);
        assert_eq!(ruby_to_i("x\n5"), 0);
        assert_eq!(ruby_to_i("1_000"), 1000);
        assert!(any_line("x\n5", |l| l == "5"));
    }
}
