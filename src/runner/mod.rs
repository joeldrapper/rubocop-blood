//! The `rubocop` command: `RuboCop::CLI#run` and `RuboCop::Runner`.
//!
//! Flow (as `cli.rb`): parse options (printing their warnings first),
//! `--init`, load the config for the working directory (so a broken config
//! fails even `-v`), the exiting commands, `-P` vs `UseCache`, the default
//! formatter, the pending-cops notice, then the runner: target discovery,
//! `-L` or inspection, the warning and error summaries, the exit status,
//! and the extension suggestions.
//!
//! Inspection runs files in parallel on a thread pool (`inspect.rs`) and
//! hands results to the formatters in target order, so the output is
//! upstream's `--no-parallel` output. Cops that are not native run in the
//! Ruby bridge pool, which is started (and pre-warmed) only when some file
//! needs it.
//!
//! Not supported yet (they print an error and exit 2): `--show-cops`,
//! `--show-docs-url`, `--explain`, `--lsp`, `--mcp`, the server commands,
//! `--auto-gen-config`, autocorrection (`-a`, `-A`, `-x`, `--diff`;
//! milestone 2). The result cache (`-C`, `--cache-root`) is accepted and
//! ignored: rubocop-native always runs cold.
//!
//! Environment: `RUBOCOP_NATIVE_BRIDGE_ONLY=1` sends every cop to the
//! bridge; `RUBOCOP_NATIVE_WORKERS=N` caps the Ruby workers (default: the
//! number of cores); `RUBOCOP_NATIVE_STATS=1` prints the bridge's share of
//! wall time and worker boot time on stderr (`=cops` adds the costliest
//! native cops).

pub mod annotate;
pub mod commands;
pub mod correct;
pub mod inspect;
mod old_syntax;
mod processed;
mod profile;
pub mod selection;
mod todo;

use crate::bridge::pool::{Pool, PoolOptions};
use crate::cli::status::{self, OffenseFacts, RunOutcome};
use crate::cli::{self, CliExit, ExitingCommand, Options, ParseEnv};
use crate::config::pathutil::Env;
use crate::config::{
    CliLoad, Color, Config, ConfigError, ConfigErrorKind, ConfigOptions, ConfigStore, Stream, Value,
};
use crate::discovery::{self, DiscoveryOptions};
use crate::formatter::{self, Formatter, FormatterOptions, FormatterSet, StdStream};
use crate::offense::Severity;
use crate::rstring::RubyError;
use annotate::AnnotateOptions;
use selection::{Plans, REDUNDANT_DIRECTIVE_COP, Selection};
use std::collections::HashMap;
use std::ffi::OsString;
use std::io::Write;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, mpsc};
use std::time::Instant;

/// An error that ends the run with status 2, as one of `CLI#run`'s rescues
/// prints it.
#[derive(Clone, Debug)]
pub struct Fatal {
    pub message: String,
    /// Printed in red (`ConfigNotFoundError`, `RuboCop::Error`, ...);
    /// other exceptions print plainly.
    pub red: bool,
    /// `message` is [`crate::rstring::os_text`]-spelled (it names a path
    /// that is not valid UTF-8), and prints as the bytes it stands for.
    pub spelled: bool,
}

impl Fatal {
    /// A `RuboCop::Error`: `Error: <message>` in red.
    pub fn error(message: impl Into<String>) -> Fatal {
        Fatal {
            message: format!("Error: {}", message.into()),
            red: true,
            spelled: false,
        }
    }

    pub fn plain_red(message: impl Into<String>) -> Fatal {
        Fatal {
            message: message.into(),
            red: true,
            spelled: false,
        }
    }

    pub fn config(e: &ConfigError) -> Fatal {
        match &e.kind {
            ConfigErrorKind::NotFound => Fatal::plain_red(&e.message),
            ConfigErrorKind::Validation | ConfigErrorKind::AmbiguousCopName => {
                Fatal::error(&e.message)
            }
            ConfigErrorKind::Other(class)
                if class.starts_with("RuboCop::") && class != "RuboCop::ConfigNotFoundError" =>
            {
                Fatal::error(&e.message)
            }
            ConfigErrorKind::Other(class) if class == "RuboCop::ConfigNotFoundError" => {
                Fatal::plain_red(&e.message)
            }
            _ => Fatal {
                message: e.message.clone(),
                red: false,
                spelled: false,
            },
        }
    }

    fn render(&self, color: bool) -> String {
        let text = if self.red {
            cli::paint_red(color, &self.message)
        } else {
            self.message.clone()
        };
        if text.ends_with('\n') {
            text
        } else {
            format!("{text}\n")
        }
    }

    /// [`Self::render`] as the bytes to print.
    fn render_bytes(&self, color: bool) -> Vec<u8> {
        let text = self.render(color);
        if self.spelled {
            crate::rstring::path_bytes(&text).into_owned()
        } else {
            text.into_bytes()
        }
    }
}

/// What every inspection thread shares.
pub struct RunCtx {
    pub store: ConfigStore,
    pub sel: Selection,
    pub plans: Plans,
    pub pool: Arc<Pool>,
    pub annotate: AnnotateOptions,
    pub stdin: Option<Vec<u8>>,
    pub debug: bool,
    pub ignore_disable_comments: bool,
    pub display_suppressed: bool,
    pub editor_mode: bool,
    pub color: bool,
    pub env: Env,
    /// Upstream's `Runner#run_in_parallel?`, set once the target files are
    /// known: `-P` (given or by default) and more than one file. Its
    /// `Parallel.each` loads `concurrent-ruby` (and with it `timeout`) in
    /// the parent before forking, which `Lint/ShadowedException`'s
    /// `const_get` can see.
    pub parallel: bool,
}

impl RunCtx {
    pub fn smart_path(&self, p: &str) -> String {
        self.env.smart_path(p)
    }

    pub fn red(&self, s: &str) -> String {
        cli::paint_red(self.color, s)
    }

    pub fn yellow(&self, s: &str) -> String {
        cli::paint_yellow(self.color, s)
    }
}

fn eprint_str(s: &str) {
    let mut e = std::io::stderr().lock();
    let _ = e.write_all(s.as_bytes());
    let _ = e.flush();
}

fn print_exit(exit: &CliExit) -> i32 {
    print!("{}", exit.stdout);
    let _ = std::io::stdout().flush();
    eprint_str(&exit.stderr);
    exit.status
}

/// `bin/rubocop`: returns the exit status.
pub fn main(args: Vec<OsString>) -> i32 {
    let t0 = Instant::now();
    let env = ParseEnv::from_process();
    let mut opts = match cli::parse_with(&args, &env) {
        Ok(o) => o,
        Err(exit) => return print_exit(&exit),
    };
    let status = run(&mut opts, &env);
    if opts.debug || opts.display_time {
        let secs = (t0.elapsed().as_secs_f64() * 1e5).round() / 1e5;
        println!(
            "Finished in {} seconds",
            crate::config::value::ruby_float_to_s(secs)
        );
    }
    let _ = std::io::stdout().flush();
    status
}

fn not_supported(what: &str) -> i32 {
    eprint_str(&format!("rubocop-native: {what} is not supported yet.\n"));
    status::STATUS_ERROR
}

fn run(opts: &mut Options, env: &ParseEnv) -> i32 {
    if let Some(cmd) = opts.server.command
        && cmd.exits()
    {
        return not_supported("the RuboCop server");
    }
    // Upstream prints these while parsing.
    eprint_str(&opts.warnings);
    let early_color = formatter::global_color(None);
    if opts.init {
        let (out, err, status) = commands::init_dotfile(&env.cwd, early_color);
        print!("{out}");
        eprint_str(&err);
        return status;
    }

    // `act_on_options`: configuration loading.
    let store = match build_store(opts, env) {
        Ok(s) => s,
        Err(e) => {
            eprint_str(&Fatal::config(&e).render(early_color));
            return status::STATUS_ERROR;
        }
    };
    // `ResultCache.cache_root` loads the working directory's config.
    let pwd_config = match store.for_pwd() {
        Ok(c) => c,
        Err(e) => {
            eprint_str(&Fatal::config(&e).render(early_color));
            return status::STATUS_ERROR;
        }
    };
    if let Some(cmd) = opts.exiting_command() {
        return exiting_command(cmd, opts, &store, &pwd_config);
    }
    let color = formatter::global_color(opts.color);

    // `validate_options_vs_config`, `parallel_by_default!`.
    let use_cache = pwd_config.all_cops("UseCache").cloned();
    if let Err(exit) = opts.validate_vs_config(use_cache.as_ref().is_some_and(Value::truthy), color)
    {
        return print_exit(&exit);
    }
    if opts.parallel_by_default(use_cache.as_ref().and_then(Value::as_bool)) && opts.debug {
        println!("Use parallel by default.");
    }
    if opts.diff {
        return not_supported("--diff");
    }
    if opts.auto_gen_config {
        return not_supported("--auto-gen-config");
    }

    // `apply_default_formatter`.
    let specs: Vec<(String, Option<PathBuf>)> = match &opts.formatters {
        Some(f) => f
            .iter()
            .map(|s| (s.key.clone(), s.output.clone()))
            .collect(),
        None => {
            let key = pwd_config
                .all_cops("DefaultFormatter")
                .filter(|v| v.truthy())
                .map(Value::to_s)
                .unwrap_or_else(|| "progress".into());
            vec![(key, opts.output_path.clone())]
        }
    };

    // `report_pending_cops`.
    eprint_str(&commands::pending_cops_notice(
        opts,
        &pwd_config,
        early_color,
    ));

    execute_runner(opts, env, store, &pwd_config, &specs, color)
}

fn build_store(opts: &Options, env: &ParseEnv) -> Result<ConfigStore, ConfigError> {
    let mut co = ConfigOptions::new(env.cwd.clone());
    co.config_file = opts
        .config
        .as_ref()
        .map(|p| crate::rstring::os_text(p.as_os_str()));
    co.force_default_config = opts.force_default_config;
    co.debug = opts.debug;
    co.ignore_parent_exclusion = opts.ignore_parent_exclusion;
    co.ignore_unrecognized_cops = opts.ignore_unrecognized_cops;
    co.disable_pending_cops = opts.disable_pending_cops;
    co.enable_pending_cops = opts.enable_pending_cops;
    co.enable_all_cops = opts.enable_all_cops;
    co.disable_all_cops = opts.disable_all_cops;
    co.preview = opts.preview;
    let color = formatter::global_color(None);
    co.output = Some(Arc::new(move |stream, c, text: &str| {
        let text = match c {
            Color::None => text.to_string(),
            Color::Red | Color::Yellow => {
                let (body, nl) = match text.strip_suffix('\n') {
                    Some(b) => (b, "\n"),
                    None => (text, ""),
                };
                let painted = if c == Color::Red {
                    cli::paint_red(color, body)
                } else {
                    cli::paint_yellow(color, body)
                };
                format!("{painted}{nl}")
            }
        };
        match stream {
            Stream::Stdout => {
                let mut o = std::io::stdout().lock();
                let _ = o.write_all(text.as_bytes());
                let _ = o.flush();
            }
            Stream::Stderr => eprint_str(&text),
        }
    }));
    let mut loads: Vec<CliLoad> = opts
        .requires
        .iter()
        .map(|r| CliLoad::Require(r.clone()))
        .collect();
    loads.extend(opts.plugins.iter().map(|p| CliLoad::Plugin(p.clone())));
    ConfigStore::with_cli_loads(co, &loads)
}

fn exiting_command(cmd: ExitingCommand, opts: &Options, store: &ConfigStore, pwd: &Config) -> i32 {
    match cmd {
        ExitingCommand::Version => {
            let out = cli::version::command_output(opts, || commands::verbose_version(store, pwd));
            print!("{out}");
            status::STATUS_SUCCESS
        }
        ExitingCommand::ListEnabledCopsFor => {
            let path = opts.list_enabled_cops_for.clone().unwrap_or_default();
            match store.for_path(&path) {
                Ok(c) => {
                    print!("{}", commands::list_enabled_cops_for(&c));
                    status::STATUS_SUCCESS
                }
                Err(e) => {
                    eprint_str(&Fatal::config(&e).render(formatter::global_color(None)));
                    status::STATUS_ERROR
                }
            }
        }
        ExitingCommand::ShowCops => not_supported("--show-cops"),
        ExitingCommand::ShowDocsUrl => not_supported("--show-docs-url"),
        ExitingCommand::Explain => not_supported("--explain"),
        ExitingCommand::Lsp => not_supported("--lsp"),
        ExitingCommand::Mcp => not_supported("--mcp"),
    }
}

/// `--only`/`--except` qualified (`Runner#qualify_option_cop_names`), with
/// the warnings that prints and the `Unrecognized cop or department` check
/// (`OptionsValidator#validate_cop_options`) that follows it.
struct Qualified {
    only: Option<Vec<String>>,
    except: Option<Vec<String>>,
    warnings: String,
    error: Option<Fatal>,
}

fn qualify_cop_options(opts: &Options, config: &Config) -> Qualified {
    let reg = config.registry();
    let mut warnings = String::new();
    let mut error = None;
    let mut qualify = |list: &Option<Vec<String>>, option: &str| -> Option<Vec<String>> {
        let list = list.as_ref()?;
        let origin = format!("--{option} option");
        let mut out = vec![];
        for name in list {
            let mut warn = |path: &str, msg: String| {
                warnings.push_str(&format!("{path}: Warning: {msg}\n"));
            };
            match reg.qualified_cop_name(name, &origin, Some(&mut warn), true) {
                Ok(q) => out.push(q),
                Err(e) => {
                    if error.is_none() {
                        error = Some(Fatal::error(e.0));
                    }
                    out.push(name.clone());
                }
            }
        }
        Some(out)
    };
    let only = qualify(&opts.only, "only");
    let except = qualify(&opts.except, "except");
    if error.is_none() {
        let names: Vec<&str> = reg.names().collect();
        let departments = reg.departments();
        for list in [&only, &except].into_iter().flatten() {
            for name in list {
                if names.contains(&name.as_str())
                    || departments.iter().any(|d| d == name)
                    || name == "Syntax"
                    || name == "Lint/Syntax"
                {
                    continue;
                }
                let mut message = format!("Unrecognized cop or department: {name}.");
                let similar = crate::directives::find_similar_names(name, &names);
                if !similar.is_empty() {
                    message.push_str(&format!("\nDid you mean? {}", similar.join(", ")));
                }
                error = Some(Fatal::plain_red(message));
                break;
            }
            if error.is_some() {
                break;
            }
        }
    }
    Qualified {
        only,
        except,
        warnings,
        error,
    }
}

fn workers() -> usize {
    std::env::var("RUBOCOP_NATIVE_WORKERS")
        .ok()
        .and_then(|v| v.parse().ok())
        .filter(|&n: &usize| n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()))
}

fn execute_runner(
    opts: &Options,
    env: &ParseEnv,
    store: ConfigStore,
    pwd_config: &Arc<Config>,
    specs: &[(String, Option<PathBuf>)],
    color: bool,
) -> i32 {
    let t_start = Instant::now();
    let stream = if opts.stderr {
        StdStream::stderr()
    } else {
        StdStream::stdout()
    };
    let mut out = stream.clone();
    let min_fail = status::minimum_severity_to_fail(
        opts,
        pwd_config
            .all_cops("FailLevel")
            .and_then(|v| Severity::parse(&v.to_s())),
    );

    let stdin = if opts.stdin.is_some() {
        let mut buf = vec![];
        let _ = std::io::Read::read_to_end(&mut std::io::stdin(), &mut buf);
        Some(buf)
    } else {
        None
    };

    // Qualify --only/--except now (the registry is complete once the
    // working directory's config has loaded its plugins), report later.
    let q = qualify_cop_options(opts, pwd_config);
    let sel = Selection {
        registry: crate::config::RegistryOptions {
            only: q.only.clone(),
            safe: opts.safe,
            disable_pending_cops: opts.disable_pending_cops,
            enable_pending_cops: opts.enable_pending_cops,
            preview: opts.preview,
        },
        except: q.except.clone(),
        only_guide_cops: opts.only_guide_cops,
        bridge_only: crate::cops::bridge_only(),
        autocorrect: opts.autocorrect.then_some(selection::AutocorrectMode {
            safe: opts.safe_autocorrect,
            disable_uncorrectable: opts.disable_uncorrectable,
        }),
        stdin: opts.stdin.is_some(),
    };
    let n_workers = workers();
    let pool = Pool::new(PoolOptions {
        max_workers: n_workers,
        cwd: Some(env.cwd.clone()),
        ..PoolOptions::default()
    });
    let mut ctx = RunCtx {
        store,
        sel,
        plans: Plans::default(),
        pool: pool.clone(),
        annotate: AnnotateOptions::from_options(opts),
        stdin,
        debug: opts.debug,
        ignore_disable_comments: opts.ignore_disable_comments,
        display_suppressed: opts.display_suppressed,
        editor_mode: opts.editor_mode,
        color,
        env: Env {
            cwd: crate::rstring::os_text(env.cwd.as_os_str()),
            home: std::env::var("HOME").ok(),
        },
        parallel: false,
    };

    // Pre-warm one worker as soon as we know the bridge will be needed, so
    // its boot overlaps discovery.
    let needs_bridge = !opts.list_target_files && q.error.is_none() && {
        let plan = ctx.plans.get(pwd_config, &ctx.sel);
        plan.enabled.iter().any(|c| {
            c != REDUNDANT_DIRECTIVE_COP
                    && plan.native(c).is_none()
                    // Checked natively at Prism targets (`inspect::pass`).
                    && !(c == selection::SYNTAX_COP && plan.prism_version.is_some())
        })
    };
    if needs_bridge {
        pool.prewarm(1);
    }

    // `Runner#find_target_files`.
    let dopts = DiscoveryOptions {
        force_exclusion: opts.force_exclusion,
        ignore_parent_exclusion: opts.ignore_parent_exclusion,
        only_recognized_file_types: opts.only_recognized_file_types,
        stdin: opts.stdin.is_some(),
        fail_fast: opts.fail_fast,
        debug: opts.debug,
    };
    let t_discovery = Instant::now();
    let (files, binary_paths) = match discovery::find_targets(&ctx.store, &opts.paths, &dopts) {
        Ok(f) => f,
        Err(e) => {
            let _ = out.flush();
            eprint_str(&Fatal::config(&e).render(color));
            pool.shutdown();
            return status::STATUS_ERROR;
        }
    };

    // `Runner#build_project_index`: rubocop-native has no project index, so
    // it says what upstream says when it cannot build one (`rubydex` not
    // installed; the pinned Ruby is new enough for it).
    if pwd_config
        .all_cops("UseProjectIndex")
        .is_some_and(Value::truthy)
    {
        let _ = out.flush();
        eprint_str(&cli::paint_yellow(
            color,
            "`AllCops/UseProjectIndex` is enabled but the `rubydex` gem is not installed.\n\
             Analyses that use the project index will be skipped. Add `gem 'rubydex'` to your Gemfile.\n",
        ));
    }

    if opts.list_target_files {
        for f in &files {
            let rel = ctx
                .env
                .relative_path(&crate::rstring::os_text(f.as_os_str()), &ctx.env.cwd);
            let _ = out.write_all(&crate::rstring::fs_bytes(&rel));
            let _ = out.write_all(b"\n");
        }
        let _ = out.flush();
        print_suggestions(opts, &ctx.store, pwd_config, &mut out);
        let _ = out.flush();
        return status::STATUS_SUCCESS;
    }
    // `run_in_parallel?` (`--diff` and `--auto-gen-config` are refused
    // above). `Parallel.processor_count` skips `concurrent-ruby` when
    // `PARALLEL_PROCESSOR_COUNT` is set.
    ctx.parallel = opts.parallel == Some(true)
        && files.len() > 1
        && std::env::var_os("PARALLEL_PROCESSOR_COUNT").is_none();
    let discovery_s = t_discovery.elapsed().as_secs_f64();
    let startup_s = t_start.elapsed().as_secs_f64();
    if needs_bridge {
        pool.prewarm(files.len().min(n_workers));
    }

    let fopts = FormatterOptions {
        color: opts.color,
        global_color: color,
        safe_autocorrect: opts.safe_autocorrect,
        display_style_guide: opts.display_style_guide,
        pwd: env.cwd.clone(),
        metadata: formatter::JsonMetadata::default(),
        binary_paths: Arc::new(binary_paths),
        minimum_severity_to_fail: min_fail,
        // `OffenseCountFormatter#cop_information`: a fresh cop on the
        // default configuration (`correctable?`, `safe_autocorrect?`).
        cop_autocorrect: Some({
            let default = Arc::new(ctx.store.default_config().ok());
            Arc::new(move |cop: &str| {
                correct::supports_autocorrect(cop).then(|| safe_in((*default).as_ref(), cop))
            })
        }),
    };
    let mut fmt = match FormatterSet::from_specs(specs, &fopts, stream.clone()) {
        Ok(f) => f,
        Err(e) => {
            eprint_str(&Fatal::error(e.to_string()).render(color));
            pool.shutdown();
            return status::STATUS_ERROR;
        }
    };

    let _ = fmt.started(&files);
    let mut inspected: Vec<PathBuf> = vec![];
    let mut errors: Vec<String> = vec![];
    let mut warnings: Vec<String> = vec![];
    let mut fatal: Option<Fatal> = None;
    let mut all_passed = true;
    let mut bridge_us = 0u64;

    // The cop names are qualified and validated when the first file's team
    // is assembled.
    if !files.is_empty() {
        eprint_str(&q.warnings);
        if let Some(e) = q.error.clone() {
            fatal = Some(e);
        }
    }

    let mut corrected_stdin: Option<Vec<u8>> = None;
    let mut formatter_crash: Option<RubyError> = None;
    // `run_in_parallel?`: the offenses reach the formatters through
    // `Marshal` from `Parallel`'s worker processes (none with
    // `PARALLEL_PROCESSOR_COUNT=0`, which inspects in the parent), which
    // matters for messages Ruby has a wrong coderange cached for.
    let marshaled = opts.parallel == Some(true)
        && files.len() > 1
        && std::env::var("PARALLEL_PROCESSOR_COUNT").as_deref() != Ok("0");
    let mut limit = opts
        .max_offenses_per_cop
        .map(|m| (m, HashMap::<String, i64>::new()));
    if fatal.is_none() && !files.is_empty() {
        let abort = AtomicBool::new(false);
        let next = AtomicUsize::new(0);
        // Files put back because they needed a Ruby worker while none was
        // free (`inspect_file`), inspected once every file has had its
        // first turn.
        let deferred = std::sync::Mutex::new(std::collections::VecDeque::<usize>::new());
        let may_defer = files.len() > 1;
        let threads = n_workers.max(1).min(files.len());
        let (tx, rx) = mpsc::channel::<(usize, inspect::FileReport)>();
        std::thread::scope(|s| {
            for _ in 0..threads {
                let tx = tx.clone();
                let (ctx, files, next, abort, deferred) = (&ctx, &files, &next, &abort, &deferred);
                s.spawn(move || {
                    loop {
                        if abort.load(Ordering::Relaxed) {
                            break;
                        }
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let (i, first_turn) = if i < files.len() {
                            (i, true)
                        } else {
                            match deferred.lock().unwrap().pop_front() {
                                Some(i) => {
                                    ctx.pool.retry_deferred();
                                    (i, false)
                                }
                                None => break,
                            }
                        };
                        let rep = profile::time(profile::FILE_TOTAL, || {
                            inspect::inspect_file(ctx, &files[i], may_defer && first_turn)
                        });
                        if rep.deferred {
                            deferred.lock().unwrap().push_back(i);
                            continue;
                        }
                        if tx.send((i, rep)).is_err() {
                            break;
                        }
                    }
                });
            }
            drop(tx);
            let mut pending: HashMap<usize, inspect::FileReport> = HashMap::new();
            let mut next_out = 0usize;
            'recv: for (i, rep) in rx.iter() {
                pending.insert(i, rep);
                while let Some(mut rep) = pending.remove(&next_out) {
                    next_out += 1;
                    rep.write_back();
                    if marshaled {
                        for o in &mut rep.offenses {
                            o.forget_message_coderange();
                        }
                    }
                    if !rep.stdout.is_empty() {
                        let _ = out.write_all(rep.stdout.as_bytes());
                    }
                    if let Some(f) = rep.fatal.take() {
                        fatal = Some(f);
                        abort.store(true, Ordering::Relaxed);
                        break 'recv;
                    }
                    if !rep.stderr.is_empty() {
                        let _ = out.flush();
                        eprint_str(&rep.stderr);
                    }
                    bridge_us += rep.bridge_us;
                    if rep.corrected_stdin.is_some() {
                        corrected_stdin = rep.corrected_stdin.take();
                    }
                    let facts: Vec<OffenseFacts> = rep
                        .offenses
                        .iter()
                        .map(|o| OffenseFacts {
                            severity: o.severity,
                            disabled: o.disabled,
                            correctable: o.is_correctable(),
                            corrected: o.is_corrected(),
                            safe_correctable: o.is_correctable()
                                && default_safe(&ctx.store, &o.cop_name),
                        })
                        .collect();
                    let passed = status::file_passed(opts, min_fail, &facts);
                    all_passed &= passed;
                    let _ = fmt.file_started(&rep.path);
                    if !rep.errors.is_empty() || !rep.warnings.is_empty() {
                        let _ = fmt.file_problems(&rep.path, &rep.errors, &rep.warnings);
                    }
                    errors.extend(rep.errors);
                    warnings.extend(rep.warnings);
                    // `offenses_to_report`.
                    let mut shown: Vec<crate::offense::Offense> = rep
                        .offenses
                        .into_iter()
                        .zip(facts)
                        .filter(|(_, f)| status::offense_displayed(opts, min_fail, f))
                        .map(|(o, _)| o)
                        .collect();
                    if let Some((max, offered)) = limit.as_mut() {
                        shown.retain(|o| {
                            let n = offered.entry(o.cop_name.clone()).or_insert(0);
                            *n += 1;
                            *n <= *max
                        });
                    }
                    inspected.push(rep.path.clone());
                    if let Err(e) = fmt.file_finished(&rep.path, &rep.source, &shown)
                        && let Some(r) = RubyError::from_io(&e)
                    {
                        // A formatter raised (a message that is not
                        // UTF-8): upstream's file loop ends here.
                        formatter_crash = Some(r.clone());
                        abort.store(true, Ordering::Relaxed);
                        break 'recv;
                    }
                    if opts.fail_fast && !passed {
                        abort.store(true, Ordering::Relaxed);
                        break 'recv;
                    }
                }
            }
            abort.store(true, Ordering::Relaxed);
        });
    }
    // `Runner#inspect_files` calls `finished` in an `ensure`, so after a
    // formatter raised too; an exception there replaces the first one and
    // skips the rest of the `ensure` (closing `-o` files, which Ruby then
    // does at exit, and the elided offenses warning).
    let mut finished_raised = false;
    if let Err(e) = fmt.finished(&inspected)
        && let Some(r) = RubyError::from_io(&e)
    {
        formatter_crash = Some(r.clone());
        finished_raised = true;
    }
    let _ = fmt.close();
    if finished_raised {
        limit = None;
    }
    if let Some((max, offered)) = &limit {
        let mut elided: Vec<(&String, i64)> = offered
            .iter()
            .filter(|(_, n)| **n > *max)
            .map(|(c, n)| (c, n - max))
            .collect();
        elided.sort();
        if !elided.is_empty() {
            let total: i64 = elided.iter().map(|(_, n)| n).sum();
            let names: Vec<&str> = elided.iter().map(|(c, _)| c.as_str()).collect();
            eprint_str(&format!(
                "{}\n",
                cli::paint_yellow(
                    color,
                    &format!(
                        "{total} more offenses were not reported because of --max-offenses-per-cop={max} ({}).",
                        names.join(", ")
                    )
                )
            ));
        }
    }
    let wall = t_start.elapsed();
    pool.shutdown();
    if std::env::var_os("RUBOCOP_NATIVE_STATS").is_some_and(|v| v == "1" || v == "cops") {
        print_stats(
            &pool,
            wall,
            bridge_us,
            n_workers.max(1).min(files.len()),
            files.len(),
            (startup_s, discovery_s),
        );
        profile::print_bridged();
    }
    profile::print(
        std::env::var("RUBOCOP_NATIVE_STATS_TOP")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(40),
    );
    // `CLI#run` rescues it: `warn e.message; warn e.backtrace` (the
    // backtrace is not reproduced).
    if let Some(e) = formatter_crash.filter(|_| finished_raised || fatal.is_none()) {
        let _ = out.flush();
        eprint_str(&format!("{}\n", e.message));
        return status::STATUS_ERROR;
    }
    if let Some(f) = fatal {
        let _ = out.flush();
        let mut e = std::io::stderr().lock();
        let _ = e.write_all(&f.render_bytes(color));
        let _ = e.flush();
        return status::STATUS_ERROR;
    }

    // `display_summary`.
    if !warnings.is_empty() {
        eprint_str(&format!(
            "{}\n",
            cli::paint_yellow(
                color,
                &format!("\n{}:", formatter_pluralize(warnings.len(), "warning"))
            )
        ));
        for w in &warnings {
            eprint_str(&format!("{}\n", cli::paint_yellow(color, w)));
        }
    }
    if !errors.is_empty() {
        eprint_str(&format!(
            "{}\n",
            cli::paint_red(
                color,
                &format!("\n{} occurred:", formatter_pluralize(errors.len(), "error"))
            )
        ));
        for e in &errors {
            eprint_str(&format!("{}\n", cli::paint_red(color, e)));
        }
        // `ExecuteRunner#display_error_summary` calls `Version.verbose`
        // without an env, so the target Ruby is `TargetRuby.new(Config.new)`:
        // the default configuration with no loaded path (a `.ruby-version`
        // in the working directory counts; `AllCops: TargetRubyVersion` and
        // a `Gemfile.lock` don't).
        let default_config = ctx.store.bare_default_config().ok();
        let verbose =
            commands::verbose_version(&ctx.store, default_config.as_ref().unwrap_or(pwd_config));
        eprint_str(&format!(
            "{}\n",
            cli::paint_yellow(
                color,
                &format!(
                    "Errors are usually caused by RuboCop bugs.\nPlease, update to the latest RuboCop version if not already in use, and report a bug if the issue still occurs on this version.\nhttps://github.com/rubocop/rubocop/issues\n\nMention the following information in the issue report:\n{}",
                    verbose.trim_end()
                )
            )
        ));
    }

    // `maybe_print_corrected_source`.
    const INTEGRATION_FORMATTERS: &[&str] =
        &["h", "html", "j", "json", "ju", "junit", "sa", "sarif"];
    if let Some(src) = corrected_stdin
        && !opts
            .format
            .as_deref()
            .is_some_and(|f| INTEGRATION_FORMATTERS.contains(&f))
    {
        let _ = writeln!(out, "{}", "=".repeat(20));
        let _ = out.flush();
        let mut o = std::io::stdout().lock();
        let _ = o.write_all(&src);
        let _ = o.flush();
    }

    let outcome = RunOutcome {
        aborting: false,
        all_passed,
        errors: errors.len(),
        diffs: 0,
        todo_audit: None,
    };
    let code = status::run_status(opts, &outcome);
    print_suggestions(opts, &ctx.store, pwd_config, &mut out);
    let _ = out.flush();
    code
}

fn print_suggestions(opts: &Options, store: &ConfigStore, pwd: &Config, out: &mut StdStream) {
    let text = commands::suggest_extensions(opts, store, pwd);
    if !text.is_empty() {
        let _ = out.write_all(text.as_bytes());
    }
}

fn formatter_pluralize(n: usize, thing: &str) -> String {
    if n == 1 {
        format!("1 {thing}")
    } else {
        format!("{n} {thing}s")
    }
}

/// `Runner#mark_as_safe_by_config?` on the default configuration.
fn default_safe(store: &ConfigStore, cop: &str) -> bool {
    static DEFAULT: std::sync::OnceLock<Option<Config>> = std::sync::OnceLock::new();
    safe_in(
        DEFAULT.get_or_init(|| store.default_config().ok()).as_ref(),
        cop,
    )
}

/// `Safe` and `SafeAutoCorrect` of `cop` in `config` (default `true`).
fn safe_in(config: Option<&Config>, cop: &str) -> bool {
    let Some(d) = config else {
        return true;
    };
    match d.get(cop) {
        Some(Value::Hash(h)) => {
            let get = |k: &str| crate::config::value::hget(h, k).is_none_or(Value::truthy);
            get("Safe") && get("SafeAutoCorrect")
        }
        _ => true,
    }
}

fn print_stats(
    pool: &Pool,
    wall: std::time::Duration,
    bridge_us: u64,
    threads: usize,
    files: usize,
    (startup_s, discovery_s): (f64, f64),
) {
    let st = &pool.stats;
    let busy = st.busy_us.load(Ordering::Relaxed) as f64 / 1e6;
    let wall_s = wall.as_secs_f64();
    let share = if wall_s > 0.0 {
        busy / (wall_s * threads.max(1) as f64) * 100.0
    } else {
        0.0
    };
    eprint_str(&format!(
        "rubocop-native stats: {files} files, wall {wall_s:.3}s; bridge: {} workers started, first worker ready after {:.3}s, {} requests, {:.3}s in bridge calls ({:.1}% of {threads} threads' wall time, {:.3}s attributed to files)\n",
        st.workers_started.load(Ordering::Relaxed),
        st.first_boot_us.load(Ordering::Relaxed) as f64 / 1e6,
        st.requests.load(Ordering::Relaxed),
        busy,
        share,
        bridge_us as f64 / 1e6,
    ));
    eprint_str(&format!(
        "rubocop-native stats: start-up {startup_s:.3}s before the first file (file discovery {discovery_s:.3}s); {threads} threads, {} cores\n",
        std::thread::available_parallelism().map_or(0, |n| n.get()),
    ));
    let sec = |a: &std::sync::atomic::AtomicU64| a.load(Ordering::Relaxed) as f64 / 1e6;
    let (wait, rpc, parse, cops, convert) = (
        sec(&st.wait_us),
        sec(&st.rpc_us),
        sec(&st.parse_us),
        sec(&st.cops_us),
        sec(&st.convert_us),
    );
    eprint_str(&format!(
        "rubocop-native stats: bridge split: waiting for a worker {wait:.3}s, registering configs and cops {:.3}s, inspect round trips {rpc:.3}s (worker: parse {parse:.3}s, cops {cops:.3}s, convert {convert:.3}s; pipe and codec {:.3}s)\n",
        (busy - wait - rpc).max(0.0),
        rpc - parse - cops - convert,
    ));
}

#[allow(dead_code)]
fn _assert_sync() {
    fn is_sync<T: Sync>() {}
    is_sync::<RunCtx>();
}
