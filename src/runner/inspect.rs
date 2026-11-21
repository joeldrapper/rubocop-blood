//! One file through the pipeline: `Runner#file_offenses` without the result
//! cache or autocorrection.
//!
//! 1. Read the source and resolve its config.
//! 2. Parse with Prism; build the `CommentConfig`.
//! 3. Pick the cops (`Team#roundup_relevant_cops`): the config's team plus
//!    cops opted in by `# rubocop:enable`. Native cops run here; the rest go
//!    to one bridge request. A file Prism rejects (or can't decode) goes to
//!    the bridge with every cop, so upstream's own parser decides; a file
//!    the worker's parser rejects keeps only the worker's offenses
//!    (`Lint/Syntax`), as upstream runs no other cop on it.
//! 4. `Severity`/`AutoCorrect` overrides for Rust's offenses; annotation of
//!    every message; directives mark disabled offenses. For a file a plugin
//!    turns into Ruby (rubocop-md), the directives are re-read from the Ruby
//!    the worker returns (`processed`).
//! 5. `Lint/RedundantCopDisableDirective`, then drop disabled offenses and
//!    sort as upstream (`Offense#<=>`).

use super::annotate::{Annotator, apply_overrides};
use super::processed::LineMap;
use super::selection::{ConfigPlan, FileDirectiveConfig, REDUNDANT_DIRECTIVE_COP};
use super::{Fatal, RunCtx};
use crate::cops::FileContext;
use crate::directives::{self, Comment, CommentConfig, NEG_INF, POS_INF, RedundantOptions};
use crate::offense::Offense;
use crate::source::SourceFile;
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

/// What one file contributes to the report.
pub struct FileReport {
    pub path: PathBuf,
    pub source: Arc<SourceFile>,
    /// Sorted, disabled ones dropped unless `--display-suppressed`.
    pub offenses: Vec<Offense>,
    /// `Runner#errors` / `#warnings` of this file, uncolored.
    pub errors: Vec<String>,
    pub warnings: Vec<String>,
    /// What upstream prints on stderr while inspecting the file (directive
    /// warnings, cop errors), already colored.
    pub stderr: String,
    /// What upstream prints on stdout while inspecting it (`--debug`).
    pub stdout: String,
    pub fatal: Option<Fatal>,
    /// Time spent waiting for the bridge (µs).
    pub bridge_us: u64,
}

impl FileReport {
    fn new(path: &Path) -> FileReport {
        FileReport {
            path: path.to_path_buf(),
            source: Arc::new(SourceFile::from_bytes(path.to_path_buf(), vec![])),
            offenses: vec![],
            errors: vec![],
            warnings: vec![],
            stderr: String::new(),
            stdout: String::new(),
            fatal: None,
            bridge_us: 0,
        }
    }
}

fn path_str(p: &Path) -> String {
    p.to_string_lossy().into_owned()
}

pub fn inspect_file(ctx: &RunCtx, path: &Path) -> FileReport {
    let mut rep = FileReport::new(path);
    if ctx.debug {
        rep.stdout
            .push_str(&format!("Scanning {}\n", path.display()));
    }
    let config = match ctx.store.for_file(path) {
        Ok(c) => c,
        Err(e) => {
            rep.fatal = Some(Fatal::config(&e));
            return rep;
        }
    };
    let plan = ctx.plans.get(&config, &ctx.sel);
    let src = match &ctx.stdin {
        Some(bytes) => SourceFile::from_bytes(path.to_path_buf(), bytes.clone()),
        None => match SourceFile::read(path) {
            Ok(s) => s,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                rep.fatal = Some(Fatal::error(format!(
                    "No such file or directory: {}",
                    path.display()
                )));
                return rep;
            }
            Err(e) => {
                rep.fatal = Some(Fatal::error(e.to_string()));
                return rep;
            }
        },
    };
    let src = Arc::new(src);
    rep.source = src.clone();
    inspect_source(ctx, &plan, path, &src, &mut rep);
    rep
}

/// Reports a cop error the way upstream's `Runner` does
/// (`ErrorWithAnalyzedFileLocation`): a red stderr line and the end-of-run
/// summary entry, or under `-d` the exception and its backtrace on stdout.
#[allow(clippy::too_many_arguments)]
fn report_cop_error(
    ctx: &RunCtx,
    rep: &mut FileReport,
    cop: &str,
    pstr: &str,
    line: Option<u64>,
    column: Option<u64>,
    class: &str,
    message: &str,
    backtrace: &[String],
) {
    let mut location = pstr.to_string();
    if let Some(l) = line {
        location.push_str(&format!(":{l}"));
    }
    if let Some(c) = column {
        location.push_str(&format!(":{c}"));
    }
    let msg = format!("An error occurred while {cop} cop was inspecting {location}.");
    rep.stderr.push_str(&ctx.red(&msg));
    rep.stderr.push('\n');
    if ctx.debug {
        rep.stdout.push_str(&format!(
            "{class}: {message} ({class})\n{}\n",
            backtrace.join("\n")
        ));
    } else {
        rep.stderr
            .push_str("To see the complete backtrace run rubocop -d.\n");
    }
    rep.errors.push(msg);
}

fn inspect_source(
    ctx: &RunCtx,
    plan: &ConfigPlan,
    path: &Path,
    src: &SourceFile,
    rep: &mut FileReport,
) {
    let config = &plan.config;
    let pstr = path_str(path);
    let decodable = src.encoding_error().is_none();
    let parse = ruby_prism::parse(&src.raw);
    let prism_ok = decodable && parse.errors().next().is_none();
    let dcfg = FileDirectiveConfig {
        plan,
        sel: &ctx.sel,
        path,
    };

    // Directives. Upstream has no comments for a file it can't decode.
    let mut cc = if decodable {
        let comments = directives::comments(&parse);
        match CommentConfig::new(&src.raw, &parse, &comments, &pstr, &*plan.index, &dcfg) {
            Ok(cc) => Some(cc),
            Err(e) => {
                rep.fatal = Some(Fatal::error(e.message));
                return;
            }
        }
    } else {
        None
    };
    let empty = HashSet::new();
    let opt_in = cc.as_ref().map_or(&empty, |c| c.opt_in_cops());
    let standby = plan.standby_opt_ins(opt_in);

    // Split the team between native cops and the bridge.
    let mut native: Vec<&str> = vec![];
    let mut bridged: Vec<String> = vec![];
    for name in plan.enabled.iter().chain(standby.iter()) {
        if name == REDUNDANT_DIRECTIVE_COP {
            continue;
        }
        if prism_ok && plan.native(name).is_some() {
            native.push(name);
        } else {
            bridged.push(name.clone());
        }
    }

    let mut offenses: Vec<Offense> = vec![];
    let mut valid = prism_ok;
    let mut processed = None;
    if !bridged.is_empty() {
        let set = plan.cop_set(bridged);
        let t0 = Instant::now();
        let disabled = cc
            .as_ref()
            .filter(|_| !ctx.ignore_disable_comments)
            .map(disabled_ranges);
        let result = ctx.pool.inspect(path, &src.raw, plan.doc(), &set, disabled);
        rep.bridge_us += t0.elapsed().as_micros() as u64;
        if let Some(f) = result.failure {
            let msg = format!("An error occurred while inspecting {pstr} in the Ruby bridge: {f}.");
            rep.stderr.push_str(&ctx.red(&msg));
            rep.stderr.push('\n');
            rep.errors.push(msg);
        }
        if !result.unknown_cops.is_empty() && ctx.debug {
            rep.stdout.push_str(&format!(
                "Bridge does not know: {}\n",
                result.unknown_cops.join(", ")
            ));
        }
        for d in &result.diagnostics {
            let mut location = pstr.clone();
            if let Some(l) = d.line {
                location.push_str(&format!(":{l}"));
            }
            if let Some(c) = d.column {
                location.push_str(&format!(":{c}"));
            }
            if d.kind == "warning" {
                let msg = format!("{} (from file: {location})", d.message);
                rep.stderr.push_str(&ctx.yellow(&msg));
                rep.stderr.push('\n');
                rep.warnings.push(msg);
            } else {
                report_cop_error(
                    ctx,
                    rep,
                    &d.cop,
                    &pstr,
                    d.line,
                    d.column,
                    &d.class,
                    &d.message,
                    &d.backtrace,
                );
            }
        }
        valid = result.valid.unwrap_or(prism_ok);
        processed = result.processed;
        for b in result.offenses {
            let mut o = b.offense;
            let cop_config = plan.badge_config(&o.cop_name);
            o.message = Annotator {
                config,
                cop_name: &o.cop_name,
                cop_config: &cop_config,
                opts: &ctx.annotate,
            }
            .annotate(&o.message);
            offenses.push(o);
        }
    }

    // Native cops, unless upstream's parser rejects the file.
    if prism_ok && valid {
        let mut fctx = FileContext::new(path, src, &parse, config);
        // Upstream's cops read `processed_source.comment_config` even under
        // `--ignore-disable-comments`. Autocorrection is not supported yet
        // (milestone 2), so `autocorrect` stays false.
        fctx.comment_config = cc.as_ref();
        fctx.ignore_disable_comments = ctx.ignore_disable_comments;
        for name in native {
            let opted_in = cc.as_ref().is_some_and(|c| c.cop_opted_in(name));
            if !config.cop_relevant_file(name, path) {
                continue;
            }
            if !opted_in
                && !(config.cop_supports_target_ruby(name)
                    && config.cop_supports_target_rails(name))
            {
                continue;
            }
            let Some(cop) = plan.native(name) else {
                continue;
            };
            let cop_config = plan.badge_config(name);
            for mut o in cop.investigate(&fctx) {
                let mut warns = vec![];
                apply_overrides(&mut o, &cop_config, ctx.editor_mode, &mut |w| warns.push(w));
                for w in warns {
                    rep.stderr.push_str(&ctx.red(&w));
                    rep.stderr.push('\n');
                }
                o.message = Annotator {
                    config,
                    cop_name: name,
                    cop_config: &cop_config,
                    opts: &ctx.annotate,
                }
                .annotate(&o.message);
                offenses.push(o);
            }
            for e in fctx.errors.take() {
                report_cop_error(
                    ctx,
                    rep,
                    e.cop,
                    &pstr,
                    e.line,
                    e.column,
                    &e.class,
                    &e.message,
                    &[],
                );
            }
        }
    }

    // `offenses_by_iteration.flatten.uniq`: `Offense#==` compares line,
    // column, cop name, message and severity, so of offenses that differ
    // only in where they end the first one stays.
    let mut seen = HashSet::new();
    offenses.retain(|o| {
        seen.insert((
            o.global,
            o.begin,
            o.cop_name.clone(),
            o.message.clone(),
            o.severity,
        ))
    });

    // The directives of a preprocessed file are those of its Ruby.
    let dir_src: &[u8] = processed.as_ref().map_or(&src.raw, |p| &p.source);
    let line_map = processed
        .as_ref()
        .map(|p| LineMap::new(&src.raw, &p.source));
    if let Some(p) = &processed
        && decodable
    {
        let pparse = ruby_prism::parse(&p.source);
        let comments: Vec<Comment> = p
            .comments
            .iter()
            .map(|&(begin, end)| Comment { begin, end })
            .collect();
        let tokens = directives::comments(&pparse);
        match CommentConfig::with_token_comments(
            &p.source,
            &pparse,
            &comments,
            &tokens,
            &pstr,
            &*plan.index,
            &dcfg,
        ) {
            Ok(c) => cc = Some(c),
            Err(e) => {
                rep.fatal = Some(Fatal::error(e.message));
                return;
            }
        }
    }
    if let Some(cc) = &cc {
        for w in cc.warnings() {
            rep.stderr
                .push_str(&format!("{}: Warning: {w}\n", ctx.smart_path(&pstr)));
        }
    }
    let to_dir = |off: usize| line_map.as_ref().map_or(off, |m| m.to_processed(off));

    // Disable directives (`Cop::Base#enabled_lines?`).
    if let Some(cc) = &cc
        && !ctx.ignore_disable_comments
    {
        for o in &mut offenses {
            let (begin, end) = (to_dir(o.begin), to_dir(o.end));
            let disabled = if o.global {
                !cc.cop_enabled_at_line(&o.cop_name, 0)
            } else {
                cc.offense_disabled(&o.cop_name, begin, end)
            };
            if disabled {
                o.disabled = true;
                o.edits.clear();
                if !o.global {
                    o.justification = cc.suppression_reason(&o.cop_name, begin, end);
                }
            }
        }
    }
    sort(&mut offenses, src);

    // `Runner#add_redundant_disables`.
    if let Some(cc) = &cc {
        let ropts = RedundantOptions {
            only: ctx.sel.registry.only.is_some(),
            except: ctx.sel.except.clone(),
            ignore_disable_comments: ctx.ignore_disable_comments,
        };
        if directives::redundant_check_runs(cc, &dcfg, &ropts, valid) {
            let moved: Vec<Offense>;
            let seen = match &line_map {
                Some(_) => {
                    moved = offenses
                        .iter()
                        .map(|o| {
                            let mut o = o.clone();
                            (o.begin, o.end) = (to_dir(o.begin), to_dir(o.end));
                            o
                        })
                        .collect();
                    &moved
                }
                None => &offenses,
            };
            let res =
                directives::redundant_disables(dir_src, cc, &*plan.index, &dcfg, &ropts, seen);
            let cop_config = plan.badge_config(REDUNDANT_DIRECTIVE_COP);
            for d in res.offenses {
                let mut o = d.offense;
                if let Some(m) = &line_map {
                    (o.begin, o.end) = (m.to_raw(o.begin), m.to_raw(o.end));
                    for e in &mut o.edits {
                        (e.begin, e.end) = (m.to_raw(e.begin), m.to_raw(e.end));
                    }
                }
                o.disabled = d.disabled;
                let mut warns = vec![];
                apply_overrides(&mut o, &cop_config, ctx.editor_mode, &mut |w| warns.push(w));
                for w in warns {
                    rep.stderr.push_str(&ctx.red(&w));
                    rep.stderr.push('\n');
                }
                if o.disabled {
                    o.edits.clear();
                }
                o.message = Annotator {
                    config,
                    cop_name: REDUNDANT_DIRECTIVE_COP,
                    cop_config: &cop_config,
                    opts: &ctx.annotate,
                }
                .annotate(&o.message);
                offenses.push(o);
            }
            if res.error.is_some() {
                let msg = format!(
                    "An error occurred while {REDUNDANT_DIRECTIVE_COP} cop was inspecting {pstr}."
                );
                rep.stderr.push_str(&ctx.red(&msg));
                rep.stderr
                    .push_str("\nTo see the complete backtrace run rubocop -d.\n");
                rep.errors.push(msg);
            }
        }
    }
    if !ctx.display_suppressed {
        offenses.retain(|o| !o.disabled);
    }
    sort(&mut offenses, src);
    rep.offenses = offenses;
}

/// `Offense#<=>`: line, column, cop name, message, severity.
fn sort(offenses: &mut [Offense], src: &SourceFile) {
    let idx = src.line_index();
    let key = |o: &Offense| {
        if o.global {
            (1usize, 0usize)
        } else {
            idx.line_col(o.begin)
        }
    };
    offenses.sort_by(|a, b| {
        key(a)
            .cmp(&key(b))
            .then_with(|| a.cop_name.cmp(&b.cop_name))
            .then_with(|| a.message.cmp(&b.message))
            .then_with(|| a.severity.cmp(&b.severity))
    });
}

/// The file's disabled line ranges for the bridge (`disabled` in the inspect
/// request): every cop's, since cops ask about other cops' lines too.
fn disabled_ranges(cc: &CommentConfig) -> serde_json::Value {
    let line = |l: i64| (l != NEG_INF && l != POS_INF).then_some(l);
    serde_json::Value::Object(
        cc.cop_disabled_line_ranges()
            .iter()
            .map(|(cop, ranges)| {
                let list = ranges
                    .iter()
                    .map(|r| serde_json::json!([line(r.begin), line(r.end)]))
                    .collect();
                (cop.clone(), serde_json::Value::Array(list))
            })
            .collect(),
    )
}
