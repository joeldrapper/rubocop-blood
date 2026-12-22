//! One file through the pipeline: `Runner#file_offenses` without the result
//! cache.
//!
//! The file goes through `do_inspection_loop`: each pass is
//! `Team#investigate_with_corrector` on the current source. With
//! autocorrect, the correcting cops (native and bridged) run first; their
//! correctors are collated in team order (`correct.rs`) and, if anything
//! changed, the corrected source is inspected again, keeping only the
//! corrected offenses of the pass before, until a pass corrects nothing
//! (or the source repeats: an infinite loop). Without autocorrect that is
//! one pass. The steps of a pass:
//!
//! 1. Read the source and resolve its config.
//! 2. Parse with Prism; build the `CommentConfig`.
//! 3. Pick the cops (`Team#roundup_relevant_cops`): the config's team plus
//!    cops opted in by `# rubocop:enable`. Native cops run here; the rest go
//!    to one bridge request. A file Prism rejects (or can't decode) goes to
//!    the bridge with every cop, so upstream's own parser decides; a file
//!    the worker's parser rejects keeps only the worker's offenses
//!    (`Lint/Syntax`), as upstream runs no other cop on it. When upstream's
//!    parser is Prism and every cop but `Lint/Syntax` is native, a file
//!    Prism parses cleanly at the target version skips the bridge; and when
//!    every cop is a core one, a file Prism rejects at the target version
//!    gets `Lint/Syntax`'s offenses from Prism's errors
//!    (`cops::lint_syntax`) and skips the bridge too. At targets 2.7 to
//!    3.2, where upstream parses with the Parser gem, a file `old_syntax`
//!    finds that gem accepts skips the bridge as well.
//! 4. `Severity`/`AutoCorrect` overrides for Rust's offenses; annotation of
//!    every message; directives mark disabled offenses. For a file a plugin
//!    turns into Ruby (rubocop-md), the directives are re-read from the Ruby
//!    the worker returns (`processed`).
//! 5. On the last pass, `Lint/RedundantCopDisableDirective`
//!    (`Runner#add_redundant_disables`; when it corrects, the corrected
//!    source goes through the loop once more). Then drop disabled offenses
//!    and sort as upstream (`Offense#<=>`).

use super::annotate::{Annotator, apply_overrides};
use super::correct::{self, CopCorrection};
use super::processed::LineMap;
use super::selection::{
    ConfigPlan, FileDirectiveConfig, PlanCop, REDUNDANT_DIRECTIVE_COP, SYNTAX_COP,
};
use super::{Fatal, RunCtx};
use crate::cops::FileContext;
use crate::cops::mixins::variable_force::JOINING_COPS;
use crate::corrector::Corrector;
use crate::directives::{self, Comment, CommentConfig, NEG_INF, POS_INF, RedundantOptions};
use crate::offense::{Edit, Effect, Offense, Severity};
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
    /// `--stdin` with autocorrect: the source after correction, which
    /// upstream prints after the report.
    pub corrected_stdin: Option<Vec<u8>>,
    /// Autocorrect changed the file: `source` is to be written back. The
    /// runner writes it when it takes the report, in target order, so that
    /// a run that stops early (`--fail-fast`, an exception) leaves the files
    /// after it as upstream's serial run does.
    pub write_back: bool,
    /// The runner may put the file back for later if it needs a Ruby
    /// worker and none is free ([`inspect_file`]).
    may_defer: bool,
    /// It did: this report is to be dropped and the file inspected again.
    pub deferred: bool,
}

impl FileReport {
    /// `Runner#process_file` writing the corrected source; a failure is
    /// fatal.
    pub fn write_back(&mut self) {
        if !std::mem::take(&mut self.write_back) {
            return;
        }
        if let Err(e) = correct::replace_file_contents(&self.path, &self.source.raw) {
            let msg = format!("{}: {e}", self.path.display());
            self.fatal = Some(Fatal::error(msg));
        }
    }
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
            corrected_stdin: None,
            write_back: false,
            may_defer: false,
            deferred: false,
        }
    }
}

fn path_str(p: &Path) -> String {
    p.to_string_lossy().into_owned()
}

/// Inspects one file. With `may_defer`, a file that needs a Ruby worker
/// while none is free comes back `deferred` instead of waiting for one, so
/// the thread can inspect native files while workers boot or are busy; the
/// runner inspects it again at the end, without `may_defer`.
pub fn inspect_file(ctx: &RunCtx, path: &Path, may_defer: bool) -> FileReport {
    let mut rep = FileReport::new(path);
    rep.may_defer = may_defer;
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
                rep.fatal = Some(Fatal {
                    spelled: true,
                    ..Fatal::error(format!(
                        "No such file or directory: {}",
                        crate::rstring::os_text(path.as_os_str())
                    ))
                });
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
    file_offenses(ctx, &plan, path, src, &mut rep);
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

/// `Runner#file_offenses` (and `process_file`'s rescue of an infinite
/// correction loop), then the write `finalize_corrections` does.
fn file_offenses(
    ctx: &RunCtx,
    plan: &ConfigPlan,
    path: &Path,
    src: Arc<SourceFile>,
    rep: &mut FileReport,
) {
    let Some(first) = inspection_loop(ctx, plan, path, src, rep, true) else {
        return;
    };
    let mut changed = first.changed;
    let mut source = first.source.clone();
    let mut offenses = first.offenses;
    let mut infinite = first.infinite;
    if infinite.is_none() {
        // `add_redundant_disables`: its offenses join the loop's; when it
        // corrected, the corrected source goes through the loop again and
        // only the corrected offenses from before are kept.
        offenses.extend(first.redundant);
        if let Some(rc) = first.redundant_corrector {
            changed = true;
            let next = Arc::new(SourceFile::from_bytes(
                path.to_path_buf(),
                correct::corrected_source(&source, &rc),
            ));
            let Some(second) = inspection_loop(ctx, plan, path, next, rep, false) else {
                return;
            };
            changed |= second.changed;
            source = second.source.clone();
            if second.infinite.is_some() {
                offenses = second.offenses;
                infinite = second.infinite;
            } else {
                offenses.retain(Offense::is_corrected);
                offenses = union(offenses, second.offenses, &source);
            }
        }
    }
    if let Some(msg) = infinite {
        // `process_file`: the error, and the offenses so far as they are.
        rep.stderr.push_str(&ctx.red(&msg));
        rep.stderr.push('\n');
        rep.errors.push(msg);
    } else if !ctx.display_suppressed {
        offenses.retain(|o| !o.disabled);
    }
    sort(&mut offenses, &source);
    rep.offenses = offenses;
    rep.source = source.clone();
    if plan.autocorrect.is_some() {
        if ctx.stdin.is_some() {
            rep.corrected_stdin = Some(source.raw.clone());
        } else if changed {
            rep.write_back = true;
        }
    }
}

/// What `do_inspection_loop` leaves.
struct LoopOut {
    /// `offenses_by_iteration.flatten.uniq`.
    offenses: Vec<Offense>,
    /// The source of the last pass.
    source: Arc<SourceFile>,
    /// A pass corrected the source.
    changed: bool,
    /// `InfiniteCorrectionLoop#message`, when the loop ended in one.
    infinite: Option<String>,
    /// `Lint/RedundantCopDisableDirective` on the last pass, and its
    /// corrections.
    redundant: Vec<Offense>,
    redundant_corrector: Option<Corrector>,
}

/// `Runner#do_inspection_loop` / `iterate_until_no_changes`. `None` on a
/// fatal error (in `rep`).
fn inspection_loop(
    ctx: &RunCtx,
    plan: &ConfigPlan,
    path: &Path,
    src: Arc<SourceFile>,
    rep: &mut FileReport,
    with_redundant: bool,
) -> Option<LoopOut> {
    let mut by_iteration: Vec<Vec<Offense>> = vec![];
    let mut seen: Vec<Arc<SourceFile>> = vec![];
    let mut current = src;
    let mut out = LoopOut {
        offenses: vec![],
        source: current.clone(),
        changed: false,
        infinite: None,
        redundant: vec![],
        redundant_corrector: None,
    };
    loop {
        // `check_for_infinite_loop`: a source seen before.
        let repeat = seen.iter().position(|s| s.raw == current.raw);
        let start = match repeat {
            Some(i) => Some(i),
            None if seen.len() >= correct::MAX_ITERATIONS => Some(by_iteration.len() - 1),
            None => None,
        };
        if let Some(start) = start {
            // Upstream's iteration lists its offenses cop by cop, in the
            // Commissioner's (team) order, where a pass's are sorted by
            // position; an opted-in standby cop comes after the team.
            let team = |name: &str| plan.enabled.iter().position(|n| n == name);
            let cops: Vec<Vec<String>> = by_iteration
                .iter()
                .map(|it| {
                    let mut names: Vec<String> = it.iter().map(|o| o.cop_name.clone()).collect();
                    names.sort_by_key(|n| team(n).unwrap_or(usize::MAX));
                    names
                })
                .collect();
            let pstr = current.path.to_string_lossy();
            out.infinite = Some(correct::infinite_loop_message(&pstr, &cops, start));
            break;
        }
        seen.push(current.clone());
        // `inspect_and_correct`: the offenses that weren't corrected will
        // be found again.
        if let Some(last) = by_iteration.last_mut() {
            last.retain(Offense::is_corrected);
        }
        let prior: Vec<&Offense> = by_iteration.iter().flatten().collect();
        let Some(p) = pass(ctx, plan, path, &current, rep, with_redundant, &prior) else {
            // An exception: `do_inspection_loop`'s `ensure`
            // (`finalize_corrections`) still writes the source the failing
            // pass inspected when an earlier pass corrected it, and the
            // second loop starts from a source `add_redundant_disables`
            // already wrote.
            if rep.fatal.is_some()
                && (out.changed || !with_redundant)
                && plan.autocorrect.is_some()
                && ctx.stdin.is_none()
            {
                rep.source = current.clone();
                rep.write_back = true;
            }
            return None;
        };
        by_iteration.push(p.offenses);
        match p.corrector {
            Some(c) => {
                out.changed = true;
                current = Arc::new(SourceFile::from_bytes(
                    path.to_path_buf(),
                    correct::corrected_source(&current, &c),
                ));
            }
            None => {
                out.redundant = p.redundant;
                out.redundant_corrector = p.redundant_corrector;
                break;
            }
        }
    }
    let mut flat: Vec<Offense> = by_iteration.into_iter().flatten().collect();
    uniq(&mut flat, &current);
    out.offenses = flat;
    out.source = current;
    Some(out)
}

/// `RuboCop::Markdown::MARKDOWN_EXTENSIONS` (rubocop-md 3.0.0).
const MARKDOWN_EXTENSIONS: &[&str] = &[
    "md", "livemd", "markdown", "mdown", "mdwn", "mkd", "mkdn", "mkdown", "ronn", "scd", "workbook",
];

/// Whether upstream reads `path` as a Markdown document: rubocop-md is
/// loaded (it patches `ProcessedSource` for the whole process) and
/// `Markdown.markdown_file?` (`File.extname`, case-sensitive).
fn markdown_document(plan: &ConfigPlan, path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| MARKDOWN_EXTENSIONS.contains(&e))
        && plan.config.extension_loaded("rubocop-md")
}

/// The `NoMethodError` rubocop-md's `Document#corrected_source` raises on a
/// replacement of class `class` (`Preprocess.restore!` calls `gsub!` on
/// it), as `CLI#run` prints it: the message, then the backtrace from the
/// raise up to `Runner#inspect_file` (rubocop-md 3.0.0, rubocop 1.92.3).
fn markdown_object_crash(plan: &ConfigPlan, class: &str) -> Fatal {
    let mut message = format!("undefined method `gsub!' for an instance of {class}");
    if let (Some(md), Some(rc)) = (
        plan.config.gem_dir("rubocop-md"),
        plan.config.gem_dir("rubocop"),
    ) {
        for frame in [
            format!("{md}/lib/rubocop/markdown/preprocess.rb:25:in `restore!'"),
            format!("{md}/lib/rubocop/markdown/document.rb:44:in `block in corrected_source'"),
            format!("{md}/lib/rubocop/markdown/document.rb:42:in `each'"),
            format!("{md}/lib/rubocop/markdown/document.rb:42:in `corrected_source'"),
            format!("{md}/lib/rubocop/markdown/rubocop_ext.rb:100:in `rewrite'"),
            format!("{rc}/lib/rubocop/cop/team.rb:170:in `autocorrect'"),
            format!("{rc}/lib/rubocop/cop/team.rb:136:in `investigate_fragments'"),
            format!("{rc}/lib/rubocop/runner.rb:579:in `inspect_file'"),
        ] {
            message.push('\n');
            message.push_str(&frame);
        }
    }
    Fatal {
        message,
        red: false,
        spelled: false,
    }
}

/// The `Encoding::CompatibilityError` `TreeRewriter#process` raises in
/// `Array#join` ([`correct::rewrite_encoding_error`]), as `CLI#run` prints
/// it: the message, then the backtrace up to `Runner#inspect_file`
/// (parser 3.3.14.0, rubocop 1.92.3), like [`markdown_object_crash`].
fn rewrite_encoding_crash(plan: &ConfigPlan, mut message: String) -> Fatal {
    if let (Some(parser), Some(rc)) = (
        plan.config.gem_dir("parser"),
        plan.config.gem_dir("rubocop"),
    ) {
        for frame in [
            format!("{parser}/lib/parser/source/tree_rewriter.rb:262:in `join'"),
            format!("{parser}/lib/parser/source/tree_rewriter.rb:262:in `process'"),
            format!("{rc}/lib/rubocop/cop/team.rb:170:in `autocorrect'"),
            format!("{rc}/lib/rubocop/cop/team.rb:136:in `investigate_fragments'"),
            format!("{rc}/lib/rubocop/runner.rb:579:in `inspect_file'"),
        ] {
            message.push('\n');
            message.push_str(&frame);
        }
    }
    Fatal {
        message,
        red: false,
        spelled: false,
    }
}

/// `Offense#==` (`COMPARISON_ATTRIBUTES`): line, column, cop name, message,
/// severity, each offense located in the source it was found in.
fn identity(o: &Offense, default: &SourceFile) -> (usize, usize, String, String, Severity) {
    let (line, col) = position(o, default);
    (line, col, o.cop_name.clone(), o.message.clone(), o.severity)
}

fn position(o: &Offense, default: &SourceFile) -> (usize, usize) {
    if o.global {
        (1, 0)
    } else {
        o.source
            .as_deref()
            .unwrap_or(default)
            .line_index()
            .line_col(o.begin)
    }
}

/// `Array#uniq`: the first of equal offenses stays.
fn uniq(offenses: &mut Vec<Offense>, default: &SourceFile) {
    let mut seen = HashSet::new();
    offenses.retain(|o| seen.insert(identity(o, default)));
}

/// `Array#|`.
fn union(mut left: Vec<Offense>, right: Vec<Offense>, default: &SourceFile) -> Vec<Offense> {
    left.extend(right);
    uniq(&mut left, default);
    left
}

/// One pass's results.
struct PassOut {
    offenses: Vec<Offense>,
    /// The team's corrector, when it corrects anything.
    corrector: Option<Corrector>,
    redundant: Vec<Offense>,
    redundant_corrector: Option<Corrector>,
}

/// The correction a native offense carries, as a corrector.
fn offense_corrector(o: &Offense, len: usize) -> Option<Corrector> {
    if let Some(c) = &o.corrector {
        return Some(c.clone());
    }
    let mut c = Corrector::new(len);
    for e in &o.edits {
        if matches!(
            e.replacement_json,
            Some(crate::offense::ReplacementJson::Object(_))
        ) {
            return None;
        }
        c.replace(e.begin, e.end, e.replacement.clone()).ok()?;
    }
    Some(c)
}

/// Performs the side effects of the correcting cops' offenses
/// ([`Offense::effect`]). One that fails raises in upstream's corrector
/// block, inside `add_offense`: the offense is not added, and the cop
/// error is reported without a location.
fn apply_effects(ctx: &RunCtx, path: &Path, offenses: &mut Vec<Offense>, rep: &mut FileReport) {
    let pstr = path_str(path);
    offenses.retain(|o| match o.effect {
        None => true,
        Some(Effect::ChmodPlusX) => match chmod_plus_x(path) {
            Ok(()) => true,
            Err((class, message)) => {
                report_cop_error(
                    ctx,
                    rep,
                    &o.cop_name,
                    &pstr,
                    None,
                    None,
                    &class,
                    &message,
                    &[],
                );
                false
            }
        },
    });
}

/// `FileUtils.chmod('+x', path)`: the mode (`& 07777`) gains 0o111.
/// `Err` holds the exception's class and message.
#[cfg(unix)]
fn chmod_plus_x(path: &Path) -> Result<(), (String, String)> {
    use std::os::unix::fs::PermissionsExt;
    let fail = |e: std::io::Error| {
        let class = match e.raw_os_error() {
            Some(1) => "Errno::EPERM",
            Some(2) => "Errno::ENOENT",
            Some(13) => "Errno::EACCES",
            Some(30) => "Errno::EROFS",
            _ => "SystemCallError",
        };
        let what = e.to_string();
        let what = what.split(" (os error").next().unwrap_or(&what).to_string();
        (
            class.to_string(),
            format!("{what} @ apply2files - {}", path.display()),
        )
    };
    let mode = std::fs::metadata(path).map_err(fail)?.permissions().mode() & 0o7777;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode | 0o111)).map_err(fail)
}

#[cfg(not(unix))]
fn chmod_plus_x(_path: &Path) -> Result<(), (String, String)> {
    Ok(())
}

/// `Offense#corrections` of a corrector.
fn edits_of(c: &Corrector) -> Vec<Edit> {
    c.as_replacements()
        .into_iter()
        .map(|(begin, end, replacement)| Edit {
            begin,
            end,
            replacement,
            replacement_json: None,
        })
        .collect()
}

/// `Base#enabled_lines?` the way the runner marks disabled offenses.
fn directive_disabled(ctx: &RunCtx, cc: Option<&CommentConfig>, o: &Offense) -> bool {
    let Some(cc) = cc.filter(|_| !ctx.ignore_disable_comments) else {
        return false;
    };
    if o.global {
        !cc.cop_enabled_at_line(&o.cop_name, 0)
    } else {
        cc.offense_disabled(&o.cop_name, o.begin, o.end)
    }
}

/// An offense whose correction clobbered the cop's own earlier ones:
/// upstream's `add_offense` raises `ClobberingError`, which the
/// Commissioner reports as the cop's error (and the offense is lost).
fn clobbered(
    ctx: &RunCtx,
    rep: &mut FileReport,
    cop: &str,
    pstr: &str,
    at: Option<(usize, usize)>,
) {
    // `ErrorWithAnalyzedFileLocation`: the line and column of the node the
    // cop was visiting, when there was one.
    let loc = at.map_or(String::new(), |(l, c)| format!(":{l}:{c}"));
    let msg = format!("An error occurred while {cop} cop was inspecting {pstr}{loc}.");
    rep.stderr.push_str(&ctx.red(&msg));
    rep.stderr
        .push_str("\nTo see the complete backtrace run rubocop -d.\n");
    rep.errors.push(msg);
}

/// Whether the Parser gem's grammar for the target version may read `raw`
/// into a different tree than Prism's, so that native cops would not see
/// what upstream's cops see. The file then runs every cop in the bridge.
///
/// Below Ruby 3.2, Parser reads a numbered parameter followed by a space
/// and `[` (`_1 [0]`) as a call of a method `_1` with an array argument,
/// where Prism (and Parser from 3.2) reads an index into the parameter.
/// A textual match is enough: a false positive only costs a bridge call.
///
/// Under the Parser gem (`parser_whitequark`, at any target version),
/// a constant has an ASCII uppercase initial: a name Prism reads as a
/// constant because it starts with a non-ASCII uppercase letter (`Ñ`,
/// `A::Ñ`, `rescue => Ñ`, `class Ñ`) is an identifier to Parser, a local
/// variable or a method call (or a syntax error). See
/// [`non_ascii_constant`].
///
/// The Parser gem's lexer also starts the data section only at an
/// `__END__` line that no line continuation reaches: after `foo \`, it
/// reads `__END__` as a method call and keeps parsing, where Prism stops.
///
/// And it reads `#$-1` (`$-` and a digit) in a string, symbol, regexp or
/// command as an interpolated global variable, where Prism keeps the text
/// ([`dash_digit_global`]).
fn parser_reads_differently(
    plan: &ConfigPlan,
    raw: &[u8],
    parse: &ruby_prism::ParseResult<'_>,
) -> bool {
    (plan.config.target_ruby_version() < 3.2 && spaced_numbered_param_index(raw))
        || (plan.config.parser_engine() == "parser_whitequark"
            && (non_ascii_constant(raw, parse)
                || continued_end_marker(raw)
                || dash_digit_global(raw)))
}

/// `#$-` and a digit anywhere (in a single-quoted string or a comment too,
/// which only sends a file to the bridge that didn't need it).
fn dash_digit_global(raw: &[u8]) -> bool {
    raw.windows(4)
        .any(|w| w.starts_with(b"#$-") && w[3].is_ascii_digit())
}

/// Whether Prism's tree for `raw` has a constant whose name starts with a
/// non-ASCII character. A name's bytes are in the file's own encoding,
/// and in every encoding a Ruby file may have (ASCII-compatible, UTF-8,
/// Latin-1, Shift_JIS, ...) a non-ASCII character starts with a byte from
/// 0x80 up. Only Prism's constants matter: a name with a non-ASCII initial
/// that Prism calls a local variable or method (`é`) is one to Parser too.
/// The tree, not the text, decides, since such names may be in strings
/// or comments; a file without any byte from 0x80 up has none.
fn non_ascii_constant(raw: &[u8], parse: &ruby_prism::ParseResult<'_>) -> bool {
    if raw.is_ascii() {
        return false;
    }
    let mut finder = NonAsciiConstant { found: false };
    ruby_prism::Visit::visit(&mut finder, &parse.node());
    finder.found
}

/// Looks at every node that names a constant: a constant path's parent,
/// the constant path of a `class` or `module`, a `ConstantPath*WriteNode`'s
/// target and a pattern's or `rescue`'s constant are such nodes too.
struct NonAsciiConstant {
    found: bool,
}

impl NonAsciiConstant {
    fn enter(&mut self, node: &ruby_prism::Node<'_>) {
        if self.found {
            return;
        }
        let name = if let Some(n) = node.as_constant_read_node() {
            Some(n.name())
        } else if let Some(n) = node.as_constant_write_node() {
            Some(n.name())
        } else if let Some(n) = node.as_constant_target_node() {
            Some(n.name())
        } else if let Some(n) = node.as_constant_path_target_node() {
            n.name()
        } else if let Some(n) = node.as_constant_operator_write_node() {
            Some(n.name())
        } else if let Some(n) = node.as_constant_and_write_node() {
            Some(n.name())
        } else {
            node.as_constant_or_write_node().map(|n| n.name())
        };
        self.check(name);
    }

    fn check(&mut self, name: Option<ruby_prism::ConstantId<'_>>) {
        self.found |= name.is_some_and(|n| n.as_slice().first().is_some_and(|&b| b >= 0x80));
    }
}

impl<'pr> ruby_prism::Visit<'pr> for NonAsciiConstant {
    fn visit_branch_node_enter(&mut self, node: ruby_prism::Node<'pr>) {
        self.enter(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: ruby_prism::Node<'pr>) {
        self.enter(&node);
    }

    // A `ConstantPath*WriteNode` visits its target without the enter hooks.
    fn visit_constant_path_node(&mut self, node: &ruby_prism::ConstantPathNode<'pr>) {
        if !self.found {
            self.check(node.name());
            ruby_prism::visit_constant_path_node(self, node);
        }
    }
}

/// An `__END__` line right after a line ending in a backslash.
fn continued_end_marker(raw: &[u8]) -> bool {
    let mut from = 0;
    while let Some(i) = raw[from..]
        .windows(8)
        .position(|w| w == b"\n__END__")
        .map(|i| from + i)
    {
        from = i + 1;
        let rest = &raw[i + 8..];
        let ends_line = rest.is_empty() || rest.starts_with(b"\n") || rest.starts_with(b"\r\n");
        let continued = raw[..i].ends_with(b"\\") || raw[..i].ends_with(b"\\\r");
        if ends_line && continued {
            return true;
        }
    }
    false
}

/// `_1`..`_9` (not part of a longer name), then Parser's horizontal
/// whitespace (space, tab, CR, form feed, vertical tab) or
/// backslash-newlines, then `[`.
fn spaced_numbered_param_index(raw: &[u8]) -> bool {
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80;
    let mut i = 0;
    while let Some(off) = raw[i..].iter().position(|&b| b == b'_') {
        let at = i + off;
        i = at + 1;
        if at > 0 && (word(raw[at - 1]) || matches!(raw[at - 1], b'$' | b'@')) {
            continue;
        }
        if !matches!(raw.get(at + 1), Some(b'1'..=b'9')) {
            continue;
        }
        let mut j = at + 2;
        if raw.get(j).is_some_and(|&b| word(b)) {
            continue;
        }
        let start = j;
        loop {
            match raw.get(j) {
                Some(b' ' | b'\t' | b'\r' | b'\x0c' | b'\x0b') => j += 1,
                Some(b'\\') if raw.get(j + 1) == Some(&b'\n') => j += 2,
                Some(b'\\') if raw.get(j + 1) == Some(&b'\r') && raw.get(j + 2) == Some(&b'\n') => {
                    j += 3
                }
                _ => break,
            }
        }
        if j > start && raw.get(j) == Some(&b'[') {
            return true;
        }
    }
    false
}

/// What upstream's parser (Prism, at the config's target version) makes of
/// a file, when Rust can tell.
enum SyntaxVerdict {
    /// No syntax errors: upstream runs every cop.
    Clean,
    /// Prism's errors, as `Lint/Syntax` reports them (byte ranges into the
    /// raw source): upstream runs no other cop.
    Invalid(Vec<crate::cops::lint_syntax::SyntaxOffense>),
    /// Upstream's parser decides (the bridge), for the reason given (shown
    /// by `RUBOCOP_NATIVE_STATS`).
    Unknown(String),
}

/// Parses the file as upstream's parser does when that is Prism. Only for
/// a plain Ruby file: with a plugin or required feature loaded, only `.rb`
/// files count, since a plugin may turn other files into Ruby first
/// (rubocop-md does).
fn prism_syntax(plan: &ConfigPlan, path: &Path, src: &SourceFile) -> SyntaxVerdict {
    let old_target = match plan.prism_version {
        Some(_) => None,
        None => match old_syntax_target(plan) {
            Ok(t) => Some(t),
            Err(why) => return SyntaxVerdict::Unknown(why.into()),
        },
    };
    let version = plan.prism_version.unwrap_or(ruby_prism::Version::CRuby3_3);
    // Extensions are process-wide and load with each configuration, so a
    // plan made before discovery can't know them; read them now.
    if plan.config.extensions_loaded() && !core_ruby_file(path) {
        return SyntaxVerdict::Unknown("a plugin may preprocess the file".into());
    }
    // Parser's buffer re-encodes a file by its encoding magic comment
    // (`recognize_encoding`: the first line, or the second after a
    // shebang). A comment naming UTF-8 itself (`# encoding: utf-8`, a BOM)
    // changes nothing: the buffer stays the same bytes and Prism gets the
    // same options. Other encodings: `other_encoding_syntax`.
    let raw = &src.raw;
    let utf8 = crate::source::encodings::Encoding::UTF_8;
    match crate::source::encodings::recognize_encoding(raw) {
        Ok(None) => {}
        Ok(Some(e)) if e == utf8 => {}
        Ok(Some(_)) if old_target.is_some() => {
            return SyntaxVerdict::Unknown(
                "the Parser gem reads it in the encoding its magic comment names".into(),
            );
        }
        Ok(Some(e)) => return other_encoding_syntax(version, raw, e),
        Err(_) => {
            return SyntaxVerdict::Unknown("its magic comment names an unknown encoding".into());
        }
    }
    if src.encoding() != utf8 {
        return SyntaxVerdict::Unknown("its source isn't UTF-8".into());
    }
    // Prism parses Parser's `Buffer#source`, with CRLF turned into LF.
    let normalized = src.buffer_source();
    let buffer: &[u8] = normalized.as_ref().map_or(raw, |(b, _)| b);
    // `Prism::Translation::Parser#prism_options` (and rubocop-ast's
    // `PrismParser`): UTF-8 source, `partial_script: true`.
    let opts = ruby_prism::Options::default()
        .version(version)
        .encoding("UTF-8")
        .encoding_locked(true)
        .partial_script(true)
        .build();
    let result = super::profile::time("(Prism parse for Lint/Syntax)", || {
        ruby_prism::parse_with_options(buffer, &opts)
    });
    if let Some(target) = old_target {
        if result.errors().next().is_some() {
            return SyntaxVerdict::Unknown("Prism rejects it at Ruby 3.3".into());
        }
        return match super::old_syntax::required(&result.node(), buffer) {
            Ok(v) if v <= target => regexp_verdict(&result.node(), false),
            Ok(_) => SyntaxVerdict::Unknown("it has syntax newer than the target Ruby".into()),
            Err(why) => SyntaxVerdict::Unknown(why.into()),
        };
    }
    if result.errors().next().is_some() {
        let ruby_version = plan.config.target_ruby_version();
        return match crate::cops::lint_syntax::prism_offenses(buffer, version, ruby_version) {
            Some(mut offenses) if !offenses.is_empty() => {
                if let Some((_, map)) = &normalized {
                    for o in &mut offenses {
                        (o.begin, o.end) = (map[o.begin] as usize, map[o.end] as usize);
                    }
                }
                SyntaxVerdict::Invalid(offenses)
            }
            _ => SyntaxVerdict::Unknown(
                "Prism reports a syntax error the runner can't word natively".into(),
            ),
        };
    }
    regexp_verdict(&result.node(), false)
}

/// The target (see [`super::old_syntax`]) when upstream parses with the
/// Parser gem at a target this runner decides syntax for natively.
fn old_syntax_target(plan: &ConfigPlan) -> Result<u32, &'static str> {
    if plan.config.parser_engine() != "parser_whitequark" {
        return Err("upstream parses with an engine the runner doesn't check");
    }
    let target = super::old_syntax::target(plan.config.target_ruby_version());
    if !(super::old_syntax::OLDEST..33).contains(&target) {
        return Err("upstream parses with the Parser gem at a target the runner doesn't check");
    }
    Ok(target)
}

/// `Clean` unless [`RegexpCheck`] doubts a regexp or symbol in the tree.
fn regexp_verdict(node: &ruby_prism::Node<'_>, binary: bool) -> SyntaxVerdict {
    let mut check = RegexpCheck {
        doubt: None,
        binary,
    };
    ruby_prism::Visit::visit(&mut check, node);
    match check.doubt {
        None => SyntaxVerdict::Clean,
        Some(why) => SyntaxVerdict::Unknown(why.into()),
    }
}

/// `Lint/Syntax`'s offenses on a file Prism rejects, when the team runs it
/// on the file (`Team#roundup_relevant_cops`): severity `fatal` whatever
/// the config says (`Lint::Syntax#find_severity`), annotated as any
/// offense.
fn syntax_offenses_of(
    ctx: &RunCtx,
    plan: &ConfigPlan,
    path: &Path,
    cc: Option<&CommentConfig>,
    order: &[usize],
    errors: Vec<crate::cops::lint_syntax::SyntaxOffense>,
) -> Vec<Offense> {
    let config = &plan.config;
    let opted_in = cc.is_some_and(|c| c.cop_opted_in(SYNTAX_COP));
    let runs = plan
        .cop(SYNTAX_COP)
        .is_some_and(|c| order[c.ix] != usize::MAX)
        && config.cop_relevant_file(SYNTAX_COP, path)
        && (opted_in
            || (config.cop_supports_target_ruby(SYNTAX_COP)
                && config.cop_supports_target_rails(SYNTAX_COP)));
    if !runs {
        return vec![];
    }
    let cop_config = plan.badge_config(SYNTAX_COP);
    let annotator = Annotator {
        config,
        cop_name: SYNTAX_COP,
        cop_config: &cop_config,
        opts: &ctx.annotate,
    };
    errors
        .into_iter()
        .map(|e| Offense {
            cop_name: SYNTAX_COP.to_string(),
            severity: Severity::Fatal,
            message: annotator.annotate(&e.message),
            begin: e.begin,
            end: e.end,
            ..Offense::default()
        })
        .collect()
}

/// Whether `name` is one of upstream's own cops, none of which but
/// `Lint/Syntax` acts on a file its parser rejects (`on_other_file`).
fn core_cop(name: &str) -> bool {
    crate::cops::ALL
        .binary_search_by(|(n, _)| (*n).cmp(name))
        .is_ok()
}

/// [`prism_syntax`] for a file whose magic comment names an encoding other
/// than UTF-8. Parser's buffer (`reencode_string`) transcodes it to UTF-8,
/// except a binary one, which stays binary; Prism then parses the UTF-8
/// buffer with its encoding locked, or the binary one reading the magic
/// comment itself (`prism_options` passes `encoding: false` only for
/// non-binary buffers). The same parse here answers only `Clean`: the error
/// positions of a transcoded buffer would need mapping back, so a file with
/// errors goes to Ruby, as does one in an encoding native code can't
/// transcode exactly (UTF8-MAC, UTF-16, ...) and, for binary files, one with
/// any regexp or symbol (they compile in the source's encoding upstream).
fn other_encoding_syntax(
    version: ruby_prism::Version,
    raw: &[u8],
    enc: crate::source::encodings::Encoding,
) -> SyntaxVerdict {
    let lf = |b: &[u8]| -> Vec<u8> {
        let mut out = Vec::with_capacity(b.len());
        let mut i = 0;
        while i < b.len() {
            if b[i] == b'\r' && b.get(i + 1) == Some(&b'\n') {
                i += 1;
                continue;
            }
            out.push(b[i]);
            i += 1;
        }
        out
    };
    let (buffer, opts) = if enc.is_binary() {
        let opts = ruby_prism::Options::default()
            .version(version)
            .partial_script(true)
            .build();
        (lf(raw), opts)
    } else if enc.transcodes() {
        let Some(utf8) = enc.to_utf8(raw) else {
            return SyntaxVerdict::Unknown(format!(
                "its magic comment names {}, and the file isn't valid {}",
                enc.name, enc.name
            ));
        };
        let opts = ruby_prism::Options::default()
            .version(version)
            .encoding("UTF-8")
            .encoding_locked(true)
            .partial_script(true)
            .build();
        (lf(&utf8), opts)
    } else {
        return SyntaxVerdict::Unknown(format!(
            "its magic comment names {}, which the runner can't transcode",
            enc.name
        ));
    };
    let result = super::profile::time("(Prism parse for Lint/Syntax)", || {
        ruby_prism::parse_with_options(&buffer, &opts)
    });
    if result.errors().next().is_some() {
        return SyntaxVerdict::Unknown(format!(
            "its magic comment names {}, and Prism reports a syntax error",
            enc.name
        ));
    }
    match regexp_verdict(&result.node(), enc.is_binary()) {
        SyntaxVerdict::Unknown(why) => {
            SyntaxVerdict::Unknown(format!("its magic comment names {}, and {why}", enc.name))
        }
        v => v,
    }
}

/// rubocop-ast's `PrismCompiler#check_regexp`: a regexp literal without
/// interpolation that `Regexp.new` rejects is a syntax error (`Lint/Syntax`)
/// although Prism accepts it. Only a doubt is needed here, since the file
/// then goes to the bridge and upstream's parser decides: escapes Ruby
/// preprocesses before Onigmo sees the source (`\M-`, `\C-`, `\c`, bytes
/// over 0x7F, octal escapes from `\200` up, which include the invalid
/// `\400`-`\777`, an escaped multibyte character), `\p{...}` properties
/// and look-behinds (Onigmo's rules and tables differ from Oniguruma's),
/// and any regexp with the `n`, `e` or `s` flag count as doubts.
struct RegexpCheck {
    /// The first doubt found, worded for `RUBOCOP_NATIVE_STATS`.
    doubt: Option<&'static str>,
    /// The source is binary: every regexp and symbol is a doubt.
    binary: bool,
}

impl RegexpCheck {
    fn check(&mut self, content: &[u8], extended: bool, other_encoding: bool) {
        if self.doubt.is_some() {
            return;
        }
        self.doubt = if self.binary {
            Some("a regexp in a binary file compiles in that encoding")
        } else {
            regexp_doubt(content, extended, other_encoding)
        };
    }
}

/// Why Ruby might reject a regexp literal Oniguruma accepts, if it might.
fn regexp_doubt(content: &[u8], extended: bool, other_encoding: bool) -> Option<&'static str> {
    // The `n`, `e` and `s` flags change the encoding Ruby compiles in
    // (`/\u00e9/n` is an error); Oniguruma is never told, so any such
    // regexp is a doubt.
    if other_encoding {
        return Some("a regexp with the n, e or s flag");
    }
    if let Some(why) = lookbehind_doubt(content, extended, inline_extended(content)) {
        return Some(why);
    }
    const RANGE_END: &str = "a regexp with a character type as a range end";
    // Character-class state: nesting depth, whether the next item is the
    // class's first (where `]` and `-` are literal), and whether the
    // previous item was a `-` that can start a range.
    let mut depth = 0usize;
    let mut first = false;
    let mut after_dash = false;
    // Onigmo rejects a character type (`\w`, `\p{L}`, `[:alpha:]`) as
    // either end of a range: `[\w-a]` and `[a-\w]` are errors, `[\w-]`
    // and `[-\w]` are not. Oniguruma accepts some of these. A nested class
    // counts too (Onigmo takes most, but a doubt only costs a bridge trip).
    let dash_follows = |at: usize| {
        content.get(at) == Some(&b'-')
            && content.get(at + 1) != Some(&b']')
            && !content[at + 1..].starts_with(b"&&")
    };
    let mut i = 0;
    while i < content.len() {
        let c = content[i];
        if c == b'\\' {
            let e = content.get(i + 1).copied();
            let mut len = 2;
            match e {
                Some(b'M' | b'C' | b'c') => return Some("a regexp with a control or meta escape"),
                // `\p{...}`: Oniguruma's Unicode tables are newer than
                // Ruby's, so it knows property names Ruby rejects; only
                // long-standing names count as known.
                Some(b'p' | b'P') => match known_property_end(content, i) {
                    Some(end) => len = end - i,
                    None => return Some("a regexp with a \\p{...} property Ruby may not know"),
                },
                Some(b) if !b.is_ascii() => {
                    return Some("a regexp escaping a non-ASCII character");
                }
                Some(b'x')
                    if content
                        .get(i + 2)
                        .is_some_and(|d| matches!(d, b'8'..=b'9' | b'a'..=b'f' | b'A'..=b'F')) =>
                {
                    return Some("a regexp with a \\x escape over 0x7F");
                }
                Some(b'2'..=b'7')
                    if content.get(i + 2).is_some_and(|d| matches!(d, b'0'..=b'7'))
                        && content.get(i + 3).is_some_and(|d| matches!(d, b'0'..=b'7')) =>
                {
                    return Some("a regexp with an octal escape over 0x7F");
                }
                _ => {}
            }
            let class_like = matches!(
                e,
                Some(b'd' | b'D' | b'w' | b'W' | b's' | b'S' | b'h' | b'H' | b'p' | b'P')
            );
            if depth > 0 && class_like && (after_dash || dash_follows(i + len)) {
                return Some(RANGE_END);
            }
            after_dash = false;
            first = false;
            i += len;
            continue;
        }
        if c == b'[' {
            if depth > 0 && after_dash {
                return Some(RANGE_END);
            }
            depth += 1;
            i += 1;
            if content.get(i) == Some(&b'^') {
                i += 1;
            }
            first = true;
            after_dash = false;
            continue;
        }
        if depth > 0 {
            match c {
                b']' if !first => {
                    depth -= 1;
                    if depth > 0 && dash_follows(i + 1) {
                        return Some(RANGE_END);
                    }
                    after_dash = false;
                }
                b'-' => after_dash = !first,
                _ => after_dash = false,
            }
            first = false;
        }
        i += 1;
    }
    let Ok(text) = std::str::from_utf8(content) else {
        return Some("a regexp that isn't valid UTF-8");
    };
    if crate::cops::lint_interpolation_check::inverted_interval(content)
        || crate::config::regex::compile(text, if extended { 2 } else { 0 }).is_err()
    {
        return Some("a regexp Oniguruma rejects, which Ruby's Onigmo may accept");
    }
    None
}

/// For `\p{name}` or `\P{name}` at `content[i]`, the index after the `}`
/// when Ruby has known the property for long (general categories, POSIX
/// classes, a few binary properties and the oldest scripts), spelled any
/// way Onigmo accepts (case, spaces, `_` and `-` ignored; `^` negates).
fn known_property_end(content: &[u8], i: usize) -> Option<usize> {
    const KNOWN: &str = "\
        l lu ll lt lm lo lc m mn mc me n nd nl no p pc pd ps pe pi pf po s sm sc sk so z zs zl \
        zp c cc cf cs co cn letter uppercaseletter lowercaseletter titlecaseletter \
        modifierletter otherletter casedletter mark nonspacingmark spacingmark enclosingmark \
        combiningmark number decimalnumber letternumber othernumber punctuation \
        connectorpunctuation dashpunctuation openpunctuation closepunctuation \
        initialpunctuation finalpunctuation otherpunctuation symbol mathsymbol currencysymbol \
        modifiersymbol othersymbol separator spaceseparator lineseparator paragraphseparator \
        other control format surrogate privateuse unassigned alnum alpha ascii blank cntrl \
        digit graph lower print punct space upper xdigit word any assigned alphabetic \
        lowercase uppercase whitespace math emoji latin greek cyrillic armenian hebrew arabic \
        syriac thaana devanagari bengali gurmukhi gujarati oriya tamil telugu kannada \
        malayalam sinhala thai lao tibetan myanmar georgian hangul ethiopic cherokee \
        canadianaboriginal ogham runic khmer mongolian hiragana katakana bopomofo han yi \
        common inherited unknown";
    if content.get(i + 2) != Some(&b'{') {
        return None;
    }
    let close = i + 3 + content[i + 3..].iter().position(|&b| b == b'}')?;
    let name = &content[i + 3..close];
    let name = name.strip_prefix(b"^").unwrap_or(name);
    if name.is_empty() || name.first() == Some(&b' ') || name.last() == Some(&b' ') {
        return None;
    }
    let norm: Vec<u8> = name
        .iter()
        .filter(|b| !matches!(b, b' ' | b'_' | b'-'))
        .map(u8::to_ascii_lowercase)
        .collect();
    KNOWN
        .split_ascii_whitespace()
        .any(|k| k.as_bytes() == norm.as_slice())
        .then_some(close + 1)
}

/// Onigmo only takes a look-behind (`(?<=...)`, `(?<!...)`) whose
/// alternatives each match a fixed number of characters, with fewer
/// constructs than Oniguruma allows (`(?<=a*)` and `(?<=\z)` are errors in
/// Ruby). A look-behind made only of plain characters, character classes,
/// character types and anchors other than `\z`/`\Z`, without groups or
/// quantifiers, is one Onigmo takes; any other is a doubt. In a regexp
/// with the `x` flag, whitespace and `#` comments are skipped; one with an
/// option group naming `x` (`(?x)`, `(?-x:...)`) makes every look-behind a
/// doubt, since which parts are extended isn't tracked. The search for
/// `(?<=` ignores escapes: a doubt only costs a bridge trip.
fn lookbehind_doubt(content: &[u8], extended: bool, inline_x: bool) -> Option<&'static str> {
    const DOUBT: &str = "a regexp with a look-behind Ruby may reject";
    let starts = content
        .windows(4)
        .enumerate()
        .filter(|(_, w)| w[..3] == *b"(?<" && matches!(w[3], b'=' | b'!'))
        .map(|(k, _)| k);
    for k in starts {
        if inline_x {
            return Some(DOUBT);
        }
        let mut j = k + 4;
        loop {
            match content.get(j) {
                // Extended mode (the `x` flag, no option group naming `x`):
                // whitespace and `#` comments outside a class are not part
                // of the pattern.
                Some(b' ' | b'\t' | b'\n' | b'\r' | b'\x0b' | b'\x0c') if extended => j += 1,
                Some(b'#') if extended => {
                    j += content[j..]
                        .iter()
                        .position(|&b| b == b'\n')
                        .unwrap_or(content.len() - j);
                }
                None | Some(b'(' | b'*' | b'+' | b'?' | b'{') => return Some(DOUBT),
                Some(b')') => break,
                Some(b'\\') => match content.get(j + 1) {
                    Some(b'p' | b'P') => match known_property_end(content, j) {
                        Some(end) => j = end,
                        None => return Some(DOUBT),
                    },
                    Some(
                        b'w' | b'W' | b'd' | b'D' | b's' | b'S' | b'h' | b'H' | b'b' | b'B' | b'A'
                        | b'G' | b'n' | b't' | b'r' | b'f' | b'v' | b'e' | b'a',
                    ) => j += 2,
                    Some(b) if b.is_ascii_punctuation() => j += 2,
                    _ => return Some(DOUBT),
                },
                Some(b'[') => match ascii_class_end(content, j) {
                    Some(end) => j = end,
                    None => return Some(DOUBT),
                },
                Some(b) if !b.is_ascii() => return Some(DOUBT),
                Some(_) => j += 1,
            }
        }
    }
    None
}

/// Whether an inline option group turns extended mode on somewhere
/// (`(?x)`, `(?mx:...)`, `(?x-i)`); an `x` after a `-` turns it off, but
/// counting that too only costs a bridge trip.
fn inline_extended(content: &[u8]) -> bool {
    content.windows(2).enumerate().any(|(k, w)| {
        w == b"(?"
            && content[k + 2..]
                .iter()
                .take_while(|b| matches!(b, b'a'..=b'z' | b'-'))
                .any(|&b| b == b'x')
    })
}

/// The index after the `]` closing the class that opens at `content[i]`,
/// if the class (nested ones included) is ASCII throughout.
fn ascii_class_end(content: &[u8], i: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut j = i;
    let mut first = false;
    while let Some(&c) = content.get(j) {
        if !c.is_ascii() {
            return None;
        }
        match c {
            b'\\' => {
                if !content.get(j + 1)?.is_ascii() {
                    return None;
                }
                j += 2;
                first = false;
                continue;
            }
            b'[' => {
                depth += 1;
                j += 1;
                if content.get(j) == Some(&b'^') {
                    j += 1;
                }
                first = true;
                continue;
            }
            b']' if !first => {
                depth -= 1;
                if depth == 0 {
                    return Some(j + 1);
                }
            }
            _ => {}
        }
        first = false;
        j += 1;
    }
    None
}

impl<'pr> ruby_prism::Visit<'pr> for RegexpCheck {
    fn visit_regular_expression_node(&mut self, node: &ruby_prism::RegularExpressionNode<'pr>) {
        let other = node.is_ascii_8bit() || node.is_euc_jp() || node.is_windows_31j();
        self.check(node.content_loc().as_slice(), node.is_extended(), other);
    }

    fn visit_match_last_line_node(&mut self, node: &ruby_prism::MatchLastLineNode<'pr>) {
        let other = node.is_ascii_8bit() || node.is_euc_jp() || node.is_windows_31j();
        self.check(node.content_loc().as_slice(), node.is_extended(), other);
    }

    /// A regexp whose interpolations are all string literals is compiled
    /// by upstream's parsers too (`/#{"("}/` is a syntax error), which
    /// `check` can't do for it.
    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        if self.doubt.is_none() && super::old_syntax::only_literals(node.parts().iter()) {
            self.doubt = Some("a regexp interpolating only literals");
        }
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        if self.doubt.is_none() && super::old_syntax::only_literals(node.parts().iter()) {
            self.doubt = Some("a regexp interpolating only literals");
        }
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }

    /// Not a regexp, but a doubt of the same kind: a symbol whose value is
    /// not valid UTF-8 that Prism accepts (an element of `%I[\xe9]`) makes
    /// the AST builder's `String#to_sym` raise `EncodingError`, which
    /// upstream reports as `Lint/Syntax` ("Invalid symbol in encoding
    /// utf-8 ..."). (Prism itself rejects `:"\xe9"`.)
    fn visit_symbol_node(&mut self, node: &ruby_prism::SymbolNode<'pr>) {
        if self.doubt.is_some() {
            return;
        }
        if self.binary {
            self.doubt = Some("a symbol in a binary file");
        } else if std::str::from_utf8(node.unescaped()).is_err() {
            self.doubt = Some("a symbol that isn't valid UTF-8");
        }
    }
}

/// `MigrationFileSkippable#already_migrated_file?`: rubocop-rails prepends
/// it to `Cop::Base`, where it drops every offense (core cops' too) in a
/// migration whose timestamp is not after `AllCops: MigratedSchemaVersion`
/// (its default config sets that to 19700101000000).
fn already_migrated(config: &crate::config::Config, path: &Path) -> bool {
    let Some(version) = config
        .all_cops("MigratedSchemaVersion")
        .filter(|v| v.truthy())
    else {
        return false;
    };
    path.file_name()
        .is_some_and(|name| migrated_by(name.as_encoded_bytes(), version.to_s().as_bytes()))
        && config.extension_loaded("rubocop-rails")
}

/// Whether the first `/\d{14}/` in a file name is at most `version`,
/// compared as strings.
fn migrated_by(name: &[u8], version: &[u8]) -> bool {
    name.windows(14)
        .find(|w| w.iter().all(u8::is_ascii_digit))
        .is_some_and(|timestamp| timestamp <= version)
}

/// Native cops on one source. With `correcting`, each offense's correction
/// is merged into its cop's corrector (`Base#attempt_correction`) and the
/// non-empty ones are added to `corrections`.
#[allow(clippy::too_many_arguments)]
fn run_native(
    ctx: &RunCtx,
    plan: &ConfigPlan,
    fctx: &FileContext<'_>,
    cc: Option<&CommentConfig>,
    cops: &[&PlanCop],
    correcting: bool,
    order: &[usize],
    offenses: &mut Vec<Offense>,
    corrections: &mut Vec<CopCorrection>,
    rep: &mut FileReport,
) {
    let config = &plan.config;
    let len = fctx.source.raw.len();
    let migrated = already_migrated(config, fctx.path);
    // The shared walk, timed on its own rather than charged to the first
    // cop that reads it.
    super::profile::time("(node index)", || {
        fctx.nodes();
    });
    let file = crate::rstring::os_text(fctx.path.as_os_str());
    let opt_in = cc.map(CommentConfig::opt_in_cops).filter(|o| !o.is_empty());
    // Cops share Include/Exclude patterns: each distinct pair is matched
    // against the file once.
    let matched: std::cell::RefCell<Vec<(usize, bool)>> = Default::default();
    let runs = |cop: &PlanCop| {
        let f = cop.filter(config);
        let selects = |p: &crate::config::PathPatterns| {
            if let Some(&(_, m)) = matched.borrow().iter().find(|(id, _)| *id == p.id) {
                return m;
            }
            let m = config.paths_select(p, &file);
            matched.borrow_mut().push((p.id, m));
            m
        };
        f.gems_ok()
            && f.paths().is_none_or(selects)
            && (f.supports_targets() || opt_in.is_some_and(|o| o.contains(&cop.name)))
    };
    // The cops sharing this group's `VariableForce` (upstream's one force
    // per `Commissioner`), in team order.
    *fctx.force_cops.borrow_mut() = cops
        .iter()
        .filter(|c| c.joining && c.native.is_some() && runs(c))
        .map(|c| JOINING_COPS.iter().copied().find(|j| *j == c.name).unwrap())
        .collect();
    // The errors each cop raised before its walk (whether in the force),
    // and those of its walk, in team order.
    let mut before_walk = vec![];
    let mut walks = vec![];
    let mut after_walk = vec![];
    for &pc in cops {
        if !super::profile::time("(cop selection)", || runs(pc)) {
            continue;
        }
        let Some(cop) = &pc.native else {
            continue;
        };
        let name = pc.name.as_str();
        let cop_config = super::profile::time("(cop config)", || plan.cop_badge_config(pc));
        let mut cop_corrector = Corrector::new(len);
        // Where each `ClobberingError` was raised (the visited node).
        let mut clobbers: Vec<(usize, usize)> = vec![];
        let mut found = super::profile::time(name, || cop.investigate(fctx));
        if migrated {
            found.clear();
        }
        for mut o in found {
            if o.edits.is_empty()
                && let Some(c) = &o.corrector
            {
                o.edits = edits_of(c);
            }
            let mut warns = vec![];
            apply_overrides(&mut o, &cop_config, ctx.editor_mode, &mut |w| warns.push(w));
            for w in warns {
                rep.stderr.push_str(&ctx.red(&w));
                rep.stderr.push('\n');
            }
            Annotator {
                config,
                cop_name: name,
                cop_config: &cop_config,
                opts: &ctx.annotate,
            }
            .annotate_offense(&mut o);
            if !correcting {
                o.effect = None;
            }
            if correcting {
                o.correctable = false;
                if directive_disabled(ctx, cc, &o) {
                    // `:disabled`: no correction.
                    o.effect = None;
                } else if let Some(oc) = offense_corrector(&o, len).filter(|c| !c.is_empty()) {
                    if cop_corrector.merge(&oc).is_err() {
                        let at = fctx
                            .source
                            .line_index()
                            .line_col(o.visited_at.unwrap_or(o.begin));
                        clobbers.push(at);
                        continue;
                    }
                    o.correctable = true;
                    o.corrected = true;
                }
            }
            offenses.push(o);
        }
        // `Base#correct` outside `add_offense`: merged in order, as
        // `merge!` would; a clobbering one ends its visit's corrections.
        let mut clobbered_visit = None;
        for c in fctx.corrections.take() {
            if !correcting || clobbered_visit == Some(c.visited_at) {
                continue;
            }
            if cop_corrector.merge(&c.corrector).is_err() {
                clobbered_visit = Some(c.visited_at);
                clobbers.push(fctx.source.line_index().line_col(c.visited_at));
            }
        }
        // A `ClobberingError` and an error the cop raised in its walk come
        // out in the order of their nodes. Both lists are in visit order;
        // merge them by position. An error with no node was raised before
        // the walk (see `report_raised`).
        clobbers.sort();
        let mut clobbers = clobbers.into_iter().peekable();
        let mut walk = vec![];
        for e in fctx.errors.take() {
            let Some(at) = e.line.zip(e.column).map(|(l, c)| (l as usize, c as usize)) else {
                before_walk.push((JOINING_COPS.contains(&name), Raised::Error(e)));
                continue;
            };
            while let Some(c) = clobbers.next_if(|&c| c < at) {
                walk.push((c, Raised::Clobber(name)));
            }
            walk.push((at, Raised::Error(e)));
        }
        walk.extend(clobbers.map(|c| (c, Raised::Clobber(name))));
        walks.push(walk);
        after_walk.extend(fctx.end_errors.take().into_iter().map(Raised::Error));
        if !cop_corrector.is_empty() {
            corrections.push(CopCorrection {
                order: order[pc.ix],
                cop: name.to_string(),
                corrector: cop_corrector,
                incompatible: correct::incompatible_with(name),
            });
        }
    }
    report_raised(
        ctx,
        rep,
        &path_str(fctx.path),
        before_walk,
        walks,
        after_walk,
    );
}

/// An error a native cop's investigation raised.
enum Raised<'a> {
    Error(crate::cops::CopError),
    /// A `ClobberingError` of this cop's corrections.
    Clobber(&'a str),
}

/// Reports a group's errors in the order upstream's `Commissioner`
/// collects them (`Team#process_errors` prints them after the
/// investigation): first those of `on_new_investigation`, then the force's
/// (`VariableForce` stops at its first, a joining cop's, so these are the
/// errors without a node of the cops that join it), then the walk's, where
/// cops take turns at each node, in team order. A node is placed by where
/// it starts, which is where the error is reported: each cop's own errors
/// stay in its visit order. Last, those of `on_investigation_end`, in
/// team order.
fn report_raised(
    ctx: &RunCtx,
    rep: &mut FileReport,
    pstr: &str,
    mut before_walk: Vec<(bool, Raised<'_>)>,
    walks: Vec<Vec<((usize, usize), Raised<'_>)>>,
    after_walk: Vec<Raised<'_>>,
) {
    let report = |rep: &mut FileReport, r: Raised<'_>, at: Option<(usize, usize)>| match r {
        Raised::Error(e) => report_cop_error(
            ctx,
            rep,
            e.cop,
            pstr,
            e.line,
            e.column,
            &e.class,
            &e.message,
            &[],
        ),
        Raised::Clobber(cop) => clobbered(ctx, rep, cop, pstr, at),
    };
    before_walk.sort_by_key(|(force, _)| *force);
    for (_, r) in before_walk {
        report(rep, r, None);
    }
    let mut walks: Vec<_> = walks
        .into_iter()
        .map(|w| w.into_iter().peekable())
        .collect();
    loop {
        // The earliest node; of cops at the same one, the first in the team.
        let next = walks
            .iter_mut()
            .enumerate()
            .filter_map(|(i, w)| w.peek().map(|(at, _)| (*at, i)))
            .min();
        let Some((at, i)) = next else { break };
        let (_, r) = walks[i].next().unwrap();
        report(rep, r, Some(at));
    }
    for r in after_walk {
        report(rep, r, None);
    }
}

/// Whether core RuboCop's default `AllCops: Include` names `path` as a Ruby
/// file, by extension (`**/*.rake`) or file name (`**/Gemfile`): what
/// `TargetFinder#ruby_file?` reads from it, before any plugin adds patterns.
fn core_ruby_file(path: &Path) -> bool {
    static LISTS: std::sync::OnceLock<(HashSet<String>, HashSet<String>)> =
        std::sync::OnceLock::new();
    let (exts, names) = LISTS.get_or_init(|| {
        let yml = include_str!("../../vendor/rubocop/default.yml");
        let mut exts = HashSet::new();
        let mut names = HashSet::new();
        let all_cops = yml.split_once("\nAllCops:\n").map_or("", |(_, r)| r);
        let include = all_cops.split_once("\n  Include:\n").map_or("", |(_, r)| r);
        for line in include.lines() {
            let Some(p) = line.strip_prefix("    - ") else {
                if line.trim_start().starts_with('#') {
                    continue;
                }
                break;
            };
            let p = p.trim().trim_matches('\'');
            if let Some(ext) = p.strip_prefix("**/*.") {
                exts.insert(ext.to_string());
            } else if let Some(name) = p.strip_prefix("**/") {
                names.insert(name.to_string());
            }
        }
        (exts, names)
    });
    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
        return false;
    };
    names.contains(name)
        || name
            .rsplit_once('.')
            .is_some_and(|(stem, ext)| !stem.is_empty() && exts.contains(ext))
}

/// One pass of the team over `src` (`Team#investigate_with_corrector`),
/// and on the last pass (`with_redundant`, nothing corrected)
/// `Lint/RedundantCopDisableDirective`. `None` on a fatal error (in `rep`).
fn pass(
    ctx: &RunCtx,
    plan: &ConfigPlan,
    path: &Path,
    src: &Arc<SourceFile>,
    rep: &mut FileReport,
    with_redundant: bool,
    prior: &[&Offense],
) -> Option<PassOut> {
    let config = &plan.config;
    let ac = plan.autocorrect;
    let pstr = path_str(path);
    let decodable = src.encoding_error().is_none();
    // `partial_script`, as upstream's parsers: a template's top-level
    // `yield` (`.builder`, `.rabl`) or `break` is no error.
    let opts = ruby_prism::Options::default().partial_script(true).build();
    let parse = super::profile::time("(Prism parse)", || {
        ruby_prism::parse_with_options(&src.raw, &opts)
    });
    let prism_ok = decodable && parse.errors().next().is_none();
    // Native cops see Prism's tree: only when Parser's reads the same.
    // A plugin may turn a file that isn't Ruby into Ruby first (rubocop-md
    // comments out a Markdown file's prose), so native cops, which read the
    // file itself, would lint the wrong source: such files run every cop
    // in the bridge. Files core RuboCop already treats as Ruby (`Gemfile`,
    // `*.rake`, ...) are left alone.
    let preprocessed = plan.config.extensions_loaded() && !core_ruby_file(path);
    let parser_differs = parser_reads_differently(plan, &src.raw, &parse);
    let native_tree = prism_ok && !parser_differs && !preprocessed;
    if prism_ok
        && !native_tree
        && let Some(x) = super::selection::expect_native()
    {
        // Not fatal: every cop has to run in the bridge for this file. Say
        // so for the harnesses.
        let why = if preprocessed {
            "a plugin may preprocess it"
        } else {
            "the Parser gem reads it differently from Prism"
        };
        for name in plan.enabled.iter().filter(|n| plan.native(n).is_some()) {
            if super::selection::expects(x, name) {
                rep.stderr.push_str(&format!(
                    "rubocop-native: RUBOCOP_NATIVE_EXPECT_NATIVE: {name} ran in the Ruby bridge \
                     for {pstr}: {why}\n"
                ));
            }
        }
    }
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
                return None;
            }
        }
    } else {
        None
    };
    let empty = HashSet::new();
    let opt_in = cc.as_ref().map_or(&empty, |c| c.opt_in_cops());
    let standby = plan.standby_opt_ins(opt_in);

    // The team, in order, split between native cops and the bridge, and
    // the native ones between correcting cops and the rest.
    let team = plan.team(&standby);
    let order = plan.team_order(&team);
    let mut native_correcting: Vec<&PlanCop> = vec![];
    let mut native_others: Vec<&PlanCop> = vec![];
    let mut bridged: Vec<String> = vec![];
    for &cop in &team {
        if let Some(why) = &cop.expected_bridged
            && plan.config.cop_relevant_file(&cop.name, path)
        {
            super::selection::expected_native_failed(&cop.name, why, &plan.config);
        }
        if native_tree
            && cop
                .native
                .as_ref()
                .is_some_and(|c| !c.bridges_file(&src.raw))
        {
            let correcting = ac.is_some_and(|m| {
                correct::supports_autocorrect(&cop.name)
                    && correct::autocorrect_enabled(plan.cop_badge_config(cop), m, ctx.editor_mode)
            });
            if correcting {
                native_correcting.push(cop);
            } else {
                native_others.push(cop);
            }
        } else {
            bridged.push(cop.name.clone());
        }
    }
    // `Lint/Syntax` alone would send every file to the bridge, for an
    // offense only a file with syntax errors gets. When upstream parses
    // with Prism, a file Prism parses cleanly at the target version has
    // none, and upstream runs every cop on it; on a file Prism rejects,
    // upstream runs `Lint/Syntax` alone (no other core cop has an
    // `on_other_file`), whose offenses are Prism's errors.
    let only_syntax_bridged = prism_ok && bridged.iter().all(|n| n == SYNTAX_COP);
    let rejected_core_team = !prism_ok
        && decodable
        && !ctx.sel.bridge_only
        && ac.is_none_or(|m| !m.disable_uncorrectable)
        && team.iter().all(|c| core_cop(&c.name));
    let mut syntax_offenses: Option<Vec<Offense>> = None;
    // Why `Lint/Syntax` still goes to Ruby, for `RUBOCOP_NATIVE_STATS`.
    let mut syntax_why: Option<String> = None;
    if only_syntax_bridged || rejected_core_team {
        match prism_syntax(plan, path, src) {
            // Not when the Parser gem reads the file differently
            // (`parser_reads_differently`): its verdict may differ too.
            SyntaxVerdict::Clean if prism_ok && !parser_differs => bridged.clear(),
            SyntaxVerdict::Unknown(why) => syntax_why = Some(why),
            SyntaxVerdict::Invalid(errors) => {
                bridged.clear();
                native_correcting.clear();
                native_others.clear();
                syntax_offenses = Some(if already_migrated(config, path) {
                    vec![]
                } else {
                    syntax_offenses_of(ctx, plan, path, cc.as_ref(), &order, errors)
                });
            }
            _ => {}
        }
    }
    if !bridged.is_empty() && super::profile::stats_on() {
        let file_why = if !decodable {
            Some("the file can't be decoded")
        } else if !prism_ok {
            Some("Prism can't parse the file")
        } else if preprocessed {
            Some("a plugin may preprocess the file")
        } else if parser_differs {
            Some("the Parser gem reads the file differently from Prism")
        } else {
            None
        };
        // Only cops whose Include/Exclude select this file: the worker
        // drops the others (`CopSet#cops_for`).
        let relevant = bridged
            .iter()
            .filter(|n| plan.config.cop_relevant_file(n, path));
        // A reason that sends every cop: one line for the file, not one
        // per cop.
        if let Some(why) = file_why {
            super::profile::note_bridged(path, std::iter::once(("every cop", why)));
        } else {
            super::profile::note_bridged(
                path,
                relevant.map(|n| {
                    let why = if plan.native(n).is_some() {
                        "the cop sends this file to the bridge"
                    } else if n == SYNTAX_COP && plan.prism_version.is_some() {
                        if bridged.iter().any(|b| b != SYNTAX_COP) {
                            "the file goes to Ruby for other cops, so its syntax check runs there too"
                        } else {
                            syntax_why
                                .as_deref()
                                .unwrap_or("the runner leaves this file's syntax check to Ruby")
                        }
                    } else {
                        plan.bridge_reasons
                            .get(n.as_str())
                            .map_or("it has no native implementation", String::as_str)
                    };
                    (n.as_str(), why)
                }),
            );
        }
    }
    // Only the first pass may be put back (`inspect_file`): nothing has
    // been reported or corrected yet.
    if std::mem::take(&mut rep.may_defer) && !bridged.is_empty() && !ctx.pool.idle_now() {
        ctx.pool.note_deferred();
        rep.deferred = true;
        return None;
    }
    let mut fctx = FileContext::new(path, src, &parse, config);
    // Upstream's cops read `processed_source.comment_config` even under
    // `--ignore-disable-comments`.
    fctx.comment_config = cc.as_ref();
    fctx.ignore_disable_comments = ctx.ignore_disable_comments;
    fctx.stdin = ctx.stdin.is_some();
    fctx.parallel = ctx.parallel;
    fctx.registry = Some(&ctx.sel.registry);
    // `Base#autocorrect?` is per cop: true only for the correcting ones.
    fctx.autocorrect = true;

    // Correcting native cops first: whether they corrected anything decides
    // whether the bridge runs its non-correcting cops.
    let mut native_offenses: Vec<Offense> = vec![];
    let mut native_corrections: Vec<CopCorrection> = vec![];
    // What the correcting cops print, as (start, end) in each of `rep`'s
    // streams: dropped below if the bridge finds the file invalid, since
    // upstream runs no cop on it then.
    let marks = |rep: &FileReport| {
        (
            rep.stderr.len(),
            rep.stdout.len(),
            rep.errors.len(),
            rep.warnings.len(),
        )
    };
    let before = marks(rep);
    if !native_correcting.is_empty() {
        run_native(
            ctx,
            plan,
            &fctx,
            cc.as_ref(),
            &native_correcting,
            true,
            &order,
            &mut native_offenses,
            &mut native_corrections,
            rep,
        );
    }
    let after = marks(rep);

    let mut offenses: Vec<Offense> = vec![];
    let mut corrections: Vec<CopCorrection> = vec![];
    let mut valid = prism_ok;
    if let Some(syntax) = syntax_offenses {
        valid = false;
        offenses = syntax;
    }
    let mut processed = None;
    if !bridged.is_empty() {
        let set = plan.cop_set(bridged);
        let t0 = Instant::now();
        let disabled = cc
            .as_ref()
            .filter(|_| !ctx.ignore_disable_comments)
            .map(disabled_ranges);
        let skip_others = !native_corrections.is_empty();
        let result = ctx
            .pool
            .inspect(path, &src.raw, plan.doc(), &set, disabled, skip_others);
        rep.bridge_us += t0.elapsed().as_micros() as u64;
        if let Some(crash) = result.crash {
            // An exception upstream's Commissioner does not rescue: it ends
            // upstream's run (`CLI#run` prints it and exits 2).
            rep.fatal = Some(if result.crash_rubocop_error {
                Fatal::error(crash)
            } else {
                Fatal {
                    message: crash,
                    red: false,
                    spelled: false,
                }
            });
            return None;
        }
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
            match b.status.as_deref() {
                Some("corrected") => o.corrected = true,
                Some("corrected_with_todo") => {
                    o.corrected = true;
                    o.corrected_with_todo = true;
                }
                _ => {}
            }
            let cop_config = plan.badge_config(&o.cop_name);
            let cop_name = o.cop_name.clone();
            Annotator {
                config,
                cop_name: &cop_name,
                cop_config: &cop_config,
                opts: &ctx.annotate,
            }
            .annotate_offense(&mut o);
            offenses.push(o);
        }
        for c in result.correctors {
            corrections.push(CopCorrection {
                order: plan.cop(&c.cop).map_or(usize::MAX, |p| order[p.ix]),
                incompatible: if c.incompatible.is_empty() {
                    correct::incompatible_with(&c.cop)
                } else {
                    c.incompatible
                },
                cop: c.cop,
                corrector: c.corrector,
            });
        }
    }

    // Native cops, unless upstream's parser rejects the file. The others
    // run only when nothing was corrected (the next pass finds their
    // offenses otherwise).
    let native_ok = native_tree && valid;
    if native_ok {
        apply_effects(ctx, path, &mut native_offenses, rep);
        offenses.append(&mut native_offenses);
        corrections.append(&mut native_corrections);
    } else {
        rep.stderr.replace_range(before.0..after.0, "");
        rep.stdout.replace_range(before.1..after.1, "");
        rep.errors.drain(before.2..after.2);
        rep.warnings.drain(before.3..after.3);
    }
    let corrector = if ac.is_some() {
        correct::collate(src.raw.len(), corrections)
    } else {
        None
    };
    // `Team#autocorrect` rewrites a Markdown file through rubocop-md's
    // `Document#corrected_source`, which calls `gsub!` on each replacement:
    // one a cop gave as a Symbol raises, and nothing rescues that.
    if let Some(class) = corrector.as_ref().and_then(Corrector::object_replacement)
        && (processed.is_some() || markdown_document(plan, path))
    {
        rep.fatal = Some(markdown_object_crash(plan, &class));
        return None;
    }
    // `TreeRewriter#process` joins a replacement a cop tagged with an
    // encoding that clashes with the source's (or another one's): the
    // `Encoding::CompatibilityError` ends the run.
    if let Some(message) = corrector
        .as_ref()
        .and_then(|c| correct::rewrite_encoding_error(src, c))
    {
        // Raised once the pass's investigation is over, so upstream has
        // already printed what the file's passes printed (cop errors): the
        // runner prints a fatal report's `stderr` not at all, so it goes
        // before the message here.
        let mut fatal = rewrite_encoding_crash(plan, message);
        fatal
            .message
            .insert_str(0, &std::mem::take(&mut rep.stderr));
        rep.fatal = Some(fatal);
        return None;
    }
    if native_ok && corrector.is_none() && !native_others.is_empty() {
        fctx.autocorrect = false;
        run_native(
            ctx,
            plan,
            &fctx,
            cc.as_ref(),
            &native_others,
            false,
            &order,
            &mut offenses,
            &mut vec![],
            rep,
        );
    }

    // `offenses_by_iteration.flatten.uniq`: `Offense#==` compares line,
    // column, cop name, message and severity, so of offenses that differ
    // only in where they end the first one stays.
    uniq(&mut offenses, src);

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
                return None;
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

    // `Runner#add_redundant_disables`, on the source the loop ended with.
    let mut redundant: Vec<Offense> = vec![];
    let mut redundant_corrector = None;
    if let Some(cc) = cc
        .as_ref()
        .filter(|_| with_redundant && corrector.is_none())
    {
        let ropts = RedundantOptions {
            only: ctx.sel.registry.only.is_some(),
            except: ctx.sel.except.clone(),
            ignore_disable_comments: ctx.ignore_disable_comments,
        };
        if directives::redundant_check_runs(cc, &dcfg, &ropts, valid) {
            // `offenses_to_check`: `offenses_by_iteration.flatten.uniq`
            // without the corrected ones. The earlier passes left only their
            // corrected offenses, and `uniq` drops an offense of this pass
            // equal to one of those (`Offense#==`: an offense a `# rubocop:todo`
            // now disables, say), so this pass's are checked without them.
            let prior_ids: HashSet<_> = prior.iter().map(|o| identity(o, src)).collect();
            let moved: Vec<Offense>;
            let seen = if line_map.is_some() || !prior_ids.is_empty() {
                moved = offenses
                    .iter()
                    .filter(|o| prior_ids.is_empty() || !prior_ids.contains(&identity(o, src)))
                    .map(|o| {
                        let mut o = o.clone();
                        (o.begin, o.end) = (to_dir(o.begin), to_dir(o.end));
                        o
                    })
                    .collect();
                &moved
            } else {
                &offenses
            };
            let mut res =
                directives::redundant_disables(dir_src, cc, &*plan.index, &dcfg, &ropts, seen);
            if already_migrated(config, path) {
                res.offenses.clear();
            }
            let cop_config = plan.badge_config(REDUNDANT_DIRECTIVE_COP);
            let corrects =
                ac.is_some_and(|m| correct::autocorrect_enabled(&cop_config, m, ctx.editor_mode));
            let mut rc = Corrector::new(src.raw.len());
            // `--disable-uncorrectable`: `Base#attempt_correction` without a
            // correction, and `skipped_unsafe_correction_with_disable_uncorrectable?`.
            let todo_for_uncorrectable = ac.is_some_and(|m| m.disable_uncorrectable) && corrects;
            let todo_for_unsafe = ac.is_some_and(|m| m.disable_uncorrectable && m.safe)
                && !corrects
                && !correct::safe_autocorrect(&cop_config);
            let mut todo_lines: HashSet<usize> = HashSet::new();
            let mut todo_parse = None;
            let mut raised = false;
            for d in res.offenses {
                let mut o = d.offense;
                let (dir_begin, dir_end) = (o.begin, o.end);
                // Upstream reports the edits of a preprocessed file's offense
                // where they are in its Ruby (`Offense#corrections` is not
                // moved by `range_for_original`); they apply to the file itself.
                let dir_edits = line_map.as_ref().map(|_| o.edits.clone());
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
                let mut todo = todo_for_unsafe && !o.disabled;
                if corrects && !o.disabled {
                    o.correctable = false;
                    if let Some(oc) = offense_corrector(&o, src.raw.len()).filter(|c| !c.is_empty())
                    {
                        if rc.merge(&oc).is_err() {
                            // A `ClobberingError` from `add_offense` ends the
                            // cop's `on_new_investigation`.
                            raised = true;
                            break;
                        }
                        o.correctable = true;
                        o.corrected = true;
                    } else {
                        todo = todo_for_uncorrectable;
                    }
                }
                if todo {
                    // `disable_uncorrectable(range)`: one comment per line.
                    let line = dir_src[..dir_begin].iter().filter(|&&c| c == b'\n').count();
                    if todo_lines.insert(line) {
                        let parse = todo_parse.get_or_insert_with(|| ruby_prism::parse(dir_src));
                        let max = max_line_length(config);
                        let Ok(t) = super::todo::disable_offense(
                            dir_src,
                            parse,
                            dir_begin,
                            dir_end,
                            REDUNDANT_DIRECTIVE_COP,
                            max,
                        ) else {
                            raised = true;
                            break;
                        };
                        let to_raw = |p: usize| line_map.as_ref().map_or(p, |m| m.to_raw(p));
                        let mut tc = Corrector::new(src.raw.len());
                        let ok = match t {
                            super::todo::Todo::Eol { at, text } => {
                                tc.insert_after(to_raw(at), to_raw(at), text).is_ok()
                            }
                            super::todo::Todo::Wrap {
                                begin,
                                end,
                                before,
                                after,
                            } => tc.wrap(to_raw(begin), to_raw(end), before, after).is_ok(),
                        };
                        if !ok {
                            raised = true;
                            break;
                        }
                        if rc.merge(&tc).is_err() {
                            // A `ClobberingError` from `add_offense` ends the
                            // cop's `on_new_investigation`.
                            raised = true;
                            break;
                        }
                    }
                    o.correctable = true;
                    o.corrected = true;
                    o.corrected_with_todo = true;
                }
                if let Some(edits) = dir_edits
                    && !o.edits.is_empty()
                {
                    o.edits = edits;
                }
                Annotator {
                    config,
                    cop_name: REDUNDANT_DIRECTIVE_COP,
                    cop_config: &cop_config,
                    opts: &ctx.annotate,
                }
                .annotate_offense(&mut o);
                redundant.push(o);
            }
            if raised || res.error.is_some() {
                let msg = format!(
                    "An error occurred while {REDUNDANT_DIRECTIVE_COP} cop was inspecting {pstr}."
                );
                rep.stderr.push_str(&ctx.red(&msg));
                rep.stderr
                    .push_str("\nTo see the complete backtrace run rubocop -d.\n");
                rep.errors.push(msg);
            }
            redundant_corrector = (!rc.is_empty()).then_some(rc);
        }
    }
    if ac.is_some() {
        for o in offenses.iter_mut().chain(redundant.iter_mut()) {
            o.source = Some(src.clone());
        }
    }
    Some(PassOut {
        offenses,
        corrector,
        redundant,
        redundant_corrector,
    })
}

/// `AutocorrectLogic#max_line_length`: `Layout/LineLength`'s `Max` (120
/// when unset), when the cop is enabled.
fn max_line_length(config: &crate::config::Config) -> Option<f64> {
    use crate::config::Value;
    if !config.cop_enabled_in_config("Layout/LineLength") {
        return None;
    }
    match config.for_cop_owned("Layout/LineLength").get("Max") {
        Some(Value::Int(i)) => Some(*i as f64),
        Some(Value::Float(f)) => Some(*f),
        _ => Some(120.0),
    }
}

/// `Offense#<=>`: line, column, cop name, message, severity.
/// Each offense is located in the source it was found in (autocorrect
/// reports offenses of every pass).
fn sort(offenses: &mut [Offense], src: &SourceFile) {
    let key = |o: &Offense| position(o, src);
    offenses.sort_by(|a, b| {
        key(a)
            .cmp(&key(b))
            .then_with(|| a.cop_name.cmp(&b.cop_name))
            .then_with(|| a.message_bytes().cmp(&b.message_bytes()))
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

#[cfg(test)]
mod parser_shape_tests {
    use super::spaced_numbered_param_index as f;

    #[test]
    fn finds_an_interpolated_dash_digit_global() {
        use super::dash_digit_global as g;
        assert!(g(b"x = \"a#$-1b\"\n"));
        assert!(g(b"/#$-9/"));
        assert!(!g(b"x = \"a#$-wb\"\n"));
        assert!(!g(b"x = \"#$-\""));
        assert!(!g(b"$-1"));
    }

    #[test]
    fn finds_an_end_marker_after_a_line_continuation() {
        use super::continued_end_marker as e;
        assert!(e(b"foo \\\n__END__\nx"));
        assert!(e(b"foo \\\r\n__END__\r\nx"));
        assert!(e(b"foo \\\n__END__"));
        assert!(!e(b"foo\n__END__\nx"));
        assert!(!e(b"foo \\\n__END__x\n"));
        assert!(!e(b"__END__\n"));
    }

    #[test]
    fn finds_a_numbered_parameter_indexed_after_a_space() {
        assert!(f(b"[1].each { _1 [0] }"));
        assert!(f(b"x { _9\t[a] }"));
        assert!(f(b"x { _1\x0c[a] }"));
        assert!(f(b"x { _1 \\\n [a] }"));
        assert!(!f(b"x { _1[0] }"));
        assert!(!f(b"x { a_1 [0] }"));
        assert!(!f(b"x { _12 [0] }"));
        assert!(!f(b"x { $_1 [0] }"));
        assert!(!f(b"x { _0 [0] }"));
        assert!(!f(b"x { _1 }\n[0]"));
    }
}

#[cfg(test)]
mod non_ascii_constant_tests {
    fn f(src: &[u8]) -> bool {
        let parse = ruby_prism::parse(src);
        super::non_ascii_constant(src, &parse)
    }

    #[test]
    fn finds_constants_with_a_non_ascii_initial() {
        for src in [
            "Ñame",
            "A::Ñame",
            "::Ñ",
            "A::Ñ::B",
            "Ñ::B",
            "Ñ = 1",
            "Ñ += 1",
            "Ñ &&= 1",
            "Ñ ||= 1",
            "A::Ñ = 1",
            "A::Ñ += 1",
            "A::Ñ &&= 1",
            "A::Ñ ||= 1",
            "Ñ, a = 1",
            "A::Ñ, a = 1",
            "begin; rescue => Ñ; end",
            "begin; rescue A::Ñ => e; end",
            "class Ñ; end",
            "class A < Ñ; end",
            "module A::Ñ; end",
            "case x; in Ñ then 1; end",
            "case x; in Ñ(a) then 1; end",
            "for Ñ in x; end",
            "defined?(Ñ)",
            "Ñ.new",
        ] {
            assert!(f(src.as_bytes()), "{src}");
        }
        // Latin-1 `Ñ` (0xD1).
        assert!(f(b"# encoding: iso-8859-1\n\xd1 = 1\n"));
    }

    #[test]
    fn ignores_other_non_ascii_names_and_text() {
        for src in [
            "Name",
            "A::Bñ",
            "Añ = 1",
            "é = 1; é",
            "Ñ()",
            "A::Ñ()",
            "x.Ñ",
            ":Ñ",
            "x = 'Ñ'",
            "# Ñ\nx",
            "def Ñ; end",
            "{ Ñ: 1 }",
        ] {
            assert!(!f(src.as_bytes()), "{src}");
        }
    }
}

#[cfg(test)]
mod syntax_check_tests {
    use super::RegexpCheck;

    fn ok(src: &[u8]) -> bool {
        let result = ruby_prism::parse(src);
        assert!(result.errors().next().is_none());
        let mut check = RegexpCheck {
            doubt: None,
            binary: false,
        };
        ruby_prism::Visit::visit(&mut check, &result.node());
        check.doubt.is_none()
    }

    #[test]
    fn doubts_char_type_escapes_as_range_ends() {
        for src in [
            br"/[\s-a]/".as_slice(),
            br"/[\d-a]/",
            br"/[\s-\#]/",
            br"/[\d-\h]/",
            br"/[\t-\d]/",
            br"/[)-\d]/",
            br"/[#-\w]/",
            br"/[aa-\d]/",
        ] {
            assert!(!ok(src), "{}", String::from_utf8_lossy(src));
        }
        assert!(ok(br"/[a-z\d]/"));
        for src in [
            br"/[\p{L}-a]/".as_slice(),
            br"/[[:alpha:]-a]/",
            br"/[a-[:alpha:]]/",
            br"/[a&&\w-b]/",
        ] {
            assert!(!ok(src), "{}", String::from_utf8_lossy(src));
        }
        // Onigmo takes these: a `-` ending the class or starting it, and
        // character types outside a class.
        for src in [
            br"/\A\d{4}-\d{2}-\d{2}\z/".as_slice(),
            br"/\A[\w-]+\z/",
            br"/[^\d-]+/",
            br"/^\/?[-\w]+\/[-\w\/]+$/",
            br"/[\d-&&a]/",
            br"/[\w\-.]/",
            br"/[a\-\w]/",
            br"/[\p{Alnum}\p{M}._-]/",
        ] {
            assert!(ok(src), "{}", String::from_utf8_lossy(src));
        }
    }

    #[test]
    fn knows_long_standing_properties_only() {
        for src in [
            br"/\p{Alnum}/".as_slice(),
            br"/\P{L}/",
            br"/\p{^Han}/",
            br"/\p{lowercase_letter}/",
            br"/\p{Lowercase Letter}/",
            br"/[\p{Cc}\p{Cf}\p{Co}\p{Cn}\p{Z}]/",
        ] {
            assert!(ok(src), "{}", String::from_utf8_lossy(src));
        }
        for src in [
            br"/\p{In Variation Selectors}/".as_slice(),
            br"/\pL/",
            br"/\p{ L }/",
            br"/\p{Adlam}/",
            br"/\p{L/",
        ] {
            assert!(!ok(src), "{}", String::from_utf8_lossy(src));
        }
    }

    #[test]
    fn takes_fixed_length_lookbehinds() {
        for src in [
            br"/(?<=\.org)/".as_slice(),
            br"/:(?<!::)([a-zA-Z]\w*)/",
            br"/(?<=[A-Z])(?=[A-Z][a-z])|(?<=[a-z\d])(?=[A-Z])/",
            br#"/(?<![^\\]\\)\\"/"#,
            br"/(?<=active|action)/",
            br"/(?<![^\p{Space}\p{P}\p{S}])@(\w[\w.-]{0,58}[^\W_]|\w)/",
            br"/(?<=^)a/",
            br"/(?<=\A)a/",
            b"/(?<=a # c\n)/x",
            b"/\n  (?<!\\[)      # not inside a link\n  (\\d+)\n  (?=\\s(?<!\\[)11\\.\\d+\\s+[A-Z\\[]|\\z)\n/x",
            br"/(?:\boops!\s*)?\bpage\s+not\s+found\b|(?<![\w.\/(-])(?:404(?:\s+error)?|error\s+404)(?![\w.\/)-])/i",
            br"/(?:\A|[_-]|(?<=[a-z]))(?i:i?tin|ein)(?=[A-Z_-]|\z)/",
        ] {
            assert!(ok(src), "{}", String::from_utf8_lossy(src));
        }
        for src in [
            br"/(?<=a*)b/".as_slice(),
            br"/(?<=ab?)/",
            br"/(?<=a{2})/",
            br"/(?<=\z)/",
            br"/(?<=\Z)/",
            br"/(?<=\X)/",
            br"/(?<=\R)/",
            br"/(?<=(a))/",
            br"/(?<=\1)(a)/",
            br"/(?<=\p{In Variation Selectors})/",
            "/(?<=é)/".as_bytes(),
            "/(?<=[é])/".as_bytes(),
            b"/(?<=a # )\n b*)/x",
            b"/(?-x:(?<=#)a)/x",
            b"/(?x)(?<=#)\na*)b/",
            b"/(?mx:(?<=#)\na*))b/",
        ] {
            assert!(!ok(src), "{}", String::from_utf8_lossy(src));
        }
    }

    #[test]
    fn doubts_symbols_that_are_not_utf8() {
        assert!(!ok(br"%I[\xe9]"));
        assert!(!ok(br"%I[a \xe9 b]"));
        assert!(ok(br"%I[\xc3\xa9]"));
        assert!(ok(br"%i[\xe9]"));
        assert!(ok(br"%s(\xe9)"));
        assert!(ok(br##"x = 1; :"#{x}\xe9""##));
        assert!(ok(br#""\xe9""#));
    }
}

#[cfg(test)]
mod core_ruby_file_tests {
    use super::core_ruby_file;
    use std::path::Path;

    #[test]
    fn names_and_extensions_from_the_default_include() {
        for f in [
            "a.rb",
            "x/.irbrc",
            ".pryrc",
            "Gemfile",
            "Rakefile",
            "config.ru",
            "lib/tasks/a.rake",
            "a.gemspec",
        ] {
            assert!(core_ruby_file(Path::new(f)), "{f}");
        }
        for f in ["README.md", "a.erb", "bin/rails", ".rb", "Gemfile.lock"] {
            assert!(!core_ruby_file(Path::new(f)), "{f}");
        }
    }
}

#[cfg(test)]
mod migrated_tests {
    use super::migrated_by;

    #[test]
    fn migrations_up_to_the_schema_version_are_migrated() {
        let version = b"20240101000000";
        assert!(migrated_by(b"20230101000000_create_a.rb", version));
        assert!(migrated_by(b"20240101000000_create_a.rb", version));
        assert!(!migrated_by(b"20240101000001_create_a.rb", version));
        assert!(!migrated_by(b"2023_create_a.rb", version));
        // The first 14 digits count, wherever they are.
        assert!(migrated_by(b"v2_202301010000009.rb", version));
        assert!(!migrated_by(b"20230101000000_create_a.rb", b""));
    }
}
