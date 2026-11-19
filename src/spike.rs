//! Milestone 0 spike commands, kept for the bench scripts. Reached with
//! `RUBOCOP_NATIVE_SPIKE=1 rubocop-native [spike] <cmd> ...`, so no
//! `rubocop` argument can collide with them.
//!
//! Subcommands (all read the files to inspect, one path per line, from
//! `--files-from FILE`, typically the output of `rubocop -L`):
//!
//!   parse  --files-from F
//!       Parse every file with Prism and report throughput on stderr.
//!   native --cop NAME --files-from F [--config CONFIG.json]
//!       Run one native cop; print RuboCop-style JSON on stdout.
//!   bridge --cop NAME --files-from F [--config CONFIG.json] [--workers N]
//!       Run one cop through the Ruby bridge; print RuboCop-style JSON on stdout.

use crate::cops::style_string_literals;
use crate::offense::{self, Offense};
use crate::source::LineIndex;
use serde_json::{Value, json};
use std::path::PathBuf;
use std::time::Duration;
use std::time::Instant;

pub struct Args {
    pub cmd: String,
    pub cop: Option<String>,
    pub files: Vec<PathBuf>,
    pub config: Option<PathBuf>,
    pub workers: usize,
}

fn parse_args() -> Args {
    // `RUBOCOP_NATIVE_SPIKE=1 rubocop-native spike ...`; the word `spike` is optional.
    let mut it = std::env::args().skip(1).peekable();
    if it.peek().map(String::as_str) == Some("spike") {
        it.next();
    }
    let usage = "usage: rubocop-native spike <parse|native|bridge> --files-from F [--cop NAME] [--config C.json] [--workers N]";
    let cmd = it.next().unwrap_or_else(|| {
        eprintln!("{usage}");
        std::process::exit(2)
    });
    let mut args = Args {
        cmd,
        cop: None,
        files: vec![],
        config: None,
        workers: 1,
    };
    while let Some(flag) = it.next() {
        let val = it.next().unwrap_or_else(|| {
            eprintln!("missing value for {flag}");
            std::process::exit(2)
        });
        match flag.as_str() {
            "--cop" => args.cop = Some(val),
            "--config" => args.config = Some(PathBuf::from(val)),
            "--workers" => args.workers = val.parse().expect("--workers N"),
            "--files-from" => {
                let list = std::fs::read_to_string(&val).expect("read --files-from");
                args.files = list
                    .lines()
                    .filter(|l| !l.is_empty())
                    .map(PathBuf::from)
                    .collect();
            }
            _ => {
                eprintln!("unknown flag {flag}\n{usage}");
                std::process::exit(2);
            }
        }
    }
    args
}

/// RuboCop `--format json`-shaped output: `{"files": [{"path", "offenses"}]}`.
pub fn files_json(results: Vec<(String, Vec<Value>)>) -> Value {
    json!({
        "files": results.into_iter().map(|(path, offenses)| json!({"path": path, "offenses": offenses})).collect::<Vec<_>>()
    })
}

pub fn main() {
    let args = parse_args();
    match args.cmd.as_str() {
        "parse" => spike_parse(&args),
        "native" => spike_native(&args),
        "bridge" => crate::bridge::spike_bridge(&args),
        other => {
            eprintln!("unknown spike command {other}");
            std::process::exit(2);
        }
    }
}

fn spike_parse(args: &Args) {
    let t0 = Instant::now();
    let mut bytes = 0usize;
    let mut errors = 0usize;
    let mut read_ns = 0u128;
    for path in &args.files {
        let tr = Instant::now();
        let src = std::fs::read(path).expect("read source");
        read_ns += tr.elapsed().as_nanos();
        bytes += src.len();
        let result = ruby_prism::parse(&src);
        if result.errors().next().is_some() {
            errors += 1;
        }
    }
    let secs = t0.elapsed().as_secs_f64();
    eprintln!(
        "parsed {} files ({:.1} MB) in {:.3}s ({:.0} files/s, read {:.3}s), {} with syntax errors",
        args.files.len(),
        bytes as f64 / 1e6,
        secs,
        args.files.len() as f64 / secs,
        read_ns as f64 / 1e9,
        errors
    );
}

/// The native cop selected by `--cop`.
enum Cop {
    StringLiterals(style_string_literals::Config),
}

impl Cop {
    fn from_args(args: &Args) -> Cop {
        let name = args.cop.as_deref().unwrap_or_else(|| {
            eprintln!("spike native needs --cop NAME");
            std::process::exit(2)
        });
        let config = match &args.config {
            Some(path) => {
                let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
                    eprintln!("cannot read {}: {e}", path.display());
                    std::process::exit(2)
                });
                serde_json::from_str(&text).unwrap_or_else(|e| {
                    eprintln!("invalid JSON in {}: {e}", path.display());
                    std::process::exit(2)
                })
            }
            None => serde_json::json!({}),
        };
        match name {
            style_string_literals::COP_NAME => Cop::StringLiterals(
                style_string_literals::Config::from_json(&config).unwrap_or_else(|e| {
                    eprintln!("{name}: {e}");
                    std::process::exit(2)
                }),
            ),
            other => {
                eprintln!("no native implementation of {other}");
                std::process::exit(2)
            }
        }
    }

    fn check(&self, src: &[u8], root: &ruby_prism::Node<'_>) -> Vec<Offense> {
        match self {
            Cop::StringLiterals(cfg) => style_string_literals::check(src, root, cfg),
        }
    }
}

/// Applies all edits (non-overlapping, as one cop's are) and writes the file.
fn write_corrected(path: &std::path::Path, src: &[u8], offenses: &[Offense]) {
    let mut edits: Vec<_> = offenses.iter().flat_map(|o| &o.edits).collect();
    if edits.is_empty() {
        return;
    }
    edits.sort_by_key(|e| e.begin);
    let mut out = Vec::with_capacity(src.len());
    let mut pos = 0;
    for e in edits {
        if e.begin < pos {
            continue;
        }
        out.extend_from_slice(&src[pos..e.begin]);
        out.extend_from_slice(&e.replacement);
        pos = e.end;
    }
    out.extend_from_slice(&src[pos..]);
    std::fs::write(path, out).expect("write corrected file");
}

pub fn spike_native(args: &Args) {
    let cop = Cop::from_args(args);
    // Testing aid: SPIKE_AUTOCORRECT=1 rewrites each file in place with the
    // offenses' edits (use on a scratch copy of a corpus).
    let autocorrect = std::env::var_os("SPIKE_AUTOCORRECT").is_some_and(|v| v == "1");
    let t0 = Instant::now();
    let (mut parse_time, mut cop_time, mut json_time) =
        (Duration::ZERO, Duration::ZERO, Duration::ZERO);
    let (mut skipped, mut count) = (0usize, 0usize);
    let mut results = Vec::with_capacity(args.files.len());
    for path in &args.files {
        let src = std::fs::read(path).unwrap_or_else(|e| {
            eprintln!("cannot read {}: {e}", path.display());
            std::process::exit(1)
        });
        let tp = Instant::now();
        let parsed = ruby_prism::parse(&src);
        parse_time += tp.elapsed();
        let json = if parsed.errors().next().is_some() {
            // Upstream reports Lint/Syntax here; out of scope for the spike.
            skipped += 1;
            vec![]
        } else {
            let tc = Instant::now();
            let mut offenses = cop.check(&src, &parsed.node());
            offense::sort(&mut offenses);
            cop_time += tc.elapsed();
            count += offenses.len();
            let tj = Instant::now();
            let idx = LineIndex::new(&src);
            let json = offenses.iter().map(|o| o.to_json(&idx)).collect();
            json_time += tj.elapsed();
            if autocorrect {
                write_corrected(path, &src, &offenses);
            }
            json
        };
        results.push((path.to_string_lossy().into_owned(), json));
    }
    let tj = Instant::now();
    println!("{}", files_json(results));
    json_time += tj.elapsed();
    let secs = t0.elapsed().as_secs_f64();
    eprintln!(
        "native {}: {} files, {} offenses, {:.3}s total ({:.0} files/s), parse {:.3}s, cop {:.3}s, json output {:.3}s, {} skipped (syntax errors)",
        args.cop.as_deref().unwrap_or(""),
        args.files.len(),
        count,
        secs,
        args.files.len() as f64 / secs,
        parse_time.as_secs_f64(),
        cop_time.as_secs_f64(),
        json_time.as_secs_f64(),
        skipped
    );
}
