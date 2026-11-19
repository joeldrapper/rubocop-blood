//! rubocop-native: milestone 0 spike.
//!
//! Subcommands (all read the files to inspect, one path per line, from
//! `--files-from FILE`, typically the output of `rubocop -L`):
//!
//!   spike parse  --files-from F
//!       Parse every file with Prism and report throughput on stderr.
//!   spike native --cop NAME --files-from F [--config CONFIG.json]
//!       Run one native cop; print RuboCop-style JSON on stdout.
//!   spike bridge --cop NAME --files-from F [--config CONFIG.json] [--workers N]
//!       Run one cop through the Ruby bridge; print RuboCop-style JSON on stdout.

mod bridge;
mod cli;
mod config;
mod cops;
#[allow(dead_code, unused_imports)] // wired into the runner at integration
mod directives;
mod discovery;
mod formatter;
mod offense;
mod source;

use serde_json::{Value, json};
use std::path::PathBuf;
use std::time::Instant;

pub struct Args {
    pub cmd: String,
    pub cop: Option<String>,
    pub files: Vec<PathBuf>,
    pub config: Option<PathBuf>,
    pub workers: usize,
}

fn parse_args() -> Args {
    let mut it = std::env::args().skip(1);
    let usage = "usage: rubocop-native spike <parse|native|bridge> --files-from F [--cop NAME] [--config C.json] [--workers N]";
    if it.next().as_deref() != Some("spike") {
        eprintln!("{usage}");
        std::process::exit(2);
    }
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

fn main() {
    let args = parse_args();
    match args.cmd.as_str() {
        "parse" => spike_parse(&args),
        "native" => cops::spike_native(&args),
        "bridge" => bridge::spike_bridge(&args),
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
