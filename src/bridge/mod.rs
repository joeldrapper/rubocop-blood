//! Ruby bridge client (spike).
//!
//! Cops that are not native run in a pool of long-lived Ruby worker processes
//! (`ruby/worker.rb`), spoken to over stdin/stdout with the protocol in
//! docs/bridge-protocol.md. Workers are spawned lazily: a pool thread starts
//! its worker when it picks up its first file, so a run whose cops are all
//! native never starts Ruby.
//!
//! `spike bridge --cop C --files-from F [--config C.json] [--workers N]`
//!
//! `--cop` is a comma-separated list of cop names; `@enabled` stands for
//! every cop enabled in the resolved config. Measurement modes:
//!
//! - `@echo`: send each file and get an empty answer (no parse, no cops).
//! - `@parse`: parse each file in the worker, run no cops.
//! - `@boot[:COPS]`: spawn `--workers` workers one after another and time
//!   spawn -> ready; with `:COPS`, also time to the first file's result.
//! - `@framing`: echo large payloads, raw bytes vs JSON-escaped strings.
//!
//! `RUBOCOP_NATIVE_RUBY` picks the `ruby` binary (`/bin/false` proves a run
//! needs no bridge); `RUBOCOP_NATIVE_RUBY_FLAGS` adds `ruby` flags (e.g. `--yjit`);
//! `RUBOCOP_NATIVE_SOURCE_FRAMING=json` sends sources as JSON strings.
//!
//! Output: RuboCop `--format json`-shaped results on stdout (inspect mode),
//! timings on stderr.

pub mod pool;
mod protocol;
mod worker;

use crate::offense::{Edit, Offense, Severity, sort};
use crate::source::LineIndex;
use crate::spike::Args;
use protocol::SourceFraming;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use worker::Worker;

const CONFIG_ID: u64 = 1;
const COP_SET_ID: u64 = 1;

#[derive(Clone)]
enum Mode {
    Inspect(Vec<String>),
    Parse,
    Echo,
}

impl Mode {
    fn op(&self) -> &'static str {
        match self {
            Mode::Inspect(_) => "inspect",
            Mode::Parse => "parse",
            Mode::Echo => "echo",
        }
    }
}

fn die(msg: impl std::fmt::Display) -> ! {
    eprintln!("rubocop-native bridge: {msg}");
    std::process::exit(2)
}

pub fn spike_bridge(args: &Args) {
    let t0 = Instant::now();
    let cop = args
        .cop
        .as_deref()
        .unwrap_or_else(|| die("--cop is required"));
    let framing = match std::env::var("RUBOCOP_NATIVE_SOURCE_FRAMING").as_deref() {
        Ok("json") => SourceFraming::JsonString,
        _ => SourceFraming::Binary,
    };
    if cop == "@framing" {
        return framing_bench(args);
    }
    let config = Config::load(args);
    if let Some(rest) = cop.strip_prefix("@boot") {
        let cops = rest.strip_prefix(':').map(|c| config.cop_names(c));
        return boot_bench(args, &config, cops, framing);
    }
    let mode = match cop {
        "@echo" => Mode::Echo,
        "@parse" => Mode::Parse,
        _ => Mode::Inspect(config.cop_names(cop)),
    };
    let run = run_pool(args, &config, &mode, framing, t0);

    let tw = Instant::now();
    if let Mode::Inspect(_) = mode {
        let results = args
            .files
            .iter()
            .zip(run.outputs)
            .map(|(path, out)| (path.to_string_lossy().into_owned(), out.unwrap_or_default()))
            .collect();
        let stdout = std::io::stdout().lock();
        let mut w = std::io::BufWriter::new(stdout);
        serde_json::to_writer(&mut w, &crate::spike::files_json(results)).expect("write stdout");
        std::io::Write::write_all(&mut w, b"\n").expect("write stdout");
    }
    let output_time = tw.elapsed();
    report(
        &config,
        &mode,
        framing,
        &run.threads,
        t0.elapsed(),
        output_time,
        run.first_result,
    );
}

/// The resolved config (dump_config.rb output), sent verbatim to workers.
struct Config {
    bytes: Vec<u8>,
    origin: String,
    load_time: Duration,
}

impl Config {
    fn load(args: &Args) -> Config {
        let t = Instant::now();
        let (bytes, origin) = match &args.config {
            Some(p) => (
                std::fs::read(p).unwrap_or_else(|e| die(format!("read {}: {e}", p.display()))),
                p.display().to_string(),
            ),
            None => {
                let cwd = std::env::current_dir().expect("cwd");
                let script = format!("{}/ruby/dump_config.rb", env!("CARGO_MANIFEST_DIR"));
                let out = std::process::Command::new(worker::ruby_bin())
                    .arg(&script)
                    .arg(&cwd)
                    .stderr(std::process::Stdio::inherit())
                    .output()
                    .unwrap_or_else(|e| die(format!("run {script}: {e}")));
                if !out.status.success() {
                    die(format!("{script} failed: {}", out.status));
                }
                (out.stdout, format!("dump_config.rb {}", cwd.display()))
            }
        };
        Config {
            bytes,
            origin,
            load_time: t.elapsed(),
        }
    }

    /// Expands a `--cop` value: comma-separated names, `@enabled` for every
    /// cop the config enables. Order kept, duplicates dropped.
    fn cop_names(&self, spec: &str) -> Vec<String> {
        let mut names: Vec<String> = Vec::new();
        for part in spec.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            if part == "@enabled" {
                let doc: Value = serde_json::from_slice(&self.bytes)
                    .unwrap_or_else(|e| die(format!("config is not JSON: {e}")));
                let enabled = doc["enabled_cops"]
                    .as_array()
                    .unwrap_or_else(|| die("config has no enabled_cops"));
                names.extend(enabled.iter().filter_map(|v| v.as_str().map(String::from)));
            } else {
                names.push(part.to_string());
            }
        }
        let mut seen = std::collections::HashSet::new();
        names.retain(|n| seen.insert(n.clone()));
        names
    }
}

/// Client-side measurements of one request.
#[derive(Clone, Copy, Default)]
struct Stat {
    /// Write of the request to parse of the response, as the client saw it.
    rtt_us: u64,
    /// The worker's own time for the request (read of payload excluded).
    worker_us: u64,
    parse_us: u64,
    cops_us: u64,
    convert_us: u64,
    bytes: usize,
}

#[derive(Default)]
struct ThreadReport {
    boot: Option<Duration>,
    boot_internal_us: u64,
    /// Config + cop set registration, client-observed.
    setup: Duration,
    setup_worker_us: u64,
    stats: Vec<Stat>,
    read_time: Duration,
    respawns: usize,
    errors: usize,
    outputs: Vec<(usize, Vec<Value>)>,
}

struct Run {
    outputs: Vec<Option<Vec<Value>>>,
    threads: Vec<ThreadReport>,
    first_result: Option<Duration>,
}

fn start_worker(
    config: &Config,
    mode: &Mode,
    framing: SourceFraming,
    rep: &mut ThreadReport,
) -> std::io::Result<Worker> {
    let mut w = Worker::spawn(framing)?;
    rep.boot.get_or_insert(w.boot);
    if rep.boot_internal_us == 0 {
        rep.boot_internal_us = w.hello["boot_us"].as_u64().unwrap_or(0);
    }
    let t = Instant::now();
    if !matches!(mode, Mode::Echo) {
        let r = w.register_config(CONFIG_ID, &config.bytes, &[])?;
        rep.setup_worker_us += r["t"]["total_us"].as_u64().unwrap_or(0);
    }
    if let Mode::Inspect(cops) = mode {
        let r = w.register_cops(CONFIG_ID, COP_SET_ID, cops, None, false)?;
        if r["ok"] != true {
            return Err(std::io::Error::other(format!("cops failed: {}", r["error"])));
        }
        rep.setup_worker_us += r["t"]["total_us"].as_u64().unwrap_or(0);
        if let Some(unknown) = r["unknown"].as_array().filter(|u| !u.is_empty())
            && rep.respawns == 0
        {
            eprintln!(
                "rubocop-native bridge: unknown cops: {}",
                Value::from(unknown.clone())
            );
        }
    }
    rep.setup += t.elapsed();
    Ok(w)
}

fn run_pool(args: &Args, config: &Config, mode: &Mode, framing: SourceFraming, t0: Instant) -> Run {
    let files = &args.files;
    let next = AtomicUsize::new(0);
    let first = std::sync::Mutex::new(None::<Duration>);
    // Lazily: no cops to run means no Ruby at all.
    let n = if matches!(mode, Mode::Inspect(c) if c.is_empty()) {
        0
    } else {
        args.workers.max(1).min(files.len())
    };
    let threads: Vec<ThreadReport> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..n)
            .map(|_| {
                s.spawn(|| {
                    let mut rep = ThreadReport::default();
                    let mut w: Option<Worker> = None;
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(path) = files.get(i) else { break };
                        let tr = Instant::now();
                        let src = match std::fs::read(path) {
                            Ok(s) => s,
                            Err(e) => {
                                eprintln!("rubocop-native bridge: read {}: {e}", path.display());
                                rep.errors += 1;
                                continue;
                            }
                        };
                        rep.read_time += tr.elapsed();
                        if w.is_none() {
                            match start_worker(config, mode, framing, &mut rep) {
                                Ok(x) => w = Some(x),
                                Err(e) => die(format!("cannot start worker: {e}")),
                            }
                        }
                        let worker = w.as_mut().unwrap();
                        match inspect_one(worker, mode, path, &src) {
                            Ok((stat, offenses, errors)) => {
                                rep.stats.push(stat);
                                for e in &errors {
                                    eprintln!("{e}");
                                }
                                rep.errors += errors.len();
                                rep.outputs.push((i, offenses));
                                let mut f = first.lock().unwrap();
                                f.get_or_insert_with(|| t0.elapsed());
                            }
                            Err(e) => {
                                // The worker is gone or out of sync: report the
                                // file, start a fresh worker for the next one.
                                eprintln!(
                                    "rubocop-native bridge: worker failed on {}: {e}",
                                    path.display()
                                );
                                rep.errors += 1;
                                rep.respawns += 1;
                                w.take().unwrap().kill();
                            }
                        }
                    }
                    if let Some(w) = w {
                        w.shutdown();
                    }
                    rep
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("bridge thread panicked"))
            .collect()
    });
    let mut outputs: Vec<Option<Vec<Value>>> = vec![None; files.len()];
    let mut threads = threads;
    for t in &mut threads {
        for (i, o) in t.outputs.drain(..) {
            outputs[i] = Some(o);
        }
    }
    Run {
        outputs,
        threads,
        first_result: first.into_inner().unwrap(),
    }
}

/// One request for one file; returns its stats, JSON offenses and error lines.
fn inspect_one(
    w: &mut Worker,
    mode: &Mode,
    path: &Path,
    src: &[u8],
) -> std::io::Result<(Stat, Vec<Value>, Vec<String>)> {
    let abs: PathBuf = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let mut header = match mode {
        Mode::Inspect(_) => json!({"config": CONFIG_ID, "cops": COP_SET_ID}),
        Mode::Parse => json!({"config": CONFIG_ID}),
        Mode::Echo => json!({}),
    };
    if !matches!(mode, Mode::Echo) {
        protocol::set_path(&mut header, &abs);
    }
    let tq = Instant::now();
    let resp = w.request(mode.op(), header, Some(src))?;
    let rtt = tq.elapsed();
    let t = &resp["t"];
    let us = |k: &str| t[k].as_u64().unwrap_or(0);
    let stat = Stat {
        rtt_us: rtt.as_micros() as u64,
        worker_us: us("total_us"),
        parse_us: us("parse_us"),
        cops_us: us("cops_us"),
        convert_us: us("convert_us"),
        bytes: src.len(),
    };
    let shown = path.display();
    if resp["ok"] != true {
        let e = &resp["error"];
        return Ok((
            stat,
            vec![],
            vec![format!(
                "An error occurred while inspecting {shown}: {}: {}",
                e["class"], e["message"]
            )],
        ));
    }
    let errors = resp["errors"]
        .as_array()
        .map(|errs| {
            errs.iter()
                .map(|e| {
                    let loc = match (e["line"].as_u64(), e["column"].as_u64()) {
                        (Some(l), Some(c)) => format!(":{l}:{c}"),
                        (Some(l), None) => format!(":{l}"),
                        _ => String::new(),
                    };
                    let cop = e["cop"].as_str().unwrap_or("?");
                    if e["kind"] == "warning" {
                        format!("{} (from file: {shown}{loc})", e["message"].as_str().unwrap_or(""))
                    } else {
                        format!("An error occurred while {cop} cop was inspecting {shown}{loc}. ({}: {})", e["class"].as_str().unwrap_or(""), e["message"].as_str().unwrap_or(""))
                    }
                })
                .collect()
        })
        .unwrap_or_default();
    let offenses = match resp["offenses"].as_array() {
        Some(list) => to_offenses(list, src),
        None => vec![],
    };
    Ok((stat, offenses, errors))
}

fn to_offenses(list: &[Value], src: &[u8]) -> Vec<Value> {
    let u = |v: &Value| v.as_u64().unwrap_or(0) as usize;
    let mut offenses: Vec<Offense> = list
        .iter()
        .map(|o| Offense {
            cop_name: o["cop"].as_str().unwrap_or("").to_string(),
            severity: o["sev"]
                .as_str()
                .and_then(Severity::parse)
                .unwrap_or(Severity::Warning),
            message: pool::message(&o["msg"]).0,
            begin: u(&o["b"]),
            end: u(&o["e"]),
            correctable: o["correctable"] == true,
            edits: o["edits"]
                .as_array()
                .map(|es| {
                    es.iter()
                        .map(|e| Edit {
                            begin: u(&e[0]),
                            end: u(&e[1]),
                            replacement: pool::edit_bytes(e),
                            replacement_json: pool::edit_json(e),
                        })
                        .collect()
                })
                .unwrap_or_default(),
            ..Default::default()
        })
        .collect();
    sort(&mut offenses);
    let idx = LineIndex::new(src);
    offenses.iter().map(|o| o.to_json(&idx)).collect()
}

fn pct(sorted: &[u64], p: f64) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let i = ((sorted.len() as f64 - 1.0) * p).round() as usize;
    sorted[i]
}

fn median_d(v: &mut [Duration]) -> Duration {
    v.sort();
    if v.is_empty() {
        Duration::ZERO
    } else {
        v[v.len() / 2]
    }
}

#[allow(clippy::too_many_arguments)]
fn report(
    config: &Config,
    mode: &Mode,
    framing: SourceFraming,
    threads: &[ThreadReport],
    wall: Duration,
    output: Duration,
    first: Option<Duration>,
) {
    let stats: Vec<Stat> = threads
        .iter()
        .flat_map(|t| t.stats.iter().copied())
        .collect();
    let s = |f: fn(&Stat) -> u64| stats.iter().map(f).sum::<u64>() as f64 / 1e6;
    let mut overhead: Vec<u64> = stats
        .iter()
        .map(|s| s.rtt_us.saturating_sub(s.worker_us))
        .collect();
    overhead.sort_unstable();
    let mut rtt: Vec<u64> = stats.iter().map(|s| s.rtt_us).collect();
    rtt.sort_unstable();
    let mut boots: Vec<Duration> = threads.iter().filter_map(|t| t.boot).collect();
    let boot_max = boots.iter().max().copied().unwrap_or_default();
    let boot_med = median_d(&mut boots);
    let mut setups: Vec<Duration> = threads
        .iter()
        .filter(|t| t.boot.is_some())
        .map(|t| t.setup)
        .collect();
    let setup_med = median_d(&mut setups);
    let bytes: usize = stats.iter().map(|s| s.bytes).sum();
    let what = match mode {
        Mode::Inspect(c) => format!("inspect, {} cops", c.len()),
        Mode::Parse => "parse".into(),
        Mode::Echo => "echo".into(),
    };
    let ms = |d: Duration| d.as_secs_f64() * 1e3;
    eprintln!(
        "bridge: {what}; {} files ({:.1} MB), {} workers started, source framing {framing:?}",
        stats.len(),
        bytes as f64 / 1e6,
        boots.len()
    );
    eprintln!(
        "  config: {} ({:.0} ms, {:.0} KB)",
        config.origin,
        ms(config.load_time),
        config.bytes.len() as f64 / 1e3
    );
    eprintln!(
        "  worker boot (spawn -> hello): median {:.0} ms, max {:.0} ms (in-Ruby require: median {:.0} ms); config+cops registration: median {:.0} ms",
        ms(boot_med),
        ms(boot_max),
        {
            let mut v: Vec<u64> = threads
                .iter()
                .filter(|t| t.boot.is_some())
                .map(|t| t.boot_internal_us)
                .collect();
            v.sort_unstable();
            pct(&v, 0.5) as f64 / 1e3
        },
        ms(setup_med)
    );
    if let Some(f) = first {
        eprintln!("  time to first result: {:.0} ms", ms(f));
    }
    eprintln!(
        "  wall: {:.3} s (output {:.0} ms); {:.0} files/s",
        wall.as_secs_f64(),
        ms(output),
        stats.len() as f64 / wall.as_secs_f64()
    );
    eprintln!(
        "  waiting on workers (sum of round trips over {} threads): {:.3} s",
        threads.len(),
        s(|s| s.rtt_us)
    );
    eprintln!(
        "  in-worker: {:.3} s = parse {:.3} s + cops {:.3} s + offset/convert {:.3} s + other {:.3} s",
        s(|s| s.worker_us),
        s(|s| s.parse_us),
        s(|s| s.cops_us),
        s(|s| s.convert_us),
        s(|s| s
            .worker_us
            .saturating_sub(s.parse_us + s.cops_us + s.convert_us))
    );
    eprintln!(
        "  per-file round trip: median {} us, p99 {} us; overhead (round trip - in-worker): median {} us, p99 {} us, max {} us, total {:.3} s",
        pct(&rtt, 0.5),
        pct(&rtt, 0.99),
        pct(&overhead, 0.5),
        pct(&overhead, 0.99),
        overhead.last().copied().unwrap_or(0),
        overhead.iter().sum::<u64>() as f64 / 1e6
    );
    let read: Duration = threads.iter().map(|t| t.read_time).sum();
    let respawns: usize = threads.iter().map(|t| t.respawns).sum();
    let errors: usize = threads.iter().map(|t| t.errors).sum();
    eprintln!(
        "  file reads {:.0} ms; errors {errors}; worker respawns {respawns}",
        ms(read)
    );
    for (i, t) in threads.iter().enumerate() {
        let busy: u64 = t.stats.iter().map(|s| s.worker_us).sum();
        eprintln!(
            "  thread {i}: {} files, boot {:.0} ms, setup {:.0} ms (in-worker {:.0} ms), in-worker {:.3} s",
            t.stats.len(),
            t.boot.map(ms).unwrap_or(0.0),
            ms(t.setup),
            t.setup_worker_us as f64 / 1e3,
            busy as f64 / 1e6
        );
    }
}

/// `@boot[:COPS]`: spawn `--workers` workers one after another; time spawn ->
/// hello, and with COPS also registration and the first file's result.
fn boot_bench(args: &Args, config: &Config, cops: Option<Vec<String>>, framing: SourceFraming) {
    let n = args.workers.max(1);
    let mut boot = vec![];
    let mut internal = vec![];
    let mut setup = vec![];
    let mut first = vec![];
    let mut total = vec![];
    let file = args.files.first();
    for _ in 0..n {
        let t0 = Instant::now();
        let mut w = Worker::spawn(framing).unwrap_or_else(|e| die(e));
        boot.push(w.boot);
        internal.push(Duration::from_micros(
            w.hello["boot_us"].as_u64().unwrap_or(0),
        ));
        if let (Some(cops), Some(file)) = (&cops, file) {
            let src = std::fs::read(file).unwrap_or_else(|e| die(e));
            let ts = Instant::now();
            w.register_config(CONFIG_ID, &config.bytes, &[])
                .unwrap_or_else(|e| die(e));
            let r = w
                .register_cops(CONFIG_ID, COP_SET_ID, cops, None, false)
                .unwrap_or_else(|e| die(e));
            if r["ok"] != true {
                die(format!("cops failed: {}", r["error"]));
            }
            setup.push(ts.elapsed());
            let tf = Instant::now();
            let mode = Mode::Inspect(cops.clone());
            let (_, offs, _) = inspect_one(&mut w, &mode, file, &src).unwrap_or_else(|e| die(e));
            first.push(tf.elapsed());
            total.push(t0.elapsed());
            let _ = offs;
        }
        w.shutdown();
    }
    let show = |name: &str, v: &mut Vec<Duration>| {
        if v.is_empty() {
            return;
        }
        let all: Vec<String> = v
            .iter()
            .map(|d| format!("{:.0}", d.as_secs_f64() * 1e3))
            .collect();
        let med = median_d(v);
        eprintln!(
            "  {name}: median {:.1} ms, min {:.1}, max {:.1}  [{}]",
            med.as_secs_f64() * 1e3,
            v[0].as_secs_f64() * 1e3,
            v[v.len() - 1].as_secs_f64() * 1e3,
            all.join(" ")
        );
    };
    eprintln!(
        "boot bench: {n} workers, ruby flags {:?}",
        worker::ruby_flags()
    );
    show("spawn -> hello", &mut boot);
    show("in-Ruby (script start -> hello)", &mut internal);
    if let Some(c) = &cops {
        eprintln!(
            "  first file: {} ({} cops)",
            file.map(|f| f.display().to_string()).unwrap_or_default(),
            c.len()
        );
    }
    show("config + cop set registration", &mut setup);
    show("first inspect round trip", &mut first);
    show("spawn -> first result", &mut total);
}

/// `@framing`: throughput of the framing for large payloads, raw bytes vs
/// JSON-escaped strings, built from the (UTF-8) files given.
fn framing_bench(args: &Args) {
    let mut corpus = Vec::new();
    for f in &args.files {
        if let Ok(b) = std::fs::read(f)
            && std::str::from_utf8(&b).is_ok()
        {
            corpus.extend_from_slice(&b);
        }
        if corpus.len() > 16 << 20 {
            break;
        }
    }
    let mut w = Worker::spawn(SourceFraming::Binary).unwrap_or_else(|e| die(e));
    eprintln!("framing bench (echo; round trip incl. worker read/parse of the request):");
    for size in [4usize << 10, 64 << 10, 1 << 20, 8 << 20] {
        if corpus.len() < size {
            break;
        }
        let mut cut = size;
        while std::str::from_utf8(&corpus[..cut]).is_err() {
            cut -= 1;
        }
        let payload = &corpus[..cut];
        let reps = (64usize << 20).div_ceil(size).clamp(5, 2000);
        for framing in [SourceFraming::Binary, SourceFraming::JsonString] {
            w.framing = framing;
            let mut v = Vec::with_capacity(reps);
            for _ in 0..reps {
                let t = Instant::now();
                let r = w
                    .request_ok("echo", json!({}), Some(payload))
                    .unwrap_or_else(|e| die(e));
                v.push(t.elapsed().as_micros() as u64);
                assert_eq!(r["len"].as_u64(), Some(payload.len() as u64));
            }
            v.sort_unstable();
            let med = pct(&v, 0.5);
            eprintln!(
                "  {:>6} KB {:<10}: median {:>6} us, p99 {:>6} us, {:>6.0} MB/s",
                size >> 10,
                format!("{framing:?}"),
                med,
                pct(&v, 0.99),
                payload.len() as f64 / med.max(1) as f64
            );
        }
    }
    w.shutdown();
}
