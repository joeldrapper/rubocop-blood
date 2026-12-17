//! The production bridge client: a lazily started pool of Ruby workers.
//!
//! Any number of runner threads call [`Pool::inspect`] concurrently. A call
//! takes an idle worker or waits for one to come free. The runner first puts
//! back a file that needs Ruby while no worker is free ([`Pool::idle_now`],
//! [`Pool::note_deferred`]) and inspects it after the others, so threads
//! keep inspecting native files while workers boot.
//!
//! The first file that needs Ruby starts a worker. Another starts only when
//! the files known to need Ruby (calls waiting plus files put back) would
//! keep the workers busy for longer than a worker takes to boot (~0.5 s,
//! measured): a worker that is up serves a file in milliseconds. So a run
//! that sends a few dozen files to Ruby starts one worker, and a run that
//! sends many still grows to `max_workers`. No worker is started until the
//! first call (or [`Pool::prewarm`], for runs whose configuration sends
//! every file), so a run that needs no Ruby cop never starts Ruby.
//!
//! Each worker remembers which configs and cop sets it has registered, so a
//! config document (~150 KB) and a cop list cross the pipe once per worker.
//! It keeps the [`worker_configs`] it used last: registering one more evicts
//! the least recently used (with its cop sets), which bounds a worker's
//! memory on a project with thousands of configurations.
//! A worker that dies, desynchronises or exceeds the per-request timeout is
//! killed and replaced; the file it was working on reports a failure.

use super::protocol::SourceFraming;
use super::worker::{SpawnOptions, Worker};
use crate::corrector::{Corrector, Node};
use crate::offense::{Edit, Offense, Severity};
use serde_json::{Value, json};
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

/// A resolved config as the worker takes it. `id` must be unique per
/// distinct document within a run.
#[derive(Clone, Debug)]
pub struct ConfigDoc {
    pub id: u64,
    pub bytes: Arc<Vec<u8>>,
}

/// A list of cop names to run, registered once per (worker, config).
/// `id` must be unique per distinct list within a run.
#[derive(Clone, Debug)]
pub struct CopSet {
    pub id: u64,
    pub names: Arc<Vec<String>>,
    /// The cops' autocorrect options (`cops` request `autocorrect`), for an
    /// autocorrecting run.
    pub autocorrect: Option<Value>,
    /// `--stdin` (`options[:stdin]`, which `Lint/ScriptPermission` checks).
    pub stdin: bool,
}

/// One offense from a worker, with what the corrector needs beyond `Offense`.
#[derive(Clone, Debug)]
pub struct BridgeOffense {
    pub offense: Offense,
    /// Whether the cop considers its correction safe (`None`: no correction).
    #[allow(dead_code)]
    pub safe: Option<bool>,
    /// `Offense#status` (autocorrecting cop sets only).
    pub status: Option<String>,
}

/// A cop error or warning the worker caught (upstream prints these).
#[derive(Clone, Debug)]
pub struct Diagnostic {
    /// `"error"` or `"warning"`.
    pub kind: String,
    pub cop: String,
    pub line: Option<u64>,
    pub column: Option<u64>,
    pub class: String,
    pub message: String,
    pub backtrace: Vec<String>,
}

#[derive(Debug, Default)]
pub struct FileResult {
    pub offenses: Vec<BridgeOffense>,
    pub diagnostics: Vec<Diagnostic>,
    /// The whole request failed (worker error, crash or timeout).
    pub failure: Option<String>,
    /// Upstream would have crashed on this file: an exception escaped
    /// `ProcessedSource` or the Commissioner. `CLI#run`'s output for it:
    /// the message, then the backtrace (upstream's frames up to the
    /// Commissioner), one per line.
    pub crash: Option<String>,
    /// The crash is a `RuboCop::Error` (a cop's `ValidationError`), which
    /// `CLI#run` prints as `Error: <message>` in red, without a backtrace;
    /// `crash` is then the message alone.
    pub crash_rubocop_error: bool,
    /// Cop names the worker does not know (first registration only).
    pub unknown_cops: Vec<String>,
    /// `ProcessedSource#valid_syntax?` as the worker saw it (`None` when the
    /// request failed).
    pub valid: Option<bool>,
    /// The Ruby a plugin made of the file (rubocop-md: Markdown with its
    /// prose commented out), when it is not the file itself. Directives
    /// apply to it, as upstream reads them from its comments.
    pub processed: Option<ProcessedRuby>,
    /// Autocorrecting cop sets: each cop's corrector (non-empty ones), in
    /// the order the worker ran the cops, with the cop class's
    /// `autocorrect_incompatible_with`.
    pub correctors: Vec<CopCorrector>,
    /// Autocorrecting cop sets: whether the non-correcting cops ran.
    pub others_ran: bool,
}

/// One cop's corrector from a worker.
#[derive(Debug)]
pub struct CopCorrector {
    pub cop: String,
    pub corrector: Corrector,
    pub incompatible: Vec<String>,
}

/// `ProcessedSource#buffer.source` and `#comments` of a preprocessed file,
/// comment ranges in bytes of `source`. Lines correspond one to one with
/// the file's lines.
#[derive(Debug, Default)]
pub struct ProcessedRuby {
    pub source: Vec<u8>,
    pub comments: Vec<(usize, usize)>,
}

#[derive(Clone, Debug)]
pub struct PoolOptions {
    pub max_workers: usize,
    pub cwd: Option<PathBuf>,
    pub timeout: Option<Duration>,
}

impl Default for PoolOptions {
    fn default() -> Self {
        let timeout = std::env::var("RUBOCOP_NATIVE_BRIDGE_TIMEOUT")
            .ok()
            .and_then(|s| s.parse::<f64>().ok())
            .map(Duration::from_secs_f64)
            .or(Some(Duration::from_secs(300)));
        PoolOptions {
            max_workers: std::thread::available_parallelism().map_or(4, |n| n.get()),
            cwd: None,
            timeout,
        }
    }
}

struct Slot {
    worker: Worker,
    /// Registered config ids, least recently used first.
    configs: Vec<u64>,
    sets: HashSet<(u64, u64)>,
}

/// How many configs a worker keeps registered (`RUBOCOP_NATIVE_WORKER_CONFIGS`,
/// default 32). A spec suite's 2,000 configs held by every worker cost about
/// 1.4 MB each per worker.
pub fn worker_configs() -> usize {
    static N: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("RUBOCOP_NATIVE_WORKER_CONFIGS")
            .ok()
            .and_then(|v| v.parse().ok())
            .filter(|&n: &usize| n > 0)
            .unwrap_or(32)
    })
}

impl Slot {
    /// Marks `id` used; false if the worker doesn't have it.
    fn touch(&mut self, id: u64) -> bool {
        touch(&mut self.configs, id)
    }

    /// The configs to evict so that one more fits.
    fn make_room(&mut self) -> Vec<u64> {
        make_room(&mut self.configs, &mut self.sets, worker_configs())
    }
}

fn touch(configs: &mut Vec<u64>, id: u64) -> bool {
    match configs.iter().position(|&c| c == id) {
        Some(i) => {
            let c = configs.remove(i);
            configs.push(c);
            true
        }
        None => false,
    }
}

fn make_room(configs: &mut Vec<u64>, sets: &mut HashSet<(u64, u64)>, cap: usize) -> Vec<u64> {
    let over = (configs.len() + 1).saturating_sub(cap.max(1));
    let evicted: Vec<u64> = configs.drain(..over).collect();
    sets.retain(|(c, _)| !evicted.contains(c));
    evicted
}

struct State {
    idle: Vec<Slot>,
    /// Workers alive or being spawned.
    count: usize,
    /// Workers checked out by `inspect` calls.
    busy: usize,
    /// `inspect` calls waiting for a worker.
    waiting: usize,
    /// Files the runner put back for later, still to be inspected.
    deferred: usize,
}

/// Until the first worker is up and a file has been inspected: a worker's
/// boot (process start, RuboCop loaded) and the time a file takes in Ruby.
const DEFAULT_BOOT_US: u64 = 500_000;
const DEFAULT_SERVICE_US: u64 = 5_000;

pub struct Pool {
    opts: PoolOptions,
    state: Mutex<State>,
    freed: Condvar,
    spawn_error: Mutex<Option<String>>,
    pub stats: Stats,
}

#[derive(Default)]
pub struct Stats {
    pub workers_started: AtomicUsize,
    pub requests: AtomicUsize,
    /// Wall time inside `inspect` calls, summed over threads (µs).
    pub busy_us: AtomicU64,
    /// Time from first spawn to first worker ready (µs).
    pub first_boot_us: AtomicU64,
    /// Waiting for a free worker (µs, summed over threads).
    pub wait_us: AtomicU64,
    /// The `inspect` round trips themselves (µs): the worker's time plus
    /// encoding, the pipe and decoding.
    pub rpc_us: AtomicU64,
    /// The worker's own split of its `inspect` time (µs): `parse_us`
    /// (ProcessedSource), `cops_us` (the Commissioner), `convert_us` (the
    /// response).
    pub parse_us: AtomicU64,
    pub cops_us: AtomicU64,
    pub convert_us: AtomicU64,
}

impl Pool {
    pub fn new(opts: PoolOptions) -> Arc<Pool> {
        Arc::new(Pool {
            opts,
            state: Mutex::new(State {
                idle: vec![],
                count: 0,
                busy: 0,
                waiting: 0,
                deferred: 0,
            }),
            freed: Condvar::new(),
            spawn_error: Mutex::new(None),
            stats: Stats::default(),
        })
    }

    #[allow(dead_code)]
    pub fn started(&self) -> bool {
        self.stats.workers_started.load(Ordering::Relaxed) > 0
    }

    /// Starts up to `n` workers in the background, so their boot overlaps
    /// with whatever the caller does next (discovery, native cops).
    pub fn prewarm(self: &Arc<Self>, n: usize) {
        let n = n.min(self.opts.max_workers);
        for _ in 0..n {
            {
                let mut st = self.state.lock().unwrap();
                if st.count >= n {
                    return;
                }
                st.count += 1;
            }
            let pool = Arc::clone(self);
            std::thread::spawn(move || match pool.spawn() {
                Ok(slot) => pool.put_back(slot),
                Err(e) => pool.spawn_failed(e),
            });
        }
    }

    /// Whether a worker is free right now (another call may take it first).
    pub fn idle_now(&self) -> bool {
        !self.state.lock().unwrap().idle.is_empty()
    }

    /// The runner put back a file that needs Ruby (no worker was free):
    /// count it as demand, and start a worker in the background if that
    /// demand calls for one.
    pub fn note_deferred(self: &Arc<Self>) {
        let mut st = self.state.lock().unwrap();
        st.deferred += 1;
        if !self.wants_worker(&st) {
            return;
        }
        st.count += 1;
        drop(st);
        let pool = Arc::clone(self);
        std::thread::spawn(move || match pool.spawn() {
            Ok(slot) => pool.put_back(slot),
            Err(e) => pool.spawn_failed(e),
        });
    }

    /// The runner is inspecting a file it put back.
    pub fn retry_deferred(&self) {
        let mut st = self.state.lock().unwrap();
        st.deferred = st.deferred.saturating_sub(1);
    }

    /// Whether to start one more worker: none is alive, or the files known
    /// to need Ruby would keep the workers (booting ones included) busy for
    /// longer than a new one takes to boot.
    fn wants_worker(&self, st: &State) -> bool {
        if st.count >= self.opts.max_workers.max(1) {
            return false;
        }
        if st.count == 0 {
            return true;
        }
        let requests = self.stats.requests.load(Ordering::Relaxed) as u64;
        let service_us = match requests {
            0 => DEFAULT_SERVICE_US,
            n => self.stats.rpc_us.load(Ordering::Relaxed) / n,
        };
        let boot_us = match self.stats.first_boot_us.load(Ordering::Relaxed) {
            0 => DEFAULT_BOOT_US,
            t => t,
        };
        let backlog = (st.waiting + st.deferred) as u64;
        backlog * service_us / st.count as u64 > boot_us
    }

    fn spawn(&self) -> Result<Slot, String> {
        let t0 = Instant::now();
        let w = Worker::spawn_with(&SpawnOptions {
            framing: SourceFraming::Binary,
            cwd: self.opts.cwd.clone(),
            timeout: self.opts.timeout,
        })
        .map_err(|e| format!("cannot start Ruby worker: {e}"))?;
        if self.stats.workers_started.fetch_add(1, Ordering::Relaxed) == 0 {
            self.stats
                .first_boot_us
                .store(t0.elapsed().as_micros() as u64, Ordering::Relaxed);
        }
        Ok(Slot {
            worker: w,
            configs: Vec::new(),
            sets: HashSet::new(),
        })
    }

    fn spawn_failed(&self, e: String) {
        self.spawn_error.lock().unwrap().get_or_insert(e);
        self.state.lock().unwrap().count -= 1;
        self.freed.notify_all();
    }

    /// A freshly spawned (prewarmed) worker joins the idle list.
    fn put_back(&self, slot: Slot) {
        self.state.lock().unwrap().idle.push(slot);
        self.freed.notify_one();
    }

    /// A checked-out worker is returned after a request.
    fn check_in(&self, slot: Slot) {
        let mut st = self.state.lock().unwrap();
        st.busy -= 1;
        st.idle.push(slot);
        drop(st);
        self.freed.notify_one();
    }

    fn checkout(&self) -> Result<Slot, String> {
        let mut st = self.state.lock().unwrap();
        st.waiting += 1;
        loop {
            if let Some(slot) = st.idle.pop() {
                st.waiting -= 1;
                st.busy += 1;
                return Ok(slot);
            }
            if st.count == 0
                && let Some(e) = self.spawn_error.lock().unwrap().clone()
            {
                st.waiting -= 1;
                return Err(e);
            }
            // No worker is free: start one if the demand calls for it.
            if self.wants_worker(&st) {
                // Counted as booting (neither busy nor idle) until it is up.
                st.count += 1;
                drop(st);
                let spawned = self.spawn();
                st = self.state.lock().unwrap();
                st.waiting -= 1;
                return match spawned {
                    Ok(slot) => {
                        st.busy += 1;
                        Ok(slot)
                    }
                    Err(e) => {
                        drop(st);
                        self.spawn_failed(e.clone());
                        Err(e)
                    }
                };
            }
            st = self.freed.wait(st).unwrap();
        }
    }

    fn discard(&self, mut slot: Slot) {
        slot.worker.kill();
        let mut st = self.state.lock().unwrap();
        st.count -= 1;
        st.busy -= 1;
        drop(st);
        self.freed.notify_all();
    }

    /// Runs `cops` (under `config`) on one file's source. `disabled` is the
    /// file's disabled line ranges as the protocol's `disabled` field
    /// (docs/bridge-protocol.md); `None` leaves every line enabled.
    /// `skip_others` (autocorrecting cop sets): the client's native cops
    /// corrected something, so the non-correcting cops need not run.
    pub fn inspect(
        &self,
        path: &Path,
        src: &[u8],
        config: &ConfigDoc,
        cops: &CopSet,
        disabled: Option<Value>,
        skip_others: bool,
    ) -> FileResult {
        let t0 = Instant::now();
        let r = self.inspect_inner(path, src, config, cops, disabled, skip_others);
        self.stats.requests.fetch_add(1, Ordering::Relaxed);
        self.stats
            .busy_us
            .fetch_add(t0.elapsed().as_micros() as u64, Ordering::Relaxed);
        r
    }

    fn inspect_inner(
        &self,
        path: &Path,
        src: &[u8],
        config: &ConfigDoc,
        cops: &CopSet,
        disabled: Option<Value>,
        skip_others: bool,
    ) -> FileResult {
        let t_wait = Instant::now();
        let mut slot = match self.checkout() {
            Ok(s) => s,
            Err(e) => return failure(e),
        };
        self.stats
            .wait_us
            .fetch_add(t_wait.elapsed().as_micros() as u64, Ordering::Relaxed);
        let mut result = FileResult::default();
        let resp = (|| -> std::io::Result<Value> {
            if !slot.touch(config.id) {
                let evict = slot.make_room();
                slot.worker
                    .register_config(config.id, &config.bytes, &evict)?;
                slot.configs.push(config.id);
            }
            if !slot.sets.contains(&(config.id, cops.id)) {
                let r = slot.worker.register_cops(
                    config.id,
                    cops.id,
                    &cops.names,
                    cops.autocorrect.as_ref(),
                    cops.stdin,
                )?;
                if r["ok"] != true {
                    return Ok(r);
                }
                if let Some(u) = r["unknown"].as_array() {
                    result.unknown_cops = u
                        .iter()
                        .filter_map(|v| v.as_str().map(String::from))
                        .collect();
                }
                slot.sets.insert((config.id, cops.id));
            }
            let abs = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
            let mut header = json!({"config": config.id, "cops": cops.id});
            super::protocol::set_path(&mut header, &abs);
            if let Some(d) = disabled {
                header["disabled"] = d;
            }
            if skip_others {
                header["others"] = json!("skip");
            }
            let t_rpc = Instant::now();
            let r = slot.worker.request("inspect", header, Some(src));
            self.stats
                .rpc_us
                .fetch_add(t_rpc.elapsed().as_micros() as u64, Ordering::Relaxed);
            r
        })();
        let resp = match resp {
            Ok(r) => {
                self.check_in(slot);
                r
            }
            Err(e) => {
                self.discard(slot);
                result.failure = Some(e.to_string());
                return result;
            }
        };
        if resp["ok"] != true && resp["crash"] == true {
            let e = &resp["error"];
            let mut text = e["message"].as_str().unwrap_or("").to_string();
            if resp["rubocop_error"] == true {
                result.crash = Some(text);
                result.crash_rubocop_error = true;
                return result;
            }
            for frame in e["backtrace"].as_array().into_iter().flatten() {
                text.push('\n');
                text.push_str(frame.as_str().unwrap_or(""));
            }
            result.crash = Some(text);
            return result;
        }
        if resp["ok"] != true {
            let e = &resp["error"];
            result.failure = Some(format!(
                "{}: {}",
                e["class"].as_str().unwrap_or("Error"),
                e["message"].as_str().unwrap_or("")
            ));
            return result;
        }
        let t = &resp["t"];
        for (key, stat) in [
            ("parse_us", &self.stats.parse_us),
            ("cops_us", &self.stats.cops_us),
            ("convert_us", &self.stats.convert_us),
        ] {
            stat.fetch_add(t[key].as_u64().unwrap_or(0), Ordering::Relaxed);
        }
        if let Some(list) = resp["offenses"].as_array() {
            result.offenses = list.iter().map(bridge_offense).collect();
        }
        if let Some(list) = resp["errors"].as_array() {
            result.diagnostics = list.iter().map(diagnostic).collect();
        }
        result.valid = resp["valid"].as_bool();
        result.others_ran = resp["others"] == true;
        if let Some(list) = resp["correctors"].as_array() {
            result.correctors = list
                .iter()
                .map(|c| CopCorrector {
                    cop: c["cop"].as_str().unwrap_or("").to_string(),
                    corrector: Corrector::from_nodes(src.len(), &nodes(&c["nodes"])),
                    incompatible: c["incompatible"]
                        .as_array()
                        .map(|l| {
                            l.iter()
                                .filter_map(|v| v.as_str().map(String::from))
                                .collect()
                        })
                        .unwrap_or_default(),
                })
                .collect();
        }
        let p = &resp["processed"];
        if let Some(source) = p["source"].as_str() {
            let u = |v: &Value| v.as_u64().unwrap_or(0) as usize;
            result.processed = Some(ProcessedRuby {
                source: source.as_bytes().to_vec(),
                comments: p["comments"]
                    .as_array()
                    .map(|cs| cs.iter().map(|c| (u(&c[0]), u(&c[1]))).collect())
                    .unwrap_or_default(),
            });
        }
        result
    }

    /// Shuts every idle worker down cleanly.
    pub fn shutdown(&self) {
        let idle = std::mem::take(&mut self.state.lock().unwrap().idle);
        for slot in idle {
            slot.worker.shutdown();
        }
    }
}

fn failure(e: String) -> FileResult {
    FileResult {
        failure: Some(e),
        ..FileResult::default()
    }
}

fn bridge_offense(o: &Value) -> BridgeOffense {
    let u = |v: &Value| v.as_u64().unwrap_or(0) as usize;
    let edits: Vec<Edit> = o["edits"]
        .as_array()
        .map(|es| {
            es.iter()
                .map(|e| Edit {
                    begin: u(&e[0]),
                    end: u(&e[1]),
                    replacement: edit_bytes(e),
                    replacement_json: edit_json(e),
                })
                .collect()
        })
        .unwrap_or_default();
    let (message, message_state) = message(&o["msg"]);
    BridgeOffense {
        safe: o["safe"].as_bool(),
        status: o["st"].as_str().map(String::from),
        offense: Offense {
            cop_name: o["cop"].as_str().unwrap_or("").to_string(),
            severity: o["sev"]
                .as_str()
                .and_then(Severity::parse)
                .unwrap_or(Severity::Warning),
            message,
            message_state,
            begin: u(&o["b"]),
            end: u(&o["e"]),
            correctable: o["correctable"] == true,
            correction_safe: o["safe"].as_bool().unwrap_or(true),
            global: o["global"] == true,
            edits,
            ..Offense::default()
        },
    }
}

/// Action trees (`[begin, end, insert_before, replacement, insert_after,
/// children?]`, text as a string or `{"b64": ...}`; a replacement that is
/// not a String is `{"class": ..., "text": ...}` or with `b64`).
fn nodes(v: &Value) -> Vec<Node> {
    let text = |t: &Value| -> Vec<u8> {
        if let Some(b) = t["b64"].as_str().and_then(base64_decode) {
            return b;
        }
        if let Some(s) = t["text"].as_str() {
            return s.as_bytes().to_vec();
        }
        t.as_str().unwrap_or("").as_bytes().to_vec()
    };
    v.as_array()
        .map(|list| {
            list.iter()
                .map(|n| Node {
                    begin: n[0].as_u64().unwrap_or(0) as usize,
                    end: n[1].as_u64().unwrap_or(0) as usize,
                    insert_before: text(&n[2]),
                    replacement: (!n[3].is_null()).then(|| text(&n[3])),
                    replacement_class: n[3]["class"].as_str().map(std::sync::Arc::from),
                    insert_after: text(&n[4]),
                    children: nodes(&n[5]),
                })
                .collect()
        })
        .unwrap_or_default()
}

/// An edit's replacement bytes: the worker sends text as element 2, and for
/// a replacement that is not valid UTF-8 (a binary-encoded source) the exact
/// bytes as base64 in element 3, with element 2 scrubbed for display.
pub fn edit_bytes(e: &Value) -> Vec<u8> {
    if let Some(b64) = e[3].as_str()
        && let Some(bytes) = base64_decode(b64)
    {
        return bytes;
    }
    e[2].as_str().unwrap_or("").as_bytes().to_vec()
}

/// An edit's `[begin, end, text, b64, json, state]` beyond its bytes: the
/// JSON text of a replacement that is not a string, or the Ruby state of
/// one that is not plain text.
pub fn edit_json(e: &Value) -> Option<crate::offense::ReplacementJson> {
    use crate::offense::ReplacementJson;
    if let Some(json) = e[4].as_str() {
        return Some(ReplacementJson::Object(json.to_string()));
    }
    e[5].is_object()
        .then(|| ReplacementJson::String(ruby_state(&e[5])))
}

/// The `enc` and `cr` of a string the worker sends with its state.
fn ruby_state(v: &Value) -> crate::rstring::State {
    use crate::rstring::{Cr, Enc, State};
    let enc = match v["enc"].as_str() {
        Some("ASCII-8BIT" | "BINARY") => Enc::Binary,
        _ => Enc::Utf8,
    };
    let cr = match v["cr"].as_str() {
        Some("7bit") => Some(Cr::SevenBit),
        Some("valid") => Some(Cr::Valid),
        Some("broken") => Some(Cr::Broken),
        _ => None,
    };
    State { enc, cr }
}

/// An offense's `msg` (a string, or the bytes, encoding and coderange of a
/// message that is not plain text) as `(message, message_state)`.
pub fn message(v: &Value) -> (String, Option<crate::rstring::State>) {
    use crate::rstring::RStr;
    if let Some(s) = v.as_str() {
        return (s.to_string(), None);
    }
    let Some(bytes) = v["b64"].as_str().and_then(base64_decode) else {
        return (String::new(), None);
    };
    let mut o = Offense::default();
    o.set_message_rstr(RStr::new(bytes, ruby_state(v)));
    (o.message, o.message_state)
}

/// Standard base64 (RFC 4648, padded), as Ruby's `strict_encode64` writes it.
fn base64_decode(s: &str) -> Option<Vec<u8>> {
    fn val(c: u8) -> Option<u32> {
        Some(match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return None,
        } as u32)
    }
    let s = s.as_bytes();
    if !s.len().is_multiple_of(4) {
        return None;
    }
    let mut out = Vec::with_capacity(s.len() / 4 * 3);
    for chunk in s.chunks(4) {
        let pad = chunk.iter().rev().take_while(|&&c| c == b'=').count();
        if pad > 2 {
            return None;
        }
        let mut n = 0u32;
        for &c in &chunk[..4 - pad] {
            n = (n << 6) | val(c)?;
        }
        n <<= 6 * pad as u32;
        let bytes = [(n >> 16) as u8, (n >> 8) as u8, n as u8];
        out.extend_from_slice(&bytes[..3 - pad]);
    }
    Some(out)
}

fn diagnostic(e: &Value) -> Diagnostic {
    let s = |k: &str| e[k].as_str().unwrap_or("").to_string();
    Diagnostic {
        kind: s("kind"),
        cop: s("cop"),
        line: e["line"].as_u64(),
        column: e["column"].as_u64(),
        class: s("class"),
        message: s("message"),
        backtrace: e["backtrace"]
            .as_array()
            .map(|b| {
                b.iter()
                    .filter_map(|x| x.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn workers_keep_their_most_recently_used_configs() {
        let (mut configs, mut sets) = (vec![], HashSet::new());
        for id in 1..=3 {
            assert!(make_room(&mut configs, &mut sets, 3).is_empty());
            configs.push(id);
            sets.insert((id, 10 + id));
        }
        assert!(touch(&mut configs, 1));
        assert!(!touch(&mut configs, 4));
        assert_eq!(make_room(&mut configs, &mut sets, 3), vec![2]);
        assert_eq!(configs, vec![3, 1]);
        assert_eq!(sets, HashSet::from([(1, 11), (3, 13)]));
    }

    #[test]
    fn edit_bytes_prefers_exact_base64_bytes() {
        let e = serde_json::json!([0, 1, "\u{fffd}", "/w=="]);
        assert_eq!(edit_bytes(&e), vec![0xff]);
        let e = serde_json::json!([0, 1, "ok"]);
        assert_eq!(edit_bytes(&e), b"ok".to_vec());
        assert_eq!(base64_decode("aGVsbG8="), Some(b"hello".to_vec()));
        assert_eq!(base64_decode("aGk="), Some(b"hi".to_vec()));
    }

    #[test]
    fn nodes_keep_the_class_of_an_object_replacement() {
        let v = serde_json::json!([
            [0, 6, "", {"class": "Symbol", "text": "$stdout"}, ""],
            [7, 8, "(", "x", ")", [[7, 8, "", {"class": "Array", "b64": "/w=="}, ""]]]
        ]);
        let n = nodes(&v);
        assert_eq!(n[0].replacement.as_deref(), Some(&b"$stdout"[..]));
        assert_eq!(n[0].replacement_class.as_deref(), Some("Symbol"));
        assert_eq!(n[1].replacement.as_deref(), Some(&b"x"[..]));
        assert_eq!(n[1].replacement_class, None);
        assert_eq!(n[1].insert_before, b"(");
        assert_eq!(n[1].children[0].replacement.as_deref(), Some(&[0xff][..]));
        assert_eq!(n[1].children[0].replacement_class.as_deref(), Some("Array"));
    }
}
