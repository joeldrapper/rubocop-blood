//! One Ruby worker process (`ruby ruby/worker.rb`) and its pipe.

use super::protocol::{self, PROTOCOL_VERSION, SourceFraming};
use serde_json::{Map, Value, json};
use std::io::{self, BufReader, BufWriter};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::time::{Duration, Instant};

/// The worker script, embedded so the binary works from any directory.
const WORKER_RB: &str = include_str!("../../ruby/worker.rb");

/// Path of the worker script on disk. `RUBOCOP_NATIVE_WORKER` overrides it
/// (development); otherwise the embedded copy is written once to the user's
/// cache directory, under a name that changes with its content.
pub fn worker_script() -> PathBuf {
    if let Some(p) = std::env::var_os("RUBOCOP_NATIVE_WORKER") {
        return PathBuf::from(p);
    }
    let dev = Path::new(env!("CARGO_MANIFEST_DIR")).join("ruby/worker.rb");
    if dev.is_file() && std::fs::read(&dev).is_ok_and(|b| b == WORKER_RB.as_bytes()) {
        return dev;
    }
    let mut h: u64 = 0xcbf29ce484222325;
    for b in WORKER_RB.bytes() {
        h = (h ^ b as u64).wrapping_mul(0x100000001b3);
    }
    let base = cache_dir();
    let path = base.join(format!("worker-{h:016x}.rb"));
    if !path.is_file() {
        let _ = std::fs::create_dir_all(&base);
        let tmp = base.join(format!("worker-{h:016x}.{}.tmp", std::process::id()));
        if std::fs::write(&tmp, WORKER_RB).is_ok() {
            let _ = std::fs::rename(&tmp, &path);
        }
    }
    path
}

/// rubocop-native's own cache directory (the extracted worker script, the
/// worker's compile cache).
fn cache_dir() -> PathBuf {
    std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))
        .unwrap_or_else(std::env::temp_dir)
        .join("rubocop-native")
}

/// How to start a worker.
#[derive(Clone, Debug)]
pub struct SpawnOptions {
    pub framing: SourceFraming,
    /// Working directory of the worker (upstream's cwd, for cops that
    /// resolve paths against it).
    pub cwd: Option<PathBuf>,
    /// Longest wait for any one response; `None` waits forever.
    pub timeout: Option<Duration>,
}

/// The `ruby` that runs workers: `RUBOCOP_NATIVE_RUBY`, as for the config
/// helper (`/bin/false` makes any run that needs the bridge fail).
pub fn ruby_bin() -> std::ffi::OsString {
    std::env::var_os("RUBOCOP_NATIVE_RUBY").unwrap_or_else(|| "ruby".into())
}

/// Extra `ruby` flags, e.g. `RUBOCOP_NATIVE_RUBY_FLAGS="--yjit"`.
pub fn ruby_flags() -> Vec<String> {
    std::env::var("RUBOCOP_NATIVE_RUBY_FLAGS")
        .map(|s| s.split_whitespace().map(String::from).collect())
        .unwrap_or_default()
}

pub struct Worker {
    child: Child,
    /// Encoded requests, written by a dedicated thread so that a worker
    /// that stops reading can't block the caller past the timeout.
    tx: Option<Sender<Vec<u8>>>,
    /// Responses, read by a dedicated thread so that a wait can time out.
    rx: Receiver<io::Result<Value>>,
    timeout: Option<Duration>,
    seq: u64,
    pub framing: SourceFraming,
    /// The worker's `hello` message.
    pub hello: Value,
    /// Spawn until `hello` was read.
    pub boot: Duration,
}

impl Worker {
    /// Spawns a worker and waits for its handshake.
    pub fn spawn(framing: SourceFraming) -> io::Result<Worker> {
        Self::spawn_with(&SpawnOptions {
            framing,
            cwd: None,
            timeout: None,
        })
    }

    /// Spawns a worker and waits for its handshake (bounded by the timeout).
    pub fn spawn_with(opts: &SpawnOptions) -> io::Result<Worker> {
        let t0 = Instant::now();
        let mut cmd = Command::new(ruby_bin());
        cmd.args(ruby_flags())
            .arg(worker_script())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        if let Some(dir) = &opts.cwd {
            cmd.current_dir(dir);
        }
        // The worker's compile cache (ruby/worker.rb); set it empty to
        // turn it off.
        if std::env::var_os("RUBOCOP_NATIVE_ISEQ_CACHE").is_none() {
            cmd.env("RUBOCOP_NATIVE_ISEQ_CACHE", cache_dir().join("iseq"));
        }
        let mut child = cmd.spawn()?;
        let mut stdin = BufWriter::with_capacity(1 << 16, child.stdin.take().unwrap());
        let (req_tx, req_rx) = channel::<Vec<u8>>();
        std::thread::Builder::new()
            .name("bridge-writer".into())
            .spawn(move || {
                use std::io::Write;
                for msg in req_rx {
                    if stdin.write_all(&msg).and_then(|_| stdin.flush()).is_err() {
                        break;
                    }
                }
            })?;
        let mut stdout = BufReader::with_capacity(1 << 16, child.stdout.take().unwrap());
        let (tx, rx) = channel();
        std::thread::Builder::new()
            .name("bridge-reader".into())
            .spawn(move || {
                let mut buf = Vec::new();
                loop {
                    let msg = protocol::read_message(&mut stdout, &mut buf);
                    let stop = !matches!(msg, Ok(Some(_)));
                    let item = match msg {
                        Ok(Some(v)) => Ok(v),
                        Ok(None) => Err(io::Error::new(
                            io::ErrorKind::UnexpectedEof,
                            "worker exited",
                        )),
                        Err(e) => Err(e),
                    };
                    if tx.send(item).is_err() || stop {
                        break;
                    }
                }
            })?;
        let mut w = Worker {
            child,
            tx: Some(req_tx),
            rx,
            timeout: opts.timeout,
            seq: 0,
            framing: opts.framing,
            hello: Value::Null,
            boot: Duration::ZERO,
        };
        let hello = w.read()?;
        w.boot = t0.elapsed();
        if hello["op"] != "hello" || hello["protocol"].as_u64() != Some(PROTOCOL_VERSION) {
            w.kill();
            return Err(io::Error::other(format!(
                "worker speaks protocol {} (client: {PROTOCOL_VERSION}); hello: {hello}",
                hello["protocol"]
            )));
        }
        w.hello = hello;
        Ok(w)
    }

    fn read(&mut self) -> io::Result<Value> {
        let got = match self.timeout {
            Some(t) => self.rx.recv_timeout(t),
            None => self.rx.recv().map_err(|_| RecvTimeoutError::Disconnected),
        };
        match got {
            Ok(Ok(v)) => Ok(v),
            Ok(Err(e)) if e.kind() == io::ErrorKind::UnexpectedEof => {
                let status = self.child.wait().map(|s| s.to_string()).unwrap_or_default();
                Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    format!("worker exited ({status})"),
                ))
            }
            Ok(Err(e)) => Err(e),
            Err(RecvTimeoutError::Timeout) => {
                self.kill();
                Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    format!(
                        "worker did not answer within {:.0} s",
                        self.timeout.unwrap_or_default().as_secs_f64()
                    ),
                ))
            }
            Err(RecvTimeoutError::Disconnected) => Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "worker exited",
            )),
        }
    }

    /// Sends one request and waits for its response. `Err` means the worker
    /// is unusable (died or desynchronised); a failed request is `Ok` with
    /// `"ok": false`.
    pub fn request(
        &mut self,
        op: &str,
        header: Value,
        payload: Option<&[u8]>,
    ) -> io::Result<Value> {
        self.seq += 1;
        let mut map = match header {
            Value::Object(m) => m,
            Value::Null => Map::new(),
            _ => unreachable!("header must be an object"),
        };
        map.insert("op".into(), op.into());
        map.insert("seq".into(), self.seq.into());
        let mut msg = Vec::with_capacity(256 + payload.map_or(0, <[u8]>::len));
        protocol::write_message(&mut msg, map, payload, self.framing)?;
        let sent = self.tx.as_ref().is_some_and(|tx| tx.send(msg).is_ok());
        if !sent {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "worker input closed",
            ));
        }
        let resp = self.read()?;
        if resp["seq"].as_u64() != Some(self.seq) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("response out of sequence: {resp}"),
            ));
        }
        Ok(resp)
    }

    /// Like `request`, but a `"ok": false` response is an error too.
    pub fn request_ok(
        &mut self,
        op: &str,
        header: Value,
        payload: Option<&[u8]>,
    ) -> io::Result<Value> {
        let resp = self.request(op, header, payload)?;
        if resp["ok"] != true {
            return Err(io::Error::other(format!("{op} failed: {}", resp["error"])));
        }
        Ok(resp)
    }

    /// Registers a config, first dropping the `evict`ed ones (and their cop
    /// sets).
    pub fn register_config(
        &mut self,
        id: u64,
        config_json: &[u8],
        evict: &[u64],
    ) -> io::Result<Value> {
        let mut header = json!({"config": id});
        if !evict.is_empty() {
            header["evict"] = json!(evict);
        }
        // The config travels as a binary payload whatever the source framing.
        let framing = std::mem::replace(&mut self.framing, SourceFraming::Binary);
        let r = self.request_ok("config", header, Some(config_json));
        self.framing = framing;
        r
    }

    pub fn register_cops(
        &mut self,
        config: u64,
        set: u64,
        names: &[String],
        autocorrect: Option<&Value>,
        stdin: bool,
    ) -> io::Result<Value> {
        let mut header = json!({"config": config, "set": set, "names": names});
        if let Some(a) = autocorrect {
            header["autocorrect"] = a.clone();
        }
        if stdin {
            header["stdin"] = json!(true);
        }
        // An `"ok": false` response may be a crash, which the caller
        // reports as upstream's `CLI#run` does.
        self.request("cops", header, None)
    }

    pub fn shutdown(mut self) {
        let _ = self.request("shutdown", Value::Null, None);
        let _ = self.child.wait();
    }

    pub fn kill(&mut self) {
        self.tx = None;
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A worker that says hello, then stops reading: a request bigger than
    /// the pipe buffer must still time out rather than block in the write.
    #[test]
    fn timeout_covers_a_blocked_write() {
        let dir = std::env::temp_dir().join(format!("rbn-stuck-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let script = dir.join("stuck.rb");
        std::fs::write(
            &script,
            format!(
                "$stdout.sync = true\nputs %({{\"op\":\"hello\",\"protocol\":{PROTOCOL_VERSION}}})\nsleep 30\n"
            ),
        )
        .unwrap();
        // SAFETY: tests in this module are the only readers of this variable.
        unsafe { std::env::set_var("RUBOCOP_NATIVE_WORKER", &script) };
        let mut w = Worker::spawn_with(&SpawnOptions {
            framing: SourceFraming::Binary,
            cwd: None,
            timeout: Some(Duration::from_millis(1500)),
        })
        .expect("spawn stub worker");
        unsafe { std::env::remove_var("RUBOCOP_NATIVE_WORKER") };
        let big = vec![b'x'; 4 << 20];
        let t0 = Instant::now();
        let err = w.request("inspect", json!({}), Some(&big)).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::TimedOut, "{err}");
        assert!(t0.elapsed() < Duration::from_secs(10));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
