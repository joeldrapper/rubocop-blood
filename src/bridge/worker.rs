//! One Ruby worker process (`ruby ruby/worker.rb`) and its pipe.

use super::protocol::{self, PROTOCOL_VERSION, SourceFraming};
use serde_json::{Map, Value, json};
use std::io::{self, BufReader, BufWriter};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::{Duration, Instant};

pub fn worker_script() -> String {
    format!("{}/ruby/worker.rb", env!("CARGO_MANIFEST_DIR"))
}

/// Extra `ruby` flags, e.g. `RUBOCOP_NATIVE_RUBY_FLAGS="--yjit"`.
pub fn ruby_flags() -> Vec<String> {
    std::env::var("RUBOCOP_NATIVE_RUBY_FLAGS")
        .map(|s| s.split_whitespace().map(String::from).collect())
        .unwrap_or_default()
}

pub struct Worker {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    seq: u64,
    buf: Vec<u8>,
    pub framing: SourceFraming,
    /// The worker's `hello` message.
    pub hello: Value,
    /// Spawn until `hello` was read.
    pub boot: Duration,
}

impl Worker {
    /// Spawns a worker and waits for its handshake.
    pub fn spawn(framing: SourceFraming) -> io::Result<Worker> {
        let t0 = Instant::now();
        let mut child = Command::new("ruby")
            .args(ruby_flags())
            .arg(worker_script())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()?;
        let stdin = BufWriter::with_capacity(1 << 16, child.stdin.take().unwrap());
        let stdout = BufReader::with_capacity(1 << 16, child.stdout.take().unwrap());
        let mut w = Worker {
            child,
            stdin,
            stdout,
            seq: 0,
            buf: Vec::new(),
            framing,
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
        match protocol::read_message(&mut self.stdout, &mut self.buf)? {
            Some(v) => Ok(v),
            None => {
                let status = self.child.wait().map(|s| s.to_string()).unwrap_or_default();
                Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    format!("worker exited ({status})"),
                ))
            }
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
        protocol::write_message(&mut self.stdin, map, payload, self.framing)?;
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

    pub fn register_config(&mut self, id: u64, config_json: &[u8]) -> io::Result<Value> {
        // The config travels as a binary payload whatever the source framing.
        let framing = std::mem::replace(&mut self.framing, SourceFraming::Binary);
        let r = self.request_ok("config", json!({"config": id}), Some(config_json));
        self.framing = framing;
        r
    }

    pub fn register_cops(&mut self, config: u64, set: u64, names: &[String]) -> io::Result<Value> {
        self.request_ok(
            "cops",
            json!({"config": config, "set": set, "names": names}),
            None,
        )
    }

    pub fn shutdown(mut self) {
        let _ = self.request("shutdown", Value::Null, None);
        let _ = self.child.wait();
    }

    pub fn kill(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
