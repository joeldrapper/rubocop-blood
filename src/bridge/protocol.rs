//! Bridge wire protocol v1 (NOT FROZEN). See docs/bridge-protocol.md.
//!
//! A message is one line of JSON (the header), followed, when the header has
//! `"len": N`, by exactly N raw bytes (the payload: file source or config
//! JSON). Requests carry a client-chosen `seq` that the response echoes.
//! Responses are one JSON line and never carry a payload.

use serde_json::{Map, Value};
use std::io::{self, BufRead, Write};

/// Bumped on every change to the wire format while it is unfrozen; client
/// and worker must agree exactly.
pub const PROTOCOL_VERSION: u64 = 8;

/// Sets a request's `path` to the file at `abs`. A path that is not valid
/// UTF-8, which a JSON string cannot hold, also goes as `path_bytes`, its
/// bytes (protocol 8), which the worker uses instead.
pub fn set_path(header: &mut Value, abs: &std::path::Path) {
    header["path"] = Value::from(abs.to_string_lossy());
    #[cfg(unix)]
    if abs.to_str().is_none() {
        use std::os::unix::ffi::OsStrExt;
        header["path_bytes"] = Value::from(abs.as_os_str().as_bytes());
    }
}

/// How the client ships source text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SourceFraming {
    /// Raw bytes after the header (`len`). The default: no escaping, and any
    /// byte sequence (non-UTF-8 encodings) survives.
    Binary,
    /// A JSON string in the header (`source`). Only for measuring; falls back
    /// to binary for sources that are not valid UTF-8.
    JsonString,
}

/// Writes one request: header line, then the payload if any.
pub fn write_message(
    w: &mut impl Write,
    mut header: Map<String, Value>,
    payload: Option<&[u8]>,
    framing: SourceFraming,
) -> io::Result<()> {
    let mut payload = payload;
    if let Some(p) = payload {
        match (framing, std::str::from_utf8(p)) {
            (SourceFraming::JsonString, Ok(s)) => {
                header.insert("source".into(), Value::String(s.to_owned()));
                payload = None;
            }
            _ => {
                header.insert("len".into(), Value::from(p.len()));
            }
        }
    }
    serde_json::to_writer(&mut *w, &header)?;
    w.write_all(b"\n")?;
    if let Some(p) = payload {
        w.write_all(p)?;
    }
    w.flush()
}

/// Reads one response line. `Ok(None)` on EOF (the worker exited).
pub fn read_message(r: &mut impl BufRead, buf: &mut Vec<u8>) -> io::Result<Option<Value>> {
    buf.clear();
    if r.read_until(b'\n', buf)? == 0 {
        return Ok(None);
    }
    serde_json::from_slice(buf).map(Some).map_err(|e| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("bad response from worker: {e}"),
        )
    })
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::ffi::OsStrExt;

    #[test]
    fn a_raw_path_also_goes_as_bytes() {
        let mut h = serde_json::json!({"config": 1});
        set_path(&mut h, std::path::Path::new("/a/b.rb"));
        assert_eq!(h, serde_json::json!({"config": 1, "path": "/a/b.rb"}));
        let raw = std::ffi::OsStr::from_bytes(b"/a/b\xff.rb");
        set_path(&mut h, std::path::Path::new(raw));
        assert_eq!(h["path"], "/a/b\u{fffd}.rb");
        let bytes: Vec<u8> = h["path_bytes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_u64().unwrap() as u8)
            .collect();
        assert_eq!(bytes, b"/a/b\xff.rb");
    }
}
