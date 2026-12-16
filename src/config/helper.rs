//! The Ruby side of configuration loading: one `ruby/config_helper.rb`
//! process per `ConfigStore`, started on first need. It is needed only for
//! ERB that contains Ruby code (`<%`), `inherit_gem`, `require`, `plugins`
//! and `--require`/`--plugin`; a plain or default configuration never
//! starts Ruby.

use super::context::{Color, Ctx, Stream};
use super::error::ConfigError;
use super::obsoletion::Obsoletion;
use super::registry::Registry;
use super::value::{Hash, Regexp, Value};
use serde_json::{Value as Json, json};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Arc;

pub struct Helper {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Drop for Helper {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Helper {
    fn start(ctx: &Ctx) -> Result<Helper, ConfigError> {
        let cmd = &ctx.opts.ruby;
        let mut child = Command::new(&cmd.ruby)
            .arg(&cmd.script)
            .current_dir(crate::rstring::fs_path(&ctx.env.cwd))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| {
                ConfigError::other(
                    "Errno::ENOENT",
                    format!(
                        "could not start the Ruby configuration helper ({}): {e}",
                        cmd.ruby
                    ),
                )
            })?;
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        let mut helper = Helper {
            child,
            stdin,
            stdout,
        };
        let o = &ctx.opts;
        helper.request(&json!({
            "op": "init",
            "debug": o.debug,
            "ignore_parent_exclusion": o.ignore_parent_exclusion,
            "ignore_unrecognized_cops": o.ignore_unrecognized_cops,
            "disable_pending_cops": o.disable_pending_cops,
            "enable_pending_cops": o.enable_pending_cops,
            "enabled_by_default": if o.enable_all_cops { Json::Bool(true) } else { Json::Null },
            "disabled_by_default": if o.disable_all_cops { Json::Bool(true) } else { Json::Null },
            "preview": o.preview,
        }))?;
        Ok(helper)
    }

    fn request(&mut self, req: &Json) -> Result<Json, ConfigError> {
        let line = serde_json::to_string(req).unwrap();
        let io = |e: std::io::Error| {
            ConfigError::other("IOError", format!("Ruby configuration helper: {e}"))
        };
        self.stdin.write_all(line.as_bytes()).map_err(io)?;
        self.stdin.write_all(b"\n").map_err(io)?;
        self.stdin.flush().map_err(io)?;
        let mut resp = String::new();
        self.stdout.read_line(&mut resp).map_err(io)?;
        if resp.is_empty() {
            return Err(ConfigError::other(
                "IOError",
                "the Ruby configuration helper exited unexpectedly",
            ));
        }
        serde_json::from_str(&resp).map_err(|e| {
            ConfigError::other(
                "JSON::ParserError",
                format!("Ruby configuration helper: {e}"),
            )
        })
    }
}

/// Sends a request to the store's helper (starting it if needed), prints
/// what Ruby printed while handling it, and returns the response or the
/// exception Ruby raised.
pub fn call(ctx: &Ctx, req: Json) -> Result<Json, ConfigError> {
    let mut guard = ctx.helper.lock().unwrap();
    if guard.is_none() {
        *guard = Some(Helper::start(ctx)?);
    }
    let resp = guard.as_mut().unwrap().request(&req)?;
    drop(guard);
    // [stream, text] pairs, in the order Ruby wrote them.
    for ev in resp
        .get("output")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
    {
        let stream = match ev.get(0).and_then(Json::as_str) {
            Some("stdout") => Stream::Stdout,
            _ => Stream::Stderr,
        };
        if let Some(s) = ev.get(1).and_then(Json::as_str)
            && !s.is_empty()
        {
            ctx.out(stream, Color::None, s);
        }
    }
    if resp.get("ok") == Some(&Json::Bool(true)) {
        Ok(resp)
    } else {
        let err = resp.get("error").cloned().unwrap_or(Json::Null);
        Err(ConfigError::other(
            err.get("class")
                .and_then(Json::as_str)
                .unwrap_or("StandardError"),
            err.get("message").and_then(Json::as_str).unwrap_or(""),
        ))
    }
}

/// Mirrors the global state the helper returned: the default
/// configuration, registry, obsoletion rules and loaded plugins.
pub fn apply_state(ctx: &Ctx, resp: &Json) -> Result<(), ConfigError> {
    let mut g = ctx.globals.write().unwrap();
    if let Some(dc) = resp.get("default_config")
        && let Value::Hash(h) = decode(dc)
    {
        g.default_config = Some(h);
    }
    if let Some(reg) = resp.get("registry")
        && let Some(r) = Registry::from_json(reg)
    {
        g.registry = Arc::new(r);
    }
    if let Some(Json::Array(files)) = resp.get("obsoletion_files") {
        let mut texts = vec![];
        for f in files.iter().filter_map(Json::as_str) {
            if f.ends_with("/config/obsoletion.yml") && f.contains("rubocop-1.") {
                texts.push(include_str!("../../vendor/rubocop/obsoletion.yml").to_string());
            } else if let Ok(t) = std::fs::read_to_string(f) {
                texts.push(t);
            }
        }
        g.obsoletion = Arc::new(Obsoletion::from_files(&texts));
    }
    if let Some(Json::Array(p)) = resp.get("loaded_plugins") {
        g.loaded_plugins = p
            .iter()
            .filter_map(Json::as_str)
            .map(str::to_string)
            .collect();
    }
    Ok(())
}

/// Decodes a value in ruby/dump_config.rb's tagged JSON encoding (plus
/// config_helper.rb's ordered `!h` hashes).
pub fn decode(v: &Json) -> Value {
    match v {
        Json::Null => Value::Nil,
        Json::Bool(b) => Value::Bool(*b),
        Json::Number(n) => {
            if let Some(i) = n.as_i64() {
                Value::Int(i)
            } else {
                Value::Float(n.as_f64().unwrap_or(0.0))
            }
        }
        Json::String(s) => Value::Str(s.clone()),
        Json::Array(a) => Value::array(a.iter().map(decode).collect()),
        Json::Object(o) => {
            if o.len() == 1
                && let Some(Json::Array(pairs)) = o.get("!h")
            {
                let mut h = Hash::new();
                for p in pairs {
                    if let Json::Array(kv) = p
                        && kv.len() == 2
                    {
                        h.insert(decode(&kv[0]), decode(&kv[1]));
                    }
                }
                return Value::hash(h);
            }
            if o.len() <= 2 {
                if let Some(Json::String(s)) = o.get("!sym") {
                    return Value::Sym(s.clone());
                }
                if let Some(Json::String(s)) = o.get("!regexp") {
                    let opts = o.get("options").and_then(Json::as_i64).unwrap_or(0);
                    return Value::Regexp(Arc::new(Regexp::new(s.clone(), opts)));
                }
                if let Some(Json::String(s)) = o.get("!float") {
                    return Value::Float(match s.as_str() {
                        "Infinity" => f64::INFINITY,
                        "-Infinity" => f64::NEG_INFINITY,
                        "NaN" => f64::NAN,
                        other => other.parse().unwrap_or(0.0),
                    });
                }
                if let Some(Json::Array(pairs)) = o.get("!hash") {
                    let mut h = Hash::new();
                    for p in pairs {
                        if let Json::Array(kv) = p
                            && kv.len() == 2
                        {
                            h.insert(decode(&kv[0]), decode(&kv[1]));
                        }
                    }
                    return Value::hash(h);
                }
            }
            let mut h = Hash::new();
            for (k, v) in o {
                h.insert(Value::Str(k.clone()), decode(v));
            }
            Value::hash(h)
        }
    }
}
