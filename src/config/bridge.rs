//! `Config::bridge_document`: the config document `ruby/dump_config.rb`
//! printed (docs/bridge-protocol.md), byte for byte as Ruby's
//! `JSON.generate` writes it.

use super::config::{Config, RegistryOptions};
use super::value::{Value, ruby_float_to_s};

fn write_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// A string that may be a path: one that spells a path that is not valid
/// UTF-8 ([`crate::rstring::raw_path_bytes`]: a directory or config path,
/// or a pattern made absolute under one) goes as `{"!bytes": [...]}`, which
/// the worker decodes to those bytes. Other text, including text that
/// holds U+F780..U+F7FF itself, goes as is.
fn write_path_str(out: &mut String, s: &str) {
    let Some(bytes) = crate::rstring::raw_path_bytes(s) else {
        return write_str(out, s);
    };
    out.push_str("{\"!bytes\":[");
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&b.to_string());
    }
    out.push_str("]}");
}

fn write_float(out: &mut String, f: f64) {
    out.push_str(&ruby_float_to_s(f));
}

/// `encode` from dump_config.rb, then `JSON.generate`.
fn write_value(out: &mut String, v: &Value) {
    match v {
        Value::Nil => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        // JSON numbers have no size limit; Ruby's parser reads a Bignum.
        Value::BigInt(s) => out.push_str(s),
        Value::Int(i) => out.push_str(&i.to_string()),
        Value::Float(f) => {
            if f.is_finite() {
                write_float(out, *f);
            } else {
                out.push_str("{\"!float\":");
                write_str(out, &ruby_float_to_s(*f));
                out.push('}');
            }
        }
        Value::Str(s) => write_path_str(out, s),
        Value::Sym(s) => {
            out.push_str("{\"!sym\":");
            write_str(out, s);
            out.push('}');
        }
        Value::Regexp(r) => {
            out.push_str("{\"!regexp\":");
            write_str(out, &r.source);
            out.push_str(",\"options\":");
            out.push_str(&r.options.to_string());
            out.push('}');
        }
        Value::Array(a) => {
            out.push('[');
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_value(out, x);
            }
            out.push(']');
        }
        Value::Hash(h) => {
            if h.keys().all(|k| matches!(k, Value::Str(_))) {
                out.push('{');
                for (i, (k, x)) in h.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_str(out, k.as_str().unwrap());
                    out.push(':');
                    write_value(out, x);
                }
                out.push('}');
            } else {
                out.push_str("{\"!hash\":[");
                for (i, (k, x)) in h.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push('[');
                    write_value(out, k);
                    out.push(',');
                    write_value(out, x);
                    out.push(']');
                }
                out.push_str("]}");
            }
        }
    }
}

fn write_strings(out: &mut String, items: &[String]) {
    out.push('[');
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_str(out, s);
    }
    out.push(']');
}

/// The run's cop selection, for the config document's `registry`: what
/// `Runner#mobilized_cop_classes(config)` gives `ProcessedSource#registry`.
pub struct BridgeRegistry<'a> {
    /// The mobilized cops (registry order).
    pub names: &'a [String],
    pub options: &'a RegistryOptions,
}

impl Config {
    /// The config document for the bridge worker's `config` request, as
    /// `ruby ruby/dump_config.rb DIR` printed it for the working directory
    /// (a trailing newline included), plus the run's `registry` if given.
    pub fn bridge_document(&self, registry: Option<&BridgeRegistry<'_>>) -> Vec<u8> {
        let ruby_version = self.target_ruby_version();
        let parser_engine = self.parser_engine();
        let mut out = String::with_capacity(200_000);
        out.push_str("{\"rubocop_native_config\":0,\"rubocop_version\":\"1.92.3\",\"dir\":");
        write_path_str(&mut out, &self.env().cwd);
        out.push_str(",\"loaded_path\":");
        match self.loaded_path() {
            Some(p) => write_path_str(&mut out, p),
            None => out.push_str("null"),
        }
        out.push_str(",\"pinned\":{\"base_dir_for_path_parameters\":");
        write_path_str(&mut out, self.base_dir_for_path_parameters());
        out.push_str(",\"target_ruby_version\":");
        write_float(&mut out, ruby_version);
        out.push_str(",\"parser_engine\":");
        write_str(&mut out, &parser_engine);
        out.push_str(",\"target_rails_version\":");
        write_float(&mut out, self.target_rails_version());
        out.push_str(",\"gem_versions_in_target\":");
        match self.gem_versions_in_target() {
            Some(vs) => {
                out.push('{');
                for (i, (n, v)) in vs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_str(&mut out, n);
                    out.push(':');
                    write_str(&mut out, v);
                }
                out.push('}');
            }
            None => out.push_str("null"),
        }
        out.push_str(",\"path_sourced_gems_in_target\":");
        match self.path_sourced_gems_in_target() {
            Some(gs) => write_strings(&mut out, gs),
            None => out.push_str("null"),
        }
        out.push_str("},\"requires\":");
        write_strings(&mut out, &self.requires());
        out.push_str(",\"plugins\":");
        write_strings(&mut out, &self.plugins());
        out.push_str(",\"enabled_cops\":");
        write_strings(&mut out, &self.enabled_cops(&RegistryOptions::default()));
        if let Some(r) = registry {
            let o = r.options;
            out.push_str(",\"registry\":{\"names\":");
            write_strings(&mut out, r.names);
            out.push_str(",\"only\":");
            match &o.only {
                Some(only) => write_strings(&mut out, only),
                None => out.push_str("null"),
            }
            out.push_str(&format!(
                ",\"safe\":{},\"disable_pending_cops\":{},\"enable_pending_cops\":{},\"preview\":{}}}",
                o.safe,
                o.disable_pending_cops,
                o.enable_pending_cops,
                o.preview.map_or("null".to_string(), |b| b.to_string())
            ));
        }
        out.push_str(",\"config\":");
        let mut hash = self.to_h().clone();
        let mut all_cops = match hash.get(&Value::str("AllCops")) {
            Some(Value::Hash(h)) => (**h).clone(),
            _ => Default::default(),
        };
        all_cops.insert(Value::str("TargetRubyVersion"), Value::Float(ruby_version));
        all_cops.insert(Value::str("ParserEngine"), Value::Str(parser_engine));
        hash.insert(Value::str("AllCops"), Value::hash(all_cops));
        write_value(&mut out, &Value::hash(hash));
        out.push_str("}\n");
        out.into_bytes()
    }
}
