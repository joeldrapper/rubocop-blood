//! Differential harness (run by hand, `--ignored`): resolves the
//! configuration of every directory listed in `$RN_DIFF_DIRS` through one
//! store rooted at `$RN_DIFF_ROOT` and writes one bridge document per line
//! (or `{"dir":..,"error":..}`) to `$RN_DIFF_OUT`, the same lines a batch
//! run of `ruby/dump_config.rb`'s logic prints, so the two files can be
//! compared byte for byte (`FORCE_DEFAULT` and `CONFIG_FILE` stand for
//! `--force-default-config` and `-c`). Warnings go to `$RN_DIFF_OUT.stderr`, other output to `$RN_DIFF_OUT.stdout`.
//!
//!   RN_DIFF_ROOT=/repo RN_DIFF_DIRS=dirs.txt RN_DIFF_OUT=native.jsonl \
//!     RUBOCOP_NATIVE_RUBOCOP_HOME=$(gem contents rubocop -v 1.92.3 | ...) \
//!     cargo test config::difftest -- --ignored --nocapture

use super::{ConfigOptions, ConfigStore};
use std::io::Write;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

fn error_line(dir: &str, message: &str) -> String {
    let mut out = String::from("{\"dir\":");
    out.push_str(&serde_json::to_string(dir).unwrap());
    out.push_str(",\"error\":");
    out.push_str(&serde_json::to_string(message).unwrap());
    out.push('}');
    out
}

#[test]
#[ignore]
fn dump_configs() {
    let (Ok(root), Ok(dirs), Ok(out)) = (
        std::env::var("RN_DIFF_ROOT"),
        std::env::var("RN_DIFF_DIRS"),
        std::env::var("RN_DIFF_OUT"),
    ) else {
        eprintln!("set RN_DIFF_ROOT, RN_DIFF_DIRS and RN_DIFF_OUT");
        return;
    };
    // With RN_DIFF_PER_DIR, each directory gets its own store with that
    // directory as the working directory (what `ruby/dump_config.rb DIR`
    // does); otherwise one store rooted at RN_DIFF_ROOT serves them all.
    let per_dir = std::env::var("RN_DIFF_PER_DIR").is_ok();
    let stderr = Arc::new(Mutex::new(String::new()));
    let stdout = Arc::new(Mutex::new(String::new()));
    let make_store = |cwd: &str| {
        let mut opts = ConfigOptions::new(PathBuf::from(cwd));
        opts.force_default_config = std::env::var("FORCE_DEFAULT").is_ok();
        opts.config_file = std::env::var("CONFIG_FILE").ok();
        let (err_sink, out_sink) = (stderr.clone(), stdout.clone());
        opts.output = Some(Arc::new(move |s, _c, t: &str| match s {
            super::Stream::Stdout => out_sink.lock().unwrap().push_str(t),
            _ => err_sink.lock().unwrap().push_str(t),
        }));
        ConfigStore::new(opts)
    };
    let mut file = std::fs::File::create(&out).unwrap();
    let t0 = std::time::Instant::now();
    let shared = make_store(&root);
    let list = std::fs::read_to_string(dirs).unwrap();
    let mut n = 0;
    let mut ruby = false;
    for dir in list.lines().filter(|l| !l.is_empty()) {
        n += 1;
        let own;
        let store = if per_dir {
            own = make_store(dir);
            &own
        } else {
            &shared
        };
        let line = match store {
            Err(e) => error_line(dir, &e.message),
            Ok(store) => match store.for_dir(std::path::Path::new(dir)) {
                Ok(c) => String::from_utf8(c.bridge_document(None))
                    .unwrap()
                    .trim_end()
                    .to_string(),
                Err(e) => error_line(dir, &e.message),
            },
        };
        ruby |= store.as_ref().is_ok_and(|s| s.started_ruby());
        writeln!(file, "{line}").unwrap();
    }
    std::fs::write(format!("{out}.stderr"), stderr.lock().unwrap().as_bytes()).unwrap();
    std::fs::write(format!("{out}.stdout"), stdout.lock().unwrap().as_bytes()).unwrap();
    eprintln!("{n} dirs in {:?}, ruby started: {ruby}", t0.elapsed());
}
