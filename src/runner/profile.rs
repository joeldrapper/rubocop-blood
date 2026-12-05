//! `RUBOCOP_NATIVE_STATS=cops`: where native time goes. Each native cop's
//! `investigate` and each file's Prism parses are timed and summed over the
//! run; the costliest are printed on stderr after the run's usual stats.
//! Lazily built shared data (tokens) is charged to the first cop that
//! asks for it.

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

/// Whether per-cop timing is on.
pub(crate) fn enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("RUBOCOP_NATIVE_STATS").is_some_and(|v| v == "cops"))
}

fn table() -> &'static Mutex<HashMap<String, (Duration, u64)>> {
    static T: OnceLock<Mutex<HashMap<String, (Duration, u64)>>> = OnceLock::new();
    T.get_or_init(Default::default)
}

/// Runs `f`, charging its time to `name` when timing is on.
pub(crate) fn time<T>(name: &str, f: impl FnOnce() -> T) -> T {
    if !enabled() {
        return f();
    }
    let t0 = Instant::now();
    let out = f();
    let d = t0.elapsed();
    let mut t = table().lock().unwrap_or_else(|e| e.into_inner());
    let e = t.entry(name.to_string()).or_default();
    e.0 += d;
    e.1 += 1;
    out
}

/// Prints the `top` costliest entries and the total.
pub(crate) fn print(top: usize) {
    if !enabled() {
        return;
    }
    let t = table().lock().unwrap_or_else(|e| e.into_inner());
    let mut rows: Vec<_> = t.iter().collect();
    rows.sort_by(|a, b| b.1.0.cmp(&a.1.0));
    let total: Duration = rows.iter().map(|r| r.1.0).sum();
    eprintln!(
        "rubocop-native stats: native time {:.3}s over {} entries (thread time, summed)",
        total.as_secs_f64(),
        rows.len()
    );
    for (name, (d, n)) in rows.into_iter().take(top) {
        eprintln!(
            "  {:>8.3}s {:>5.1}% {:>7} calls  {name}",
            d.as_secs_f64(),
            100.0 * d.as_secs_f64() / total.as_secs_f64().max(1e-9),
            n
        );
    }
}
