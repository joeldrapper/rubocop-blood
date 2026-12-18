//! `RUBOCOP_NATIVE_STATS=cops`: where native time goes. Each native cop's
//! `investigate` and each file's Prism parses are timed and summed over the
//! run; the costliest are printed on stderr after the run's usual stats.
//! Lazily built shared data (tokens) is charged to the first cop that
//! asks for it; the node index (the shared walk) has its own entry.
//! `RUBOCOP_NATIVE_STATS_TOP=N` prints the N costliest entries (default 40).

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

/// The entry timing each file's whole inspection.
pub(crate) const FILE_TOTAL: &str = "(file total)";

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
    // `(file total)` contains every other entry (and, in a mixed run, the
    // file's bridge round trips), so it is shown apart from the total.
    if let Some((d, n)) = t.get(FILE_TOTAL) {
        eprintln!(
            "rubocop-native stats: {FILE_TOTAL} {:.3}s over {n} files (thread time, summed; includes bridge calls)",
            d.as_secs_f64()
        );
    }
    let mut rows: Vec<_> = t.iter().filter(|(k, _)| *k != FILE_TOTAL).collect();
    rows.sort_by_key(|r| std::cmp::Reverse(r.1.0));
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

/// Whether `RUBOCOP_NATIVE_STATS` is on (`1` or `cops`).
pub(crate) fn stats_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| {
        std::env::var_os("RUBOCOP_NATIVE_STATS").is_some_and(|v| v == "1" || v == "cops")
    })
}

/// The files each cop was sent to the Ruby bridge for, by (cop, reason): a
/// set, so a file inspected again after a correction counts once.
type BridgedTable = HashMap<(String, String), std::collections::HashSet<std::path::PathBuf>>;

fn bridged_table() -> &'static Mutex<BridgedTable> {
    static T: OnceLock<Mutex<BridgedTable>> = OnceLock::new();
    T.get_or_init(Default::default)
}

/// Records that `path` was sent to the bridge for `cops`, each for its
/// reason.
pub(crate) fn note_bridged<'a>(
    path: &std::path::Path,
    cops: impl Iterator<Item = (&'a str, &'a str)>,
) {
    let mut t = bridged_table().lock().unwrap();
    for (cop, why) in cops {
        t.entry((cop.to_string(), why.to_string()))
            .or_default()
            .insert(path.to_path_buf());
    }
}

/// The `RUBOCOP_NATIVE_STATS` line naming the cops that ran in the bridge
/// and why, most files first.
pub(crate) fn print_bridged() {
    let t = bridged_table().lock().unwrap();
    if t.is_empty() {
        eprintln!("rubocop-native stats: bridged cops: none, every cop ran natively");
        return;
    }
    let mut rows: Vec<_> = t.iter().map(|(k, files)| (k, files.len())).collect();
    rows.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));
    let shown = 20;
    let list: Vec<String> = rows
        .iter()
        .take(shown)
        .map(|((cop, why), n)| format!("{cop} on {n} files ({why})"))
        .collect();
    let more = if rows.len() > shown {
        format!("; and {} more", rows.len() - shown)
    } else {
        String::new()
    };
    eprintln!(
        "rubocop-native stats: bridged cops: {}{more}",
        list.join("; ")
    );
}
