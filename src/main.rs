//! rubocop-native: a drop-in replacement for the `rubocop` command.
//!
//! `rubocop-native [rubocop options] [files]` behaves as `rubocop` 1.92.3
//! (see `runner` for what is not supported yet). The milestone 0 spike
//! commands live in `spike` and run with `RUBOCOP_NATIVE_SPIKE=1`.

mod bridge;
mod cli;
mod config;
mod corrector;
mod cops;
#[allow(dead_code, unused_imports)] // the directive API is wider than the runner uses
mod directives;
mod discovery;
mod formatter;
mod offense;
mod runner;
mod source;
mod spike;

fn main() {
    if std::env::var_os("RUBOCOP_NATIVE_SPIKE").is_some_and(|v| v == "1") {
        spike::main();
        return;
    }
    let args: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    let status = runner::main(args);
    std::process::exit(status);
}
