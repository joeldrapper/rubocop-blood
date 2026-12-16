//! rubocop-native: a drop-in replacement for the `rubocop` command.
//!
//! `rubocop-native [rubocop options] [files]` behaves as `rubocop` 1.92.3
//! (see `runner` for what is not supported yet). The milestone 0 spike
//! commands live in `spike` and run with `RUBOCOP_NATIVE_SPIKE=1`.

// Cop checkers mirror upstream's argument lists, and test helpers return
// plain tuples; neither reads better split up.
#![allow(clippy::too_many_arguments, clippy::type_complexity)]

mod bridge;
mod cli;
mod config;
mod cops;
mod corrector;
#[allow(dead_code, unused_imports)] // the directive API is wider than the runner uses
mod directives;
mod discovery;
mod formatter;
mod offense;
mod rstring;
mod runner;
mod source;
mod spike;
#[allow(dead_code)] // the token API is wider than the cops ported so far use
mod tokens;
#[allow(dead_code)] // used by cops as they are ported
mod unicode;

fn main() {
    if std::env::var_os("RUBOCOP_NATIVE_SPIKE").is_some_and(|v| v == "1") {
        spike::main();
        return;
    }
    let args: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    if std::env::var_os("RUBOCOP_NATIVE_DUMP_TOKENS").is_some_and(|v| v == "1") {
        std::process::exit(tokens::dump_main(&args));
    }
    let status = runner::main(args);
    std::process::exit(status);
}
