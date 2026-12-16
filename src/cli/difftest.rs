//! Differential test against `rubocop _1.92.3_`: replays the cases that
//! `difftest/record.rb` recorded (argument vectors that end before any file
//! is inspected) and compares stdout, stderr and exit status.
//!
//! For a case that parses, this does what `CLI#run` does next for the
//! exiting options the vectors use (`-v`, `-V`): print the parse warnings,
//! then the version. `-V` uses the Ruby runtime of the machine that
//! recorded the cases and the default target Ruby (2.7, no config).

use std::ffi::OsString;
use std::path::PathBuf;

use serde_json::Value;

use super::version::{self, RubyRuntime, VersionContext};
use super::{ExitingCommand, ParseEnv, parse_with};

const CASES: &str = include_str!("difftest/cases.json");

fn runtime() -> RubyRuntime {
    RubyRuntime {
        parser_version: "3.3.14.0".into(),
        prism_version: "2.1.0".into(),
        rubocop_ast_version: "1.53.0".into(),
        ruby_engine: "ruby".into(),
        ruby_version: "3.3.6".into(),
        ruby_platform: "x86_64-linux".into(),
    }
}

/// (stdout, stderr, status), or `Err` when the case would inspect files.
fn simulate(args: &[OsString], env: &ParseEnv) -> Result<(String, String, i32), String> {
    let opts = match parse_with(args, env) {
        Ok(o) => o,
        Err(x) => return Ok((x.stdout, x.stderr, x.status)),
    };
    match opts.exiting_command() {
        Some(ExitingCommand::Version) => {
            let out = version::command_output(&opts, || {
                version::verbose(
                    &runtime(),
                    &VersionContext {
                        target_ruby_version: 2.7,
                        ..Default::default()
                    },
                )
            });
            Ok((out, opts.warnings, 0))
        }
        other => Err(format!("would run {other:?} / inspect: {opts:?}")),
    }
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn matches_upstream() {
    let cases: Vec<Value> = serde_json::from_str(CASES).unwrap();
    assert!(cases.len() >= 60);
    let mut failures = vec![];
    for (i, case) in cases.iter().enumerate() {
        let dir = TempDir(std::env::temp_dir().join(format!(
            "rubocop-native-cli-diff-{}-{i}",
            std::process::id()
        )));
        std::fs::create_dir_all(&dir.0).unwrap();
        for (path, content) in case["files"].as_object().unwrap() {
            let full = dir.0.join(path);
            std::fs::create_dir_all(full.parent().unwrap()).unwrap();
            std::fs::write(full, content.as_str().unwrap()).unwrap();
        }
        let envv = case["env"].as_object().unwrap();
        let get = |k: &str| envv.get(k).and_then(Value::as_str).map(str::to_string);
        let env = ParseEnv {
            rubocop_opts: get("RUBOCOP_OPTS"),
            cwd: dir.0.clone(),
            posixly_correct: get("POSIXLY_CORRECT").is_some(),
            color: get("CLICOLOR_FORCE").as_deref() == Some("1"),
            utf8_locale: false,
        };
        let args: Vec<OsString> = case["args"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| OsString::from(a.as_str().unwrap()))
            .collect();
        let want = (
            case["stdout"].as_str().unwrap(),
            case["stderr"].as_str().unwrap(),
            case["status"].as_i64().unwrap() as i32,
        );
        let label = format!("{:?} env={:?}", case["args"], case["env"]);
        match simulate(&args, &env) {
            Err(e) => failures.push(format!("{label}: {e}")),
            Ok((out, err, status)) => {
                let ok = if case["loose"].as_bool().unwrap() {
                    // Upstream adds a Ruby backtrace; compare the message.
                    status == want.2 && want.1.contains(err.lines().next().unwrap_or("\u{0}"))
                } else {
                    (out.as_str(), err.as_str(), status) == want
                };
                if !ok {
                    failures.push(format!(
                        "{label}\n  want: {want:?}\n  got:  {:?}",
                        (out, err, status)
                    ));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {} cases differ:\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n")
    );
}
