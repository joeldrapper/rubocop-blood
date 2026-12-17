//! A run whose cops are all native never starts a Ruby worker: with the
//! worker script pointing nowhere, any bridge call would show up as an
//! "An error occurred ... in the Ruby bridge" line and a non-zero
//! "workers started" count.

use std::path::{Path, PathBuf};
use std::process::Command;

const COPS: &str = "Layout/TrailingWhitespace,Layout/IndentationWidth,Layout/SpaceAroundOperators,\
Style/StringLiterals,Style/RedundantReturn,Style/HashSyntax,Lint/AmbiguousOperatorPrecedence,Naming/MethodName";

const SOURCE: &str = "class Foo  \n  def bar(x)\n    y = 'a' + \"b\"\n    x.map { |v| v*2 }\n  end\n\n  def camelCase\n    /a(?<n>b)/ =~ \"ab\"\n    n\n  end\nend\n";

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("rubocop-native-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rubocop-native"))
        .args(args)
        .current_dir(dir)
        .env("RUBOCOP_NATIVE_WORKER", "/nonexistent/worker.rb")
        .env("RUBOCOP_NATIVE_STATS", "1")
        .env_remove("RUBOCOP_OPTS")
        .env_remove("RUBOCOP_NATIVE_BRIDGE_ONLY")
        .env_remove("RUBOCOP_NATIVE_EXPECT_NATIVE")
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn assert_no_bridge(status: i32, stdout: &str, stderr: &str) {
    assert!(
        !stdout.contains("Ruby bridge") && !stderr.contains("Ruby bridge"),
        "a native-only run used the bridge (exit {status}):\n{stdout}\n{stderr}"
    );
    assert!(
        stderr.contains("bridge: 0 workers started"),
        "a native-only run started a Ruby worker (exit {status}):\n{stdout}\n{stderr}"
    );
}

#[test]
fn native_only_run_never_starts_a_worker() {
    let dir = scratch("native-only");
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops:\n  NewCops: enable\n  TargetRubyVersion: 3.4\n",
    )
    .unwrap();
    std::fs::write(dir.join("a.rb"), SOURCE).unwrap();
    std::fs::write(
        dir.join("b.rb"),
        "# frozen_string_literal: true\n\nputs 1\n",
    )
    .unwrap();

    let (status, stdout, stderr) = run(&dir, &["--only", COPS, "--format", "simple"]);
    assert_no_bridge(status, &stdout, &stderr);
    assert_eq!(status, 1, "{stdout}\n{stderr}");
    assert!(stdout.contains("Layout/TrailingWhitespace"), "{stdout}");

    // `-a` with a cop whose corrections are native.
    let (status, stdout, stderr) = run(
        &dir,
        &[
            "-a",
            "--only",
            "Layout/TrailingWhitespace",
            "--format",
            "simple",
        ],
    );
    assert_no_bridge(status, &stdout, &stderr);
    assert!(
        !std::fs::read_to_string(dir.join("a.rb"))
            .unwrap()
            .contains("Foo  \n")
    );

    let _ = std::fs::remove_dir_all(&dir);
}

/// `RUBOCOP_NATIVE_EXPECT_NATIVE` (bench/copdiff.rb, bench/difftest.rb):
/// a listed cop that would run in the bridge stops the run.
#[test]
fn expect_native_stops_a_bridged_run() {
    let dir = scratch("expect-native");
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops:\n  TargetRubyVersion: 3.4\n",
    )
    .unwrap();
    std::fs::write(dir.join("a.rb"), "x = 1  \n").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rubocop-native"))
        .args(["--only", "Layout/TrailingWhitespace"])
        .current_dir(&dir)
        .env("RUBOCOP_NATIVE_WORKER", "/nonexistent/worker.rb")
        .env("RUBOCOP_NATIVE_BRIDGE_ONLY", "1")
        .env("RUBOCOP_NATIVE_EXPECT_NATIVE", "TrailingWhitespace")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains(
            "RUBOCOP_NATIVE_EXPECT_NATIVE: Layout/TrailingWhitespace would run in the Ruby bridge"
        ),
        "{stderr}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A file the Parser gem reads differently from Prism runs every cop in the
/// bridge: with `RUBOCOP_NATIVE_EXPECT_NATIVE` the run says so (and goes on).
#[test]
fn expect_native_warns_about_a_bridged_file() {
    let dir = scratch("expect-native-file");
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops:\n  TargetRubyVersion: 3.1\n",
    )
    .unwrap();
    std::fs::write(dir.join("a.rb"), "x.map { _1 [0] }  \n").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rubocop-native"))
        .args(["--only", "Layout/TrailingWhitespace", "a.rb"])
        .current_dir(&dir)
        .env("RUBOCOP_NATIVE_EXPECT_NATIVE", "Layout/TrailingWhitespace")
        .env_remove("RUBOCOP_NATIVE_BRIDGE_ONLY")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("Layout/TrailingWhitespace ran in the Ruby bridge"),
        "{stderr}"
    );
    assert_ne!(out.status.code(), Some(2), "{stderr}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A magic comment naming UTF-8 leaves Parser's buffer as it is, so the
/// syntax check stays native at Prism targets, offense included.
#[test]
fn utf8_magic_comment_keeps_the_syntax_check_native() {
    let dir = scratch("utf8-magic");
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops:\n  NewCops: enable\n  TargetRubyVersion: 4.0\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("a.rb"),
        "# encoding: utf-8\n# frozen_string_literal: true\n\nputs 'é'\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("b.rb"),
        "#!/usr/bin/env ruby\n# -*- coding: UTF-8 -*-\ndef foo(\n  bar\nend\n",
    )
    .unwrap();
    let (status, stdout, stderr) = run(&dir, &["--format", "emacs", "--only", "Lint/Syntax"]);
    assert_no_bridge(status, &stdout, &stderr);
    assert!(
        stdout.contains("b.rb:5:1: F: Lint/Syntax: unexpected 'end'"),
        "{stdout}"
    );
    assert!(!stdout.contains("a.rb"), "{stdout}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Other encodings Parser transcodes exactly, and regexps whose character
/// types, properties and look-behinds Ruby's Onigmo takes, keep the syntax
/// check native too.
#[test]
fn transcoded_files_and_common_regexps_keep_the_syntax_check_native() {
    let dir = scratch("other-encodings");
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops:\n  NewCops: enable\n  TargetRubyVersion: 3.4\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("a.rb"),
        b"# encoding: iso-8859-1\nA = \"caf\xE9\"\n",
    )
    .unwrap();
    std::fs::write(dir.join("b.rb"), "# encoding: us-ascii\nclass B\nend\n").unwrap();
    std::fs::write(dir.join("c.rb"), "# encoding: binary\nC = \"\\xff\"\n").unwrap();
    std::fs::write(
        dir.join("d.rb"),
        "D = [/\\A\\d{4}-\\d{2}\\z/, /[\\w-]+/, /[\\p{Alnum}_\\-]+/, /(?<!::)\\w/, /(?<=a|bc)d/]\n",
    )
    .unwrap();
    let (status, stdout, stderr) = run(&dir, &["--format", "emacs", "--only", "Lint/Syntax"]);
    assert_no_bridge(status, &stdout, &stderr);
    assert!(stdout.is_empty(), "{stdout}");
    let _ = std::fs::remove_dir_all(&dir);
}
