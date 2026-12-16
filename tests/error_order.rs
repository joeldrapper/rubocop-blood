//! The order of what a native-only run prints on stderr where upstream's
//! order is not the order of positions: cop errors as upstream's
//! `Commissioner` collects them, and the cops of an infinite correction
//! loop in team order.

use std::path::{Path, PathBuf};
use std::process::Command;

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("rubocop-native-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Runs in `dir` on `a.rb`; returns stderr with `dir` replaced by `DIR`.
fn stderr(dir: &Path, config: &str, source: &str, args: &[&str]) -> String {
    std::fs::write(dir.join(".rubocop.yml"), config).unwrap();
    std::fs::write(dir.join("a.rb"), source).unwrap();
    stderr_of(dir, args)
}

/// [`stderr`] with `.rubocop.yml` and `a.rb` already written.
fn stderr_of(dir: &Path, args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_rubocop-native"))
        .args(["--cache", "false", "--format", "emacs"])
        .args(args)
        .arg("a.rb")
        .current_dir(dir)
        .env("RUBOCOP_NATIVE_WORKER", "/nonexistent/worker.rb")
        .env_remove("RUBOCOP_OPTS")
        .env_remove("RUBOCOP_NATIVE_BRIDGE_ONLY")
        .output()
        .unwrap();
    let dir = std::fs::canonicalize(dir).unwrap();
    String::from_utf8_lossy(&out.stderr).replace(dir.to_str().unwrap(), "DIR")
}

/// The force's error first, then the walk's by node, cops interleaved.
#[test]
fn cop_errors_come_out_in_commissioner_order() {
    let dir = scratch("error-order");
    let err = stderr(
        &dir,
        "AllCops:\n  NewCops: enable\n  TargetRubyVersion: 3.4\n",
        "def m(x)\n  for (a, b), c in x; end\nend\ngrep_v(nil)\nwhile true; end\n\
         out = []\n[1].each { |e| out.push(e) }\n[2].reduce(0) { |a, b| () }\n",
        &[
            "--only",
            "Lint/UnmodifiedReduceAccumulator,Lint/UselessAssignment,\
             Style/CollectionCompact,Style/InfiniteLoop,Style/MapIntoArray",
        ],
    );
    let errors: Vec<&str> = err
        .lines()
        .take_while(|l| !l.is_empty())
        .filter(|l| l.starts_with("An error occurred"))
        .collect();
    assert_eq!(
        errors,
        [
            "An error occurred while Lint/UselessAssignment cop was inspecting DIR/a.rb.",
            "An error occurred while Style/CollectionCompact cop was inspecting DIR/a.rb:4:0.",
            "An error occurred while Style/InfiniteLoop cop was inspecting DIR/a.rb:5:0.",
            "An error occurred while Style/MapIntoArray cop was inspecting DIR/a.rb:7:0.",
            "An error occurred while Lint/UnmodifiedReduceAccumulator cop was inspecting DIR/a.rb:8:0.",
        ],
        "{err}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// `Layout/LineLength` corrects nothing, but its offense at line 1 is one
/// of the last iteration's, listed after the team's earlier cops.
#[test]
fn infinite_loop_names_the_cops_in_team_order() {
    let dir = scratch("loop-order");
    let source = format!(
        "# {}\ndef a\nend\n\n\ndef b\nend\n\ndef c\nend\n",
        "x".repeat(130)
    );
    let err = stderr(
        &dir,
        "AllCops:\n  NewCops: enable\n  TargetRubyVersion: 3.4\n\
         Layout/EmptyLineBetweenDefs:\n  NumberOfEmptyLines: 2\n",
        &source,
        &[
            "-a",
            "--only",
            "Layout/EmptyLineBetweenDefs,Layout/EmptyLines,Layout/LineLength",
        ],
    );
    assert!(
        err.starts_with(
            "Infinite loop detected in DIR/a.rb and caused by \
             Layout/EmptyLines -> Layout/EmptyLineBetweenDefs, Layout/LineLength\n"
        ),
        "{err}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// An error from `on_investigation_end` (no node) comes after the walk's:
/// `Layout/LineLength`'s binary-line `Encoding::CompatibilityError` after
/// its `NoMethodError` past the `__END__` cut.
#[test]
fn investigation_end_errors_come_after_the_walk() {
    let dir = scratch("end-error-order");
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops: {NewCops: disable, TargetRubyVersion: 3.4}\nLayout/LineLength:\n  Max: 20\n  \
         AllowedPatterns: [!ruby/regexp \"/\u{e9}/\"]\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("a.rb"),
        &b"# encoding: binary\nx = \"\xff aaaaaaaaaaaaaaaaaaaaaaaaaa\"\nfoo(<<~X)\n__END__\n\
           #{bar(aaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb)}\nX\n"[..],
    )
    .unwrap();
    let err = stderr_of(&dir, &["--only", "Layout/LineLength"]);
    let errors: Vec<&str> = err
        .lines()
        .take_while(|l| !l.is_empty())
        .filter(|l| l.starts_with("An error occurred while Layout"))
        .collect();
    assert_eq!(
        errors,
        [
            "An error occurred while Layout/LineLength cop was inspecting DIR/a.rb:5:2.",
            "An error occurred while Layout/LineLength cop was inspecting DIR/a.rb.",
        ],
        "{err}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
