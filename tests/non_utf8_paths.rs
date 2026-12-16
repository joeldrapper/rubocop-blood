//! Files and directories whose names are not valid UTF-8: found, read,
//! configured and reported with their exact bytes, as upstream does. The
//! expected outputs are `rubocop _1.92.3_`'s (no `LANG`).
#![cfg(unix)]

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::Command;

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("rubocop-native-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::canonicalize(&dir).unwrap()
}

fn raw(bytes: &[u8]) -> &Path {
    Path::new(OsStr::from_bytes(bytes))
}

/// `bad\xff.rb`, `a\xff.gemfile` and `good.rb`.
fn fixture(name: &str) -> PathBuf {
    let dir = scratch(name);
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops: {NewCops: disable, TargetRubyVersion: 3.4}\n",
    )
    .unwrap();
    std::fs::write(dir.join(raw(b"bad\xff.rb")), "x  = 1\n").unwrap();
    std::fs::write(dir.join(raw(b"a\xff.gemfile")), "source \"x\"\n").unwrap();
    std::fs::write(dir.join("good.rb"), "y = 'ok'\n").unwrap();
    dir
}

/// Exit status, stdout and stderr (bytes) of a native-only run in `dir`,
/// with `dir/` removed from the output.
fn run(dir: &Path, args: &[&OsStr]) -> (i32, Vec<u8>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rubocop-native"))
        .args(["--cache", "false", "--only"])
        .arg("Layout/ExtraSpacing,Style/StringLiterals")
        .args(args)
        .current_dir(dir)
        .env("RUBOCOP_NATIVE_WORKER", "/nonexistent/worker.rb")
        .env_remove("RUBOCOP_OPTS")
        .env_remove("RUBOCOP_NATIVE_BRIDGE_ONLY")
        .env_remove("LANG")
        .env_remove("LC_ALL")
        .env_remove("LC_CTYPE")
        .output()
        .unwrap();
    let prefix = [dir.as_os_str().as_bytes(), b"/"].concat();
    let mut stdout = vec![];
    let mut rest = &out.stdout[..];
    while let Some(i) = rest.windows(prefix.len()).position(|w| w == prefix) {
        stdout.extend_from_slice(&rest[..i]);
        rest = &rest[i + prefix.len()..];
    }
    stdout.extend_from_slice(rest);
    (
        out.status.code().unwrap_or(-1),
        stdout,
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

const GEMFILE_OFFENSE: &[u8] = b"a\xff.gemfile:1:8: C: [Correctable] Style/StringLiterals: Prefer \
    single-quoted strings when you don't need string interpolation or special symbols.\n";
const BAD_OFFENSE: &[u8] =
    b"bad\xff.rb:1:2: C: [Correctable] Layout/ExtraSpacing: Unnecessary spacing detected.\n";

#[test]
fn discovery_finds_and_reports_raw_names() {
    let dir = fixture("raw-discovery");
    let (status, stdout, stderr) = run(&dir, &["--format".as_ref(), "emacs".as_ref()]);
    assert_eq!(status, 1, "{stderr}");
    assert_eq!(stdout, [GEMFILE_OFFENSE, BAD_OFFENSE].concat());
    let (status, stdout, _) = run(&dir, &["-L".as_ref()]);
    assert_eq!(status, 0);
    assert_eq!(stdout, b"a\xff.gemfile\nbad\xff.rb\ngood.rb\n");
    // `Pathname#relative_path_from` raises on the UTF-8 string upstream
    // holds for a name it found below `.`; `finished` still runs.
    let (status, stdout, stderr) =
        run(&dir, &["--format".as_ref(), "worst".as_ref(), ".".as_ref()]);
    assert_eq!(status, 2);
    assert_eq!(stdout, b"\n--\n0  Total in 0 files\n\n");
    assert_eq!(stderr, "invalid byte sequence in UTF-8\n");
    // Outside a UTF-8 locale, `Dir.pwd` (no arguments) and `ARGV` are
    // binary, and so are the paths found from them: no error.
    let (status, stdout, stderr) = run(&dir, &["--format".as_ref(), "worst".as_ref()]);
    assert_eq!(status, 1, "{stderr}");
    assert_eq!(
        stdout,
        b"\n1  a\xff.gemfile\n1  bad\xff.rb\n--\n2  Total in 2 files\n\n"
    );
    let bad = OsStr::from_bytes(b"bad\xff.rb");
    let (status, stdout, stderr) = run(&dir, &["--format".as_ref(), "worst".as_ref(), bad]);
    assert_eq!(status, 1, "{stderr}");
    assert_eq!(stdout, b"\n1  bad\xff.rb\n--\n1  Total in 1 file\n\n");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn explicit_raw_names_are_inspected() {
    let dir = fixture("raw-explicit");
    let args = [
        OsStr::new("--format"),
        OsStr::new("emacs"),
        OsStr::from_bytes(b"bad\xff.rb"),
        OsStr::from_bytes(b"a\xff.gemfile"),
    ];
    let (status, stdout, stderr) = run(&dir, &args);
    assert_eq!(status, 1, "{stderr}");
    assert_eq!(stdout, [BAD_OFFENSE, GEMFILE_OFFENSE].concat());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_raw_directory_has_its_own_config() {
    let dir = scratch("raw-dir");
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops: {NewCops: disable, TargetRubyVersion: 3.4}\n",
    )
    .unwrap();
    let sub = dir.join(raw(b"dir\xfe"));
    std::fs::create_dir(&sub).unwrap();
    std::fs::write(
        sub.join(".rubocop.yml"),
        "inherit_from: ../.rubocop.yml\nStyle/StringLiterals:\n  EnforcedStyle: double_quotes\n",
    )
    .unwrap();
    std::fs::write(sub.join("in.rb"), "w = 'a'\n").unwrap();
    let want: &[u8] = b"dir\xfe/in.rb:1:5: C: [Correctable] Style/StringLiterals: Prefer \
        double-quoted strings unless you need single quotes to avoid extra backslashes for \
        escaping.\n";
    let file = OsStr::from_bytes(b"dir\xfe/in.rb");
    let (status, stdout, stderr) = run(&dir, &["--format".as_ref(), "emacs".as_ref(), file]);
    assert_eq!((status, &stdout[..]), (1, want), "{stderr}");
    // Outside a UTF-8 locale `ARGV` is binary, so upstream walks the
    // directory without complaint.
    let arg = OsStr::from_bytes(b"dir\xfe");
    let (status, stdout, stderr) = run(&dir, &["--format".as_ref(), "emacs".as_ref(), arg]);
    assert_eq!((status, &stdout[..]), (1, want), "{stderr}");
    // Below an ASCII base, upstream's directory names are UTF-8 strings, and
    // escaping glob characters in one that is not valid UTF-8 raises.
    let (status, stdout, stderr) = run(&dir, &[".".as_ref()]);
    assert_eq!(status, 2);
    assert_eq!(stdout, b"");
    assert_eq!(stderr, "invalid byte sequence in UTF-8\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Names holding private-use characters in U+F700..U+F7FF (valid UTF-8;
/// raw bytes are spelled in that range) are read, and match `Exclude`
/// globs and regexps written with those characters.
#[test]
fn private_use_names_match_config_patterns() {
    for (tag, c) in [("f701", '\u{F701}'), ("f7ff", '\u{F7FF}')] {
        let dir = scratch(&format!("private-use-{tag}"));
        let name = format!("icon{c}.rb");
        std::fs::write(dir.join(&name), "x  = 1\n").unwrap();
        std::fs::write(dir.join("other.rb"), "y  = 1\n").unwrap();
        let report = |config: &str| {
            std::fs::write(dir.join(".rubocop.yml"), config).unwrap();
            let (_, stdout, _) = run(&dir, &[OsStr::new("--format"), OsStr::new("emacs")]);
            String::from_utf8(stdout).unwrap()
        };
        let unexcluded = report("AllCops: {NewCops: disable}\n");
        assert!(unexcluded.contains(&format!("{name}:1:2:")), "{unexcluded}");
        let (_, listed, _) = run(&dir, &[OsStr::new("-L")]);
        assert_eq!(listed, format!("{name}\nother.rb\n").as_bytes());
        for exclude in [
            format!("['**/{name}']"),
            "['**/icon?.rb']".to_owned(),
            format!("['**/icon[{c}].rb']"),
            format!("[!ruby/regexp '/icon{c}\\.rb$/']"),
        ] {
            let out = report(&format!(
                "AllCops: {{NewCops: disable, Exclude: {exclude}}}\n"
            ));
            assert!(!out.contains(&name), "{exclude}: {out}");
            assert!(out.contains("other.rb"), "{exclude}: {out}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// A project directory holding a private-use character: relative `Exclude`
/// entries and `inherit_from` names with one still resolve.
#[test]
fn private_use_project_directory() {
    let dir = scratch("private-use-project").join("w\u{F7FF}");
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(
        dir.join("base\u{F701}.yml"),
        "AllCops: {NewCops: disable, Exclude: ['skip.rb']}\n",
    )
    .unwrap();
    // ERB, which runs in the config's directory.
    std::fs::write(
        dir.join(".rubocop.yml"),
        "inherit_from: base\u{F701}.yml\n<% File.read('base\u{F701}.yml') %>\n",
    )
    .unwrap();
    std::fs::write(dir.join("skip.rb"), "x  = 1\n").unwrap();
    std::fs::write(dir.join("keep.rb"), "y  = 1\n").unwrap();
    let (status, stdout, stderr) = run(&dir, &[OsStr::new("--format"), OsStr::new("emacs")]);
    let out = String::from_utf8(stdout).unwrap();
    assert_eq!(status, 1, "{stderr}");
    assert!(out.starts_with("keep.rb:1:2:"), "{out}");
    assert!(!out.contains("skip.rb"), "{out}");
    // A raw-byte name inside it is found and read.
    std::fs::write(dir.join(raw(b"bad\xfe.rb")), "z  = 1\n").unwrap();
    let (status, stdout, stderr) = run(&dir, &[OsStr::new("--format"), OsStr::new("emacs")]);
    assert_eq!(status, 1, "{stderr}");
    assert!(
        stdout.starts_with(b"bad\xfe.rb:1:2:"),
        "{}",
        String::from_utf8_lossy(&stdout)
    );
    let file = OsStr::from_bytes(b"bad\xfe.rb");
    let (status, stdout, stderr) = run(&dir, &[OsStr::new("--format"), OsStr::new("emacs"), file]);
    assert_eq!(status, 1, "{stderr}");
    assert!(
        stdout.starts_with(b"bad\xfe.rb:1:2:"),
        "{}",
        String::from_utf8_lossy(&stdout)
    );
    std::fs::remove_file(dir.join(raw(b"bad\xfe.rb"))).unwrap();
    // Walking down into it from an ASCII base is fine too: the name is
    // valid UTF-8, whatever bytes U+F7FF also spells.
    let parent = dir.parent().unwrap();
    std::fs::write(parent.join(".rubocop.yml"), "AllCops: {NewCops: disable}\n").unwrap();
    let (status, stdout, stderr) = run(parent, &[OsStr::new("--format"), OsStr::new("emacs")]);
    let out = String::from_utf8(stdout).unwrap();
    assert_eq!(status, 1, "{stderr}");
    assert!(out.contains("w\u{F7FF}/keep.rb:1:2:"), "{out}");
    let _ = std::fs::remove_dir_all(parent);
}

/// In a UTF-8 locale `ARGV` holds UTF-8 strings, and OptionParser raises on
/// one that is not valid.
#[test]
fn a_raw_argument_in_a_utf8_locale_is_an_error() {
    let dir = fixture("raw-utf8-argv");
    let out = Command::new(env!("CARGO_BIN_EXE_rubocop-native"))
        .args(["--cache", "false"])
        .arg(OsStr::from_bytes(b"bad\xff.rb"))
        .current_dir(&dir)
        .env("RUBOCOP_NATIVE_WORKER", "/nonexistent/worker.rb")
        .env_remove("RUBOCOP_OPTS")
        .env_remove("LC_ALL")
        .env_remove("LC_CTYPE")
        .env("LANG", "C.UTF-8")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(out.stdout, b"");
    assert_eq!(out.stderr, b"invalid byte sequence in UTF-8\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A `--stdin` name that doesn't exist and holds U+F7FF (valid UTF-8) is
/// reported as given, not as the raw byte U+F7FF also spells.
#[test]
fn stdin_name_with_private_use_character() {
    use std::io::Write;
    let dir = fixture("stdin-private-use");
    let mut child = Command::new(env!("CARGO_BIN_EXE_rubocop-native"))
        .args([
            "--cache",
            "false",
            "--only",
            "Layout/ExtraSpacing",
            "--format",
            "emacs",
        ])
        .args(["--stdin", "icon\u{F7FF}.rb"])
        .current_dir(&dir)
        .env("RUBOCOP_NATIVE_WORKER", "/nonexistent/worker.rb")
        .env_remove("RUBOCOP_OPTS")
        .env_remove("LANG")
        .env_remove("LC_ALL")
        .env_remove("LC_CTYPE")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(b"x  = 1\n").unwrap();
    let out = child.wait_with_output().unwrap();
    let want = [
        dir.as_os_str().as_bytes(),
        "/icon\u{F7FF}.rb:1:2: C: [Correctable] Layout/ExtraSpacing: Unnecessary spacing detected.\n"
            .as_bytes(),
    ]
    .concat();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&want)
    );
    let _ = std::fs::remove_dir_all(&dir);
}
