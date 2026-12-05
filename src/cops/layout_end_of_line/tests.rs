//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::{FileContext, NativeCop};
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length in characters, message) per offense.
type Summary = Vec<(usize, usize, usize, &'static str)>;

const D: &str = MSG_DETECTED;
const M: &str = MSG_MISSING;

fn config_dir(style: &str, ruby: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-end-of-line-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!(
            "AllCops:\n  TargetRubyVersion: {ruby}\nLayout/EndOfLine:\n  EnforcedStyle: {style}\n"
        ),
    )
    .unwrap();
    dir
}

fn run_with(src: &[u8], style: &str, ruby: &str) -> Summary {
    let dir = config_dir(style, ruby);
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = EndOfLine.configure(&cop_config, &config).unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = FileContext::new(&path, &source, &parse, &config);
    let offenses = cop.investigate(&file);
    let _ = std::fs::remove_dir_all(&dir);
    let idx = source.line_index();
    offenses
        .iter()
        .map(|o| {
            assert!(!o.correctable && o.edits.is_empty());
            let (l, c) = idx.line_col(o.begin);
            let msg = if o.message == MSG_DETECTED { D } else { M };
            (l, c + 1, idx.char_len(o.begin, o.end), msg)
        })
        .collect()
}

fn run(src: &[u8], style: &str) -> Summary {
    run_with(src, style, "3.4")
}

#[test]
fn lf_reports_the_first_cr_line_only() {
    assert_eq!(run(b"x = 1\r\ny = 2\r\n", "lf"), vec![(1, 1, 7, D)]);
    assert_eq!(run(b"x = 1\ny = 2\r\nz = 3\n", "lf"), vec![(2, 1, 7, D)]);
    assert_eq!(run(b"x = 1\ny = 2\n", "lf"), vec![]);
}

#[test]
fn native_is_lf_on_linux() {
    assert_eq!(run(b"x = 1\r\ny = 2\r\n", "native"), vec![(1, 1, 7, D)]);
    assert_eq!(run(b"x = 1\ny = 2\n", "native"), vec![]);
}

#[test]
fn crlf_reports_a_missing_cr() {
    assert_eq!(run(b"x = 1\ny = 2\n", "crlf"), vec![(1, 1, 6, M)]);
    assert_eq!(
        run(b"x = 1\r\ny = 2\nz = 3\r\n", "crlf"),
        vec![(2, 1, 6, M)]
    );
    assert_eq!(run(b"x = 1\r\ny = 2\r\n", "crlf"), vec![]);
}

#[test]
fn crlf_ignores_a_last_line_without_lf() {
    assert_eq!(run(b"x = 1\r\ny = 2", "crlf"), vec![]);
    assert_eq!(run(b"x = 1\r\ny = 2\r", "crlf"), vec![]);
    assert_eq!(run(b"x = 1\ny = 2", "crlf"), vec![(1, 1, 6, M)]);
}

#[test]
fn lone_cr() {
    // Not a line end, except at the end of the file.
    assert_eq!(run(b"# a\rb\nx = 1\n", "lf"), vec![]);
    assert_eq!(run(b"x = \"a\rb\"\ny = 2\r\n", "lf"), vec![(2, 1, 7, D)]);
    assert_eq!(run(b"x = 1\ny = 2\r", "lf"), vec![(2, 1, 6, D)]);
    assert_eq!(run(b"\r", "lf"), vec![(1, 1, 1, D)]);
}

#[test]
fn lines_after_the_last_token_are_not_checked() {
    // A heredoc body is lexed before its opening line's newline.
    assert_eq!(run(b"x = <<~X\n  a\r\n  b\r\nX\n", "lf"), vec![]);
    assert_eq!(
        run(b"x = <<~X\n  a\r\n  b\r\nX\ny = 1\n", "lf"),
        vec![(2, 1, 5, D)]
    );
    assert_eq!(run(b"x = 1\n__END__\r\ndata\r\n", "lf"), vec![]);
    assert_eq!(run(b"x = 1\n\r\n\r\n", "lf"), vec![]);
    // A CR inside a string is still a line's CR.
    assert_eq!(run(b"x = \"a\r\nb\"\ny = 1\n", "lf"), vec![(1, 1, 8, D)]);
}

#[test]
fn parser_gem_tokens() {
    assert_eq!(
        run_with(b"x = <<~X\n  a\r\n  b\r\nX\n", "lf", "2.7"),
        vec![]
    );
    assert_eq!(
        run_with(b"x = <<~X\n  a\r\n  b\r\nX\ny = 1\n", "lf", "2.7"),
        vec![(2, 1, 5, D)]
    );
}

#[test]
fn files_without_tokens_are_checked_through_their_end() {
    assert_eq!(run(b"", "lf"), vec![]);
    assert_eq!(run(b"", "crlf"), vec![]);
    assert_eq!(run(b"\r\n\r\n", "lf"), vec![(1, 1, 2, D)]);
    assert_eq!(run(b"\n\n", "crlf"), vec![(1, 1, 1, M)]);
    assert_eq!(run(b"__END__\r\ndata\r\n", "lf"), vec![(1, 1, 9, D)]);
}

#[test]
fn ranges_count_raw_characters() {
    assert_eq!(
        run(b"\xef\xbb\xbfx = 1\r\ny = 2\r\n", "lf"),
        vec![(1, 1, 8, D)]
    );
    assert_eq!(run("α = 1\r\nβ\r\n".as_bytes(), "lf"), vec![(1, 1, 7, D)]);
    // Past the end of the buffer.
    assert_eq!(run(b"x\r\n", "lf"), vec![(1, 1, 3, D)]);
    // Characters of the magic comment's encoding.
    assert_eq!(
        run(b"# encoding: euc-jp\nx = \"\xa4\xa2\"\r\n", "lf"),
        vec![(2, 1, 9, D)]
    );
    assert_eq!(
        run(b"# encoding: shift_jis\nx = \"\x82\xa0\x82\xa2\"\r\n", "lf"),
        vec![(2, 1, 10, D)]
    );
    assert_eq!(
        run(b"# encoding: binary\nx = \"\xc3\xa9\xff\"\r\n", "lf"),
        vec![(2, 1, 11, D)]
    );
}
