//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length) per offense, and the source with every
/// offense's edits applied.
fn run_with(src: &[u8], style: &str, ruby: &str) -> (Vec<(usize, usize, usize)>, Vec<u8>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-lcs-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: {ruby}\n{COP_NAME}:\n  EnforcedStyle: {style}\n"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = LineContinuationSpacing
        .configure(&cop_config, &config)
        .unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = FileContext::new(&path, &source, &parse, &config);
    let mut offenses = cop.investigate(&file);
    offenses.sort_by_key(|o| o.begin);
    let idx = source.line_index();
    let summary = offenses
        .iter()
        .map(|o| {
            let (l, c) = idx.line_col(o.begin);
            (l, c + 1, idx.char_len(o.begin, o.end))
        })
        .collect();
    let mut out = src.to_vec();
    for o in offenses.iter().rev() {
        let e = &o.edits[0];
        out.splice(e.begin..e.end, e.replacement.iter().copied());
    }
    let _ = std::fs::remove_dir_all(&dir);
    (summary, out)
}

fn run(src: &[u8], style: &str) -> (Vec<(usize, usize, usize)>, Vec<u8>) {
    run_with(src, style, "3.4")
}

const BASIC: &[u8] =
    b"a = 1 +\\\n  2\nb = 1 +  \\\n  2\nc = 1 + \\\n 2\nd = 1 +\t\\\n 2\ne = 1 + \t\\\n 2\n";

#[test]
fn space_style() {
    let (offs, out) = run(BASIC, "space");
    assert_eq!(offs, [(1, 8, 1), (3, 8, 3), (9, 8, 3)]);
    assert_eq!(
        out,
        b"a = 1 + \\\n  2\nb = 1 + \\\n  2\nc = 1 + \\\n 2\nd = 1 +\t\\\n 2\ne = 1 + \\\n 2\n"
    );
}

#[test]
fn no_space_style() {
    let (offs, out) = run(BASIC, "no_space");
    assert_eq!(offs, [(3, 8, 3), (5, 8, 2), (7, 8, 2), (9, 8, 3)]);
    assert_eq!(
        out,
        b"a = 1 +\\\n  2\nb = 1 +\\\n  2\nc = 1 +\\\n 2\nd = 1 +\\\n 2\ne = 1 +\\\n 2\n"
    );
}

#[test]
fn crlf_lines_never_match() {
    assert_eq!(run(b"a = 1 +\\\r\n  2\r\n", "space").0, []);
    // An LF line in a CRLF file still does.
    assert_eq!(
        run(b"a = 1\r\nb = 1 +  \\\n  2\r\n", "space").0,
        [(2, 8, 3)]
    );
}

#[test]
fn multibyte_columns() {
    let src = "a = 'é' +\\\n  'ü'\nb = '日本' +   \\\n  2\n";
    assert_eq!(run(src.as_bytes(), "space").0, [(1, 10, 1), (3, 11, 4)]);
}

#[test]
fn literals_and_comments_are_ignored_symbols_are_not() {
    let src =
        b"a = 'x  \\\ny'\nb = %w[a  \\\nb]\nc = /a  \\\nb/\n# c  \\\nd = :\"s  \\\nt\"\ne = $\\\n";
    assert_eq!(run(src, "space").0, [(8, 8, 3)]);
}

#[test]
fn squiggly_heredoc_line_that_dedents_to_nothing() {
    // Prism's translation drops the part, so the body starts at `tail`;
    // the Parser gem's body starts at the first line. `foo` keeps line 2
    // in the scan: a heredoc's last token is the `tNL` on its first line.
    let src = b"c = <<~EOS\n\\\ntail\nEOS\nfoo\n";
    assert_eq!(run(src, "space").0, [(2, 1, 1)]);
    assert_eq!(run_with(src, "space", "2.7").0, []);
}

#[test]
fn parser_gem_drops_empty_continuation_parts_but_keeps_their_start() {
    // `a`: no `str` after `#{x}`; `b`: the `str` holding `a` starts at the
    // backslash, across `#{y}`.
    let src = b"a = /#{x}\\\n/\nb = /#{x}\\\n#{y}a/\n";
    assert_eq!(run_with(src, "space", "2.7").0, [(1, 10, 1)]);
    assert_eq!(run(src, "space").0, [(1, 10, 1), (3, 10, 1)]);
}

#[test]
fn parser_gem_dedents_squiggly_xstr_continuations() {
    // `e`: the `str`s on lines 2 to 4 dedent (level 2) to nothing and are
    // dropped; `g`: `"    \\\n"` splits into one field, so it is kept;
    // `h`: `"\\\n  b\n"` keeps `b`.
    let src = b"e = <<~`SH`\n  #{x}\\\n#{y}\\\n\\\n  #{z}\nSH\n\
        g = <<~`SH`\n  a\n    \\\n#{y}\nSH\n\
        h = <<~`SH`\n  #{x}\\\n  b\nSH\nfoo\n";
    assert_eq!(
        run_with(src, "space", "2.7").0,
        [(2, 7, 1), (3, 5, 1), (4, 1, 1)]
    );
    assert_eq!(
        run(src, "space").0,
        [(2, 7, 1), (3, 5, 1), (4, 1, 1), (13, 7, 1)]
    );
}

#[test]
fn parser_gem_dedents_decoded_escapes_in_squiggly_xstr() {
    let src = |esc: &str| format!("x = <<~`SH`\n  #{{x}}\\\n{esc}\\\n{esc}\\\n  #{{z}}\nSH\nfoo\n");
    // Each escape decodes to whitespace, so the middle `str` dedents to
    // nothing and is dropped.
    for esc in ["\\x20", "\\040", "\\s"] {
        let src = src(esc);
        let col = if esc == "\\s" { 3 } else { 5 };
        assert_eq!(
            run_with(src.as_bytes(), "space", "2.7").0,
            [(2, 7, 1), (3, col, 1), (4, col, 1)],
            "{esc}"
        );
        assert_eq!(run(src.as_bytes(), "space").0, [(2, 7, 1)], "{esc}");
    }
    // A tab, or a backslash ahead of the line break, keeps the `str`.
    for esc in ["\\x09", "\\u{20 9}", "\\x5c", "\\cI"] {
        let src = src(esc);
        assert_eq!(run_with(src.as_bytes(), "space", "2.7").0, [], "{esc}");
        assert_eq!(run(src.as_bytes(), "space").0, [(2, 7, 1)], "{esc}");
    }
}

#[test]
fn parser_gem_reads_crlf_continuations_as_lf() {
    // The Parser gem's buffer turns CRLF into LF, so the regexp holds only
    // continuations and has no `str` child.
    let src = b"/\\\r\n\\\n/\n";
    assert_eq!(run_with(src, "space", "2.7").0, [(2, 1, 1)]);
    assert_eq!(run(src, "space").0, [(2, 1, 1)]);
}

#[test]
fn stops_at_the_last_token_line() {
    let src = b"a = 1 +\\\n  2\n__END__\nfoo\\\n";
    assert_eq!(run(src, "space").0, [(1, 8, 1)]);
}

#[test]
fn line_continuation_children_split_like_prism_translation() {
    let kids = line_continuation_children(b"a  b", b"a  \\\nb", 10, Some(b"\""));
    assert_eq!(kids, [Child::str(b"a  b".to_vec(), 10, 16)]);
    let kids = line_continuation_children(b"", b"\\\n", 0, Some(b"<<~EOS"));
    assert_eq!(kids, []);
    assert_eq!(escaped_newlines(b"a\\nb\\\\n"), 1);
    assert_eq!(escaped_newlines(b"a\\n"), 0);
}
