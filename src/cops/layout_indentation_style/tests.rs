//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::{FileContext, NativeCop};
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length, message) per offense, and the source with
/// every offense's edits applied.
type Summary = Vec<(usize, usize, usize, String)>;

fn run(src: &[u8], options: &str) -> (Summary, Vec<u8>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-indentation-style-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: 3.4\n{options}"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = IndentationStyle.configure(&cop_config, &config).unwrap();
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
            (l, c + 1, idx.char_len(o.begin, o.end), o.message.clone())
        })
        .collect();
    let mut edits: Vec<&Edit> = offenses.iter().flat_map(|o| &o.edits).collect();
    edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
    let mut out = src.to_vec();
    for e in edits {
        out.splice(e.begin..e.end, e.replacement.iter().copied());
    }
    let _ = std::fs::remove_dir_all(&dir);
    (summary, out)
}

const TAB: &str = "Tab detected in indentation.";
const SPACE: &str = "Space detected in indentation.";

fn lines(v: &[(usize, usize)], msg: &str) -> Summary {
    v.iter().map(|&(l, n)| (l, 1, n, msg.to_string())).collect()
}

#[test]
fn spaces_style_reports_through_the_last_leading_tab() {
    let src = "def foo\n\tbar\n \tbaz\n\t  qux\n  \t\t x\n\x0c\tff\n\t\n  ok\nend\n";
    let (offenses, corrected) = run(src.as_bytes(), "");
    assert_eq!(
        offenses,
        lines(&[(2, 1), (3, 2), (4, 1), (5, 4), (6, 2), (7, 1)], TAB)
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "def foo\n  bar\n   baz\n    qux\n       x\n\x0c  ff\n  \n  ok\nend\n"
    );
}

#[test]
fn string_literals_and_heredoc_bodies_are_skipped() {
    // Delimited strings, xstrs and heredoc bodies are skipped; the
    // terminator's indentation, `%w` elements, regexps, dsyms, `=begin`
    // comments and the second line of an implicit concatenation are not.
    let src = "x = \"a\n\tb\n\t\"\ny = <<-A\n\tbody\n\tA\nz = <<~B\n\t\tone #{\"\n\tinner\"}\n\t  B\nw = `ls\n\tfoo`\nv = %w[a\n\tb]\nr = /a\n\tb/\ns = :\"a\n\tb\"\n=begin\n\tin comment\n=end\n\"a\" \\\n\t\"b\"\n";
    let (offenses, _) = run(src.as_bytes(), "");
    assert_eq!(
        offenses,
        lines(
            &[(6, 1), (10, 1), (14, 1), (16, 1), (18, 1), (20, 1), (23, 1)],
            TAB
        )
    );
}

#[test]
fn data_section_is_not_checked() {
    let src = "x = <<~A\n__END__\n\tfoo\nA\n\tbar\n__END__\n\tbaz\n";
    let (offenses, _) = run(src.as_bytes(), "");
    assert_eq!(offenses, lines(&[(5, 1)], TAB));
}

#[test]
fn crlf_and_multibyte() {
    let src = "def foo\r\n\tbar\r\n  baz\r\nend\r\nx = \"a\r\n\tb\"\r\n\tq = \"日本\"\r\n";
    let (offenses, corrected) = run(src.as_bytes(), "");
    assert_eq!(offenses, lines(&[(2, 1), (7, 1)], TAB));
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "def foo\r\n  bar\r\n  baz\r\nend\r\nx = \"a\r\n\tb\"\r\n  q = \"日本\"\r\n"
    );
}

#[test]
fn tabs_style_corrects_spaces_by_width() {
    let src = "def x\n  \"abc\n  \"\n    p(1,\n     2)\n \n\t  y\nend\n";
    let (offenses, corrected) = run(
        src.as_bytes(),
        "Layout/IndentationStyle:\n  EnforcedStyle: tabs\n",
    );
    assert_eq!(offenses, lines(&[(2, 2), (4, 4), (5, 5), (6, 1)], SPACE));
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "def x\n\t\"abc\n  \"\n\t\tp(1,\n\t\t2)\n\n\t  y\nend\n"
    );
}

#[test]
fn indentation_width_falls_back_to_layout_indentation_width() {
    let src = "if x\n\ty\n      z\nend\n";
    let (_, corrected) = run(src.as_bytes(), "Layout/IndentationWidth:\n  Width: 4\n");
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "if x\n    y\n      z\nend\n"
    );
    let (_, corrected) = run(
        src.as_bytes(),
        "Layout/IndentationWidth:\n  Width: 4\nLayout/IndentationStyle:\n  IndentationWidth: 3\n",
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "if x\n   y\n      z\nend\n"
    );
    let (offenses, corrected) = run(
        src.as_bytes(),
        "Layout/IndentationWidth:\n  Width: 4\nLayout/IndentationStyle:\n  EnforcedStyle: tabs\n",
    );
    assert_eq!(offenses, lines(&[(3, 6)], SPACE));
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "if x\n\ty\n\tz\nend\n"
    );
}

#[test]
fn corrector_errors_match_upstream() {
    let err = |style, width: Width, text: &[u8]| {
        Configured { style, width }
            .replacement(text)
            .map_err(|(c, m)| format!("{c}: {m}"))
    };
    let other = |class: &str, coerced: &str| Width::Other {
        class: class.into(),
        coerced: coerced.into(),
    };
    assert_eq!(err(Style::Spaces, Width::Int(0), b"\t "), Ok(b" ".to_vec()));
    assert_eq!(
        err(Style::Spaces, Width::Int(-1), b"\t"),
        Err("ArgumentError: negative argument".into())
    );
    assert_eq!(
        err(Style::Tabs, Width::Int(-3), b"  "),
        Err("ArgumentError: negative argument".into())
    );
    assert_eq!(
        err(Style::Tabs, Width::Int(0), b"  "),
        Err("ZeroDivisionError: divided by 0".into())
    );
    assert_eq!(
        err(Style::Spaces, Width::Float(2.5), b"\t"),
        Ok(b"  ".to_vec())
    );
    assert_eq!(
        err(Style::Tabs, Width::Float(2.5), b"     "),
        Ok(b"\t\t".to_vec())
    );
    assert_eq!(
        err(Style::Tabs, Width::Float(-0.0), b" "),
        Err("RangeError: float -Inf out of range of integer".into())
    );
    assert_eq!(
        err(Style::Spaces, Width::Float(f64::NAN), b"\t"),
        Err("RangeError: float NaN out of range of integer".into())
    );
    assert_eq!(
        err(Style::Spaces, other("true", "true"), b"\t"),
        Err("TypeError: no implicit conversion of true into Integer".into())
    );
    assert_eq!(
        err(Style::Tabs, other("Symbol", ":a"), b" "),
        Err("TypeError: :a can't be coerced into Integer".into())
    );
}
