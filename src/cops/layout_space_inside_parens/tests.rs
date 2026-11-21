//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length, "Sp"/"No" message prefix) per offense,
/// and the source with every offense's edits applied.
type Summary = Vec<(usize, usize, usize, &'static str)>;

fn run(src: &[u8], style: &str) -> (Summary, Vec<u8>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-space-inside-parens-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!(
            "AllCops:\n  TargetRubyVersion: 3.4\nLayout/SpaceInsideParens:\n  EnforcedStyle: {style}\n"
        ),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = SpaceInsideParens.configure(&cop_config, &config).unwrap();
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
            let kind = if o.message == MSG { "Sp" } else { "No" };
            (l, c + 1, idx.char_len(o.begin, o.end), kind)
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

const SRC: &str = "g( ( ( 3 + 5 ) * f) ** x, 5 )\nfoo ( 1 )\ny( )\np(é)\nfoo( # c\n  1 )\n";

#[test]
fn no_space() {
    let (offenses, corrected) = run(SRC.as_bytes(), "no_space");
    assert_eq!(
        offenses,
        vec![
            (1, 3, 1, "Sp"),
            (1, 5, 1, "Sp"),
            (1, 7, 1, "Sp"),
            (1, 13, 1, "Sp"),
            (1, 28, 1, "Sp"),
            // The `(` of `foo (` is a tLPAREN_ARG: only its `)` is checked.
            (2, 8, 1, "Sp"),
            (3, 3, 1, "Sp"),
            (6, 4, 1, "Sp"),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "g(((3 + 5) * f) ** x, 5)\nfoo ( 1)\ny()\np(é)\nfoo( # c\n  1)\n"
    );
}

#[test]
fn space() {
    let (offenses, corrected) = run(SRC.as_bytes(), "space");
    assert_eq!(
        offenses,
        vec![
            (1, 19, 1, "No"),
            (3, 3, 1, "Sp"),
            (4, 3, 1, "No"),
            (4, 4, 1, "No")
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "g( ( ( 3 + 5 ) * f ) ** x, 5 )\nfoo ( 1 )\ny()\np( é )\nfoo( # c\n  1 )\n"
    );
}

#[test]
fn compact() {
    let (offenses, corrected) = run(SRC.as_bytes(), "compact");
    assert_eq!(
        offenses,
        vec![
            (1, 3, 1, "Sp"),
            (1, 5, 1, "Sp"),
            (1, 19, 1, "No"),
            (3, 3, 1, "Sp"),
            (4, 3, 1, "No"),
            (4, 4, 1, "No"),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "g((( 3 + 5 ) * f ) ** x, 5 )\nfoo ( 1 )\ny()\np( é )\nfoo( # c\n  1 )\n"
    );
    // Only a single space between two parens is removed: the two spaces
    // stay, and only the inner `(a)` gets its spaces.
    let (offenses, _) = run(b"x = (  (a)  )\n", "compact");
    assert_eq!(offenses, vec![(1, 9, 1, "No"), (1, 10, 1, "No")]);
}

#[test]
fn crlf_source() {
    let src = b"foo( 1 )\r\nbaz(\r\n)\r\n";
    let (offenses, corrected) = run(src, "space");
    // `(\n)` is not `()`: the line break is removed.
    assert_eq!(offenses, vec![(2, 5, 1, "Sp")]);
    assert_eq!(corrected, b"foo( 1 )\r\nbaz()\r\n");
    let (offenses, corrected) = run(src, "no_space");
    assert_eq!(offenses, vec![(1, 5, 1, "Sp"), (1, 7, 1, "Sp")]);
    assert_eq!(corrected, b"foo(1)\r\nbaz(\r\n)\r\n");
}

const SRC2: &str = "def m( a, b )\n  foo(<<~EOS )\n    x ( y )\n  EOS\nend\nfoo ((1))\nx = ((a ))\nbar(\n  1 )\nbaz( (1), 2 )\n";

/// `def` params, a heredoc argument (its body is not looked at past the
/// opener's line), a `tLPAREN_ARG` holding a `tLPAREN`, `((` and a `)` on
/// the line after its `(`.
#[test]
fn heredoc_def_and_lparen_arg() {
    let (offenses, corrected) = run(SRC2.as_bytes(), "no_space");
    assert_eq!(
        offenses,
        vec![
            (1, 7, 1, "Sp"),
            (1, 12, 1, "Sp"),
            (2, 13, 1, "Sp"),
            (7, 8, 1, "Sp"),
            (9, 4, 1, "Sp"),
            (10, 5, 1, "Sp"),
            (10, 12, 1, "Sp"),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "def m(a, b)\n  foo(<<~EOS)\n    x ( y )\n  EOS\nend\nfoo ((1))\nx = ((a))\nbar(\n  1)\nbaz((1), 2)\n"
    );

    let (offenses, corrected) = run(SRC2.as_bytes(), "space");
    assert_eq!(
        offenses,
        vec![
            (2, 7, 1, "No"),
            (6, 7, 1, "No"),
            (6, 8, 1, "No"),
            (6, 9, 1, "No"),
            (7, 6, 1, "No"),
            (7, 7, 1, "No"),
            (7, 10, 1, "No"),
            (10, 7, 1, "No"),
            (10, 8, 1, "No"),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "def m( a, b )\n  foo( <<~EOS )\n    x ( y )\n  EOS\nend\nfoo (( 1 ) )\nx = ( ( a ) )\nbar(\n  1 )\nbaz( ( 1 ), 2 )\n"
    );

    // The `tLPAREN_ARG`/`tLPAREN` pair of `foo ((` is neither left parens
    // nor checked for a missing space.
    let (offenses, corrected) = run(SRC2.as_bytes(), "compact");
    assert_eq!(
        offenses,
        vec![
            (2, 7, 1, "No"),
            (6, 7, 1, "No"),
            (6, 8, 1, "No"),
            (7, 7, 1, "No"),
            (10, 5, 1, "Sp"),
            (10, 7, 1, "No"),
            (10, 8, 1, "No"),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "def m( a, b )\n  foo( <<~EOS )\n    x ( y )\n  EOS\nend\nfoo (( 1 ))\nx = (( a ))\nbar(\n  1 )\nbaz(( 1 ), 2 )\n"
    );
}
