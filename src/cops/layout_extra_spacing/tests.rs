//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length, message, correctable) per offense, and
/// the source with every offense's edits applied.
type Summary = Vec<(usize, usize, usize, String, bool)>;

fn run(src: &[u8], options: &str) -> (Summary, Vec<u8>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-extra-spacing-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: 3.4\nLayout/ExtraSpacing:\n{options}"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = ExtraSpacing.configure(&cop_config, &config).unwrap();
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
            (
                l,
                c + 1,
                idx.char_len(o.begin, o.end),
                o.message.clone(),
                o.correctable,
            )
        })
        .collect();
    let mut edits: Vec<(usize, usize, Vec<u8>)> = offenses
        .iter()
        .flat_map(|o| match &o.corrector {
            Some(c) => c.as_replacements(),
            None => o
                .edits
                .iter()
                .map(|e| (e.begin, e.end, e.replacement.clone()))
                .collect(),
        })
        .collect();
    edits.sort_by_key(|e| std::cmp::Reverse(e.0));
    let mut out = src.to_vec();
    for (begin, end, replacement) in edits {
        out.splice(begin..end, replacement);
    }
    let _ = std::fs::remove_dir_all(&dir);
    (summary, out)
}

const UNNECESSARY: &str = "Unnecessary spacing detected.";

#[test]
fn multiline_hash_pairs_are_left_to_hash_alignment() {
    let src = "h = {\n  a:   1,\n  bb: 2\n}\ng = {a:   1}\ns = \"é\"   + x\nfoo(1)  # c\n";
    let (offenses, corrected) = run(src.as_bytes(), "  Enabled: true\n");
    assert_eq!(
        offenses,
        vec![
            (5, 8, 2, UNNECESSARY.into(), true),
            (6, 8, 2, UNNECESSARY.into(), true),
            (7, 7, 1, UNNECESSARY.into(), true),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "h = {\n  a:   1,\n  bb: 2\n}\ng = {a: 1}\ns = \"é\" + x\nfoo(1) # c\n"
    );
}

#[test]
fn alignment_and_trailing_comments() {
    let src = "name      = \"RuboCop\"\n# Some comment and an empty line\n\nwebsite  += \"/rubocop\" unless cond\nputs        \"rubocop\"          if     debug\nobject.method(arg)  # this is a comment\n";
    let (offenses, _) = run(src.as_bytes(), "  Enabled: true\n");
    let line5 = vec![
        (5, 22, 9, UNNECESSARY.into(), true),
        (5, 34, 4, UNNECESSARY.into(), true),
    ];
    let mut all = line5.clone();
    all.push((6, 19, 1, UNNECESSARY.into(), true));
    assert_eq!(offenses, all);
    let (offenses, _) = run(
        src.as_bytes(),
        "  Enabled: true\n  AllowBeforeTrailingComments: true\n",
    );
    assert_eq!(offenses, line5);
    let (offenses, _) = run(
        src.as_bytes(),
        "  Enabled: true\n  AllowForAlignment: false\n",
    );
    let starts: Vec<(usize, usize)> = offenses.iter().map(|o| (o.0, o.1)).collect();
    assert_eq!(
        starts,
        vec![(1, 5), (4, 8), (5, 5), (5, 22), (5, 34), (6, 19)]
    );
}

#[test]
fn force_equal_sign_alignment_corrects_each_token_once() {
    let src = "a = 1\nbb   = 2\nccc = 3\n\ndef m(x   = 1, y = 2)\n  z = x\nend\n";
    let (offenses, corrected) = run(
        src.as_bytes(),
        "  Enabled: true\n  ForceEqualSignAlignment: true\n",
    );
    let asgn = "`=` is not aligned with the preceding assignment.";
    assert_eq!(
        offenses,
        vec![
            (2, 6, 1, asgn.into(), true),
            // Its tokens were all corrected with the first offense.
            (3, 5, 1, asgn.into(), false),
            // An optional argument's `=` is not an assignment.
            (5, 8, 2, UNNECESSARY.into(), true),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "a   = 1\nbb  = 2\nccc = 3\n\ndef m(x = 1, y = 2)\n  z = x\nend\n"
    );
}

#[test]
fn crlf_source() {
    let src = b"x  = 1\r\ny = 2\r\n";
    let (offenses, corrected) = run(src, "  Enabled: true\n");
    assert_eq!(offenses, vec![(1, 2, 1, UNNECESSARY.into(), true)]);
    assert_eq!(corrected, b"x = 1\r\ny = 2\r\n");
}

#[test]
fn const_hash_pattern_spans_only_its_elements() {
    // Parser's `hash_pattern` in `Foo(...)` spans its elements and
    // `**rest`, not the constant and parentheses.
    let src = "case x\nin Foo(\n  a:   1)\n  nil\nin Baz(a:   1,\n       bb:  2)\n  nil\n\
               in Qux(\n  x:   1, **r\n)\n  nil\nin Quux(y:   1,\n        **nil)\n  nil\nend\n";
    let (offenses, corrected) = run(src.as_bytes(), "  Enabled: true\n");
    assert_eq!(
        offenses,
        vec![
            (3, 5, 2, UNNECESSARY.into(), true),
            (9, 5, 2, UNNECESSARY.into(), true),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "case x\nin Foo(\n  a: 1)\n  nil\nin Baz(a:   1,\n       bb:  2)\n  nil\n\
         in Qux(\n  x: 1, **r\n)\n  nil\nin Quux(y:   1,\n        **nil)\n  nil\nend\n"
    );
}
