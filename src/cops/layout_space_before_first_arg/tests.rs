//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length) per offense, and the source with every
/// offense's edits applied.
type Summary = Vec<(usize, usize, usize)>;

fn run(src: &[u8], options: &str) -> (Summary, Vec<u8>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-space-before-first-arg-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: 3.4\nLayout/SpaceBeforeFirstArg:\n{options}"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = SpaceBeforeFirstArg.configure(&cop_config, &config).unwrap();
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
            assert_eq!(o.message, MSG);
            assert!(o.correctable);
            let (l, c) = idx.line_col(o.begin);
            (l, c + 1, idx.char_len(o.begin, o.end))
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

fn check(src: &str, options: &str, expected: Summary, corrected: &str) {
    let (offenses, out) = run(src.as_bytes(), options);
    assert_eq!(offenses, expected, "offenses for {src:?}");
    assert_eq!(String::from_utf8(out).unwrap(), corrected);
}

#[test]
fn extra_and_missing_space() {
    check(
        "something  x\nsomething   y, z\nsomething'hello'\nputs\tx\nputs \t x\n",
        "  Enabled: true\n",
        vec![(1, 10, 2), (2, 10, 3), (3, 10, 0), (5, 5, 3)],
        "something x\nsomething y, z\nsomething 'hello'\nputs\tx\nputs x\n",
    );
}

#[test]
fn receivers_safe_navigation_and_block_pass() {
    // The `zzz` lines keep the arguments from aligning with each other.
    let z = "zzzzzzzzzzzz\n";
    let lines = [
        "a.b  c\n",
        "a&.b  c\n",
        "A::b  c\n",
        "foo  &blk\n",
        "foo  *args\n",
        "bar  a: 1\n",
    ];
    let src = lines.join(z);
    let corrected = lines.map(|l| l.replacen("  ", " ", 1)).join(z);
    check(
        &src,
        "  Enabled: true\n",
        vec![
            (1, 4, 2),
            (3, 5, 2),
            (5, 5, 2),
            (7, 4, 2),
            (9, 4, 2),
            (11, 4, 2),
        ],
        &corrected,
    );
}

#[test]
fn skips_operators_setters_keywords_and_parentheses() {
    check(
        "a +  b\n!  x\na.b =  1\na&.b =  1\na.+  b\nsuper  x\nyield  x\nreturn  x\n\
         foo(  x)\na[  1]\na[1] =  2\nfoo.()  \n",
        "  Enabled: true\n",
        vec![],
        "a +  b\n!  x\na.b =  1\na&.b =  1\na.+  b\nsuper  x\nyield  x\nreturn  x\n\
         foo(  x)\na[  1]\na[1] =  2\nfoo.()  \n",
    );
}

#[test]
fn first_line_is_the_receivers() {
    // `same_line?` compares with the call's first line, not the selector's.
    let src = "[1,\n 2].include?  x\nfoo.\n  bar  x\nfoo.\n  bar'x'\n";
    check(
        src,
        "  Enabled: true\n",
        vec![(6, 6, 0)],
        "[1,\n 2].include?  x\nfoo.\n  bar  x\nfoo.\n  bar 'x'\n",
    );
}

#[test]
fn alignment() {
    let src = "form.inline_input   :full_name,     as: :string\n\
               form.disabled_input :password,      as: :passwd\n\
               form.masked_input   :zip_code,      as: :string\n";
    check(src, "  Enabled: true\n", vec![], src);
    check(
        src,
        "  Enabled: true\n  AllowForAlignment: false\n",
        vec![(1, 18, 3), (3, 18, 3)],
        "form.inline_input :full_name,     as: :string\n\
         form.disabled_input :password,      as: :passwd\n\
         form.masked_input :zip_code,      as: :string\n",
    );
}

#[test]
fn multibyte_and_crlf() {
    check(
        "x = \"é\"; puts  x\r\nputs  \"é\"\r\n",
        "  Enabled: true\n",
        vec![(1, 14, 2), (2, 5, 2)],
        "x = \"é\"; puts x\r\nputs \"é\"\r\n",
    );
}
