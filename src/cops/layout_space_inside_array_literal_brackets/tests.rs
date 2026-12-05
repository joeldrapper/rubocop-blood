//! Expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// The (1-based line, 0-based column) of each offense and each error.
type Run = (Vec<(usize, usize)>, Vec<(u64, u64)>);

fn run(style: &str, src: &str) -> Run {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-space-inside-array-literal-brackets-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: 3.4\n{COP_NAME}:\n  EnforcedStyle: {style}\n"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = SpaceInsideArrayLiteralBrackets
        .configure(&cop_config, &config)
        .unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = FileContext::new(&path, &source, &parse, &config);
    let offenses = cop.investigate(&file);
    let idx = source.line_index();
    let offenses = offenses.iter().map(|o| idx.line_col(o.begin)).collect();
    let errors = file
        .errors
        .borrow()
        .iter()
        .map(|e| {
            assert_eq!(e.cop, COP_NAME);
            assert_eq!(e.class, "NoMethodError");
            assert_eq!(e.message, "undefined method `[]' for nil");
            (e.line.unwrap(), e.column.unwrap())
        })
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    (offenses, errors)
}

#[test]
fn heredoc_data_marker_line_raises_for_multiline_arrays() {
    let src = "foo(<<~X)\n__END__\n#{[ a ]}\n#{[a ,\n  b ]}\nX\n";
    // `end_ok` reads the `]` line; the single-line array before it stays.
    assert_eq!(run("no_space", src), (vec![(3, 3), (3, 5)], vec![(4, 2)]));
    assert_eq!(run("space", src), (vec![], vec![(4, 2)]));
    // `]` at column 0 is never read.
    assert_eq!(
        run("no_space", "foo(<<~X)\n__END__\n#{[ a,\n]}\nX\n"),
        (vec![(3, 3)], vec![])
    );
}

#[test]
fn heredoc_data_marker_line_raises_in_compact_style() {
    // `closing_bracket_kept_apart?` (in the corrector block of the left
    // offense, which is lost, or after it) raises for single-line arrays too.
    assert_eq!(
        run("compact", "foo(<<~X)\n__END__\n#{[ a ]} #{[b]}\nX\n"),
        (vec![], vec![(3, 2), (3, 11)])
    );
    // Before the cut nothing changes.
    assert_eq!(
        run("compact", "foo(<<~X)\n#{[b]}\n__END__\nX\n"),
        (vec![(2, 2), (2, 4)], vec![])
    );
    // Not the last line of code: no cut.
    assert_eq!(
        run("compact", "foo(<<~X)\n__END__\n#{[b]}\nX\nbar\n"),
        (vec![(3, 2), (3, 4)], vec![])
    );
}

#[test]
fn heredoc_data_marker_line_in_patterns() {
    // Parser's `array_pattern` in `Foo[...]` begins at its first element.
    assert_eq!(
        run(
            "no_space",
            "foo(<<~X)\n__END__\n#{case x\nin Foo[a,\n  b ] then 1\nin [ c,\n d ] then 2\nend}\nX\n"
        ),
        (vec![], vec![(4, 7), (6, 3)])
    );
}
