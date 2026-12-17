//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length, message) per offense.
type Summary = Vec<(usize, usize, usize, &'static str)>;

struct Run {
    offenses: Summary,
    /// The source with every offense's edits applied.
    corrected: Vec<u8>,
    /// (line, column, class) of each recorded cop error.
    errors: Vec<(u64, u64, String)>,
}

fn run(src: &[u8], style: &str) -> Run {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-lcls-{}-{}",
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
    let cop = LineContinuationLeadingSpace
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
            let msg = if o.message == MSG_LEADING {
                MSG_LEADING
            } else {
                MSG_TRAILING
            };
            (l, c + 1, idx.char_len(o.begin, o.end), msg)
        })
        .collect();
    let mut edits: Vec<&Edit> = offenses.iter().flat_map(|o| &o.edits).collect();
    edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
    let mut corrected = src.to_vec();
    for e in edits {
        corrected.splice(e.begin..e.end, e.replacement.iter().copied());
    }
    let errors = file
        .errors
        .borrow()
        .iter()
        .map(|e| (e.line.unwrap(), e.column.unwrap(), e.class.clone()))
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    Run {
        offenses: summary,
        corrected,
        errors,
    }
}

fn text(b: &[u8]) -> &str {
    std::str::from_utf8(b).unwrap()
}

#[test]
fn trailing_style_moves_leading_spaces_up() {
    let src = "x = 'this text is too' \\\n    ' long'\ny = 'a' \\\n  \"  b#{c}\" \\\n  '\td'\n";
    let r = run(src.as_bytes(), "trailing");
    assert_eq!(
        r.offenses,
        vec![
            (2, 6, 1, MSG_TRAILING),
            (4, 4, 2, MSG_TRAILING),
            (5, 4, 1, MSG_TRAILING),
        ]
    );
    assert_eq!(
        text(&r.corrected),
        "x = 'this text is too ' \\\n    'long'\ny = 'a  ' \\\n  \"b#{c}\t\" \\\n  'd'\n"
    );
    assert!(r.errors.is_empty());
}

#[test]
fn leading_style_moves_trailing_spaces_down() {
    let src = "x = 'this text is too ' \\\n    'long'\ny = \"a#{b}  \" \\\n  'c'\n";
    let r = run(src.as_bytes(), "leading");
    assert_eq!(
        r.offenses,
        vec![(1, 22, 1, MSG_LEADING), (3, 11, 2, MSG_LEADING)]
    );
    assert_eq!(
        text(&r.corrected),
        "x = 'this text is too' \\\n    ' long'\ny = \"a#{b}\" \\\n  '  c'\n"
    );
}

#[test]
fn multibyte_columns_count_characters() {
    let src = "x = \"日本語 \" \\\n    \" テキスト\"\n";
    let r = run(src.as_bytes(), "trailing");
    assert_eq!(r.offenses, vec![(2, 6, 1, MSG_TRAILING)]);
    assert_eq!(
        text(&r.corrected),
        "x = \"日本語  \" \\\n    \"テキスト\"\n"
    );
    let r = run(src.as_bytes(), "leading");
    assert_eq!(r.offenses, vec![(1, 9, 1, MSG_LEADING)]);
}

#[test]
fn single_literals_are_never_checked() {
    // A literal split over lines is a `dstr` whose children cover every line.
    let src = "w = 'a \\\n b'\nv = \"a #{b} \\\\\n c\"\nu = \"a \\\n b\"\n";
    assert!(run(src.as_bytes(), "trailing").offenses.is_empty());
    assert!(run(src.as_bytes(), "leading").offenses.is_empty());
}

#[test]
fn missing_quote_on_the_other_line_raises() {
    // `first_line[LINE_1_ENDING]` is nil: the offense is dropped.
    let src = "x = %q(a) \\\n  ' b'\nz = <<~X \\\n  ' b'\nX\n'c'\ny = 'a' \\\n  ' b'\n";
    let r = run(src.as_bytes(), "trailing");
    assert_eq!(r.offenses, vec![(8, 4, 1, MSG_TRAILING)]);
    assert_eq!(
        r.errors,
        vec![
            (1, 4, "NoMethodError".to_string()),
            (3, 4, "NoMethodError".to_string())
        ]
    );
}

#[test]
fn crlf_lines_are_not_continuations() {
    let src = b"x = 'a' \\\r\n    ' b'\r\n";
    assert!(run(src, "trailing").offenses.is_empty());
}

#[test]
fn crlf_lines_shift_later_offenses() {
    // Each CRLF line before the pair moves the range one character right.
    let src = b"z = \"q\r\nr\r\ns  \" \\\n  ' t' \\\n  '  u'\n";
    let r = run(src, "trailing");
    assert_eq!(
        r.offenses,
        vec![(4, 6, 1, MSG_TRAILING), (5, 6, 2, MSG_TRAILING)]
    );
}

#[test]
fn shift_jis_trail_backslash_is_not_a_continuation() {
    // `ソ` is `83 5C` in Shift_JIS: `end_with?("\\\n")` is false there.
    let src = b"# encoding: shift_jis\na = <<~X \\\n  q \x83\\\n  '  x\nX\n  ' w'\n";
    let r = run(src, "trailing");
    assert!(r.offenses.is_empty());
    assert!(r.errors.is_empty());
}

#[test]
fn corrections_land_on_character_boundaries() {
    let src = "d = 'ä' \\\n    ' ö'\ne = 'ほげ ' \\\n    'x'\n";
    assert_eq!(
        text(&run(src.as_bytes(), "trailing").corrected),
        "d = 'ä ' \\\n    'ö'\ne = 'ほげ ' \\\n    'x'\n"
    );
    assert_eq!(
        text(&run(src.as_bytes(), "leading").corrected),
        "d = 'ä' \\\n    ' ö'\ne = 'ほげ' \\\n    ' x'\n"
    );
}
