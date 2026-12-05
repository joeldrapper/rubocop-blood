//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::{FileContext, NativeCop};
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 0-based column, message, correctable) per offense, and the
/// source with every offense's edits applied.
type Summary = Vec<(usize, usize, String, bool)>;

fn run(src: &str, options: &str) -> (Summary, String) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-block-alignment-{}-{}",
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
    let cop = BlockAlignment.configure(&cop_config, &config).unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = FileContext::new(&path, &source, &parse, &config);
    let mut offenses = cop.investigate(&file);
    offenses.sort_by_key(|o| o.begin);
    let idx = source.line_index();
    let summary = offenses
        .iter()
        .map(|o| {
            let (l, c) = idx.line_col(o.begin);
            (l, c, o.message.clone(), o.correctable)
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
    let mut out = src.as_bytes().to_vec();
    for (b, e, r) in edits {
        out.splice(b..e, r);
    }
    let _ = std::fs::remove_dir_all(&dir);
    (summary, String::from_utf8(out).unwrap())
}

fn style(s: &str) -> String {
    format!("Layout/BlockAlignment:\n  EnforcedStyleAlignWith: {s}\n")
}

/// `do...end` and `{...}`, chains across lines, an op-assign and a masgn,
/// `_1`/`it` blocks and `&.` chains.
const MIXED: &str = "foo.bar\n  .each do\n    baz\n      end\nx = foo.map { |y|\n  y\n    }\na += foo do\n  end\na, b = foo do\n  end\nfoo.each do\n  _1\n  end\nfoo&.each {\n  it }\nfoo do\n  end&.bar do\nend\nfoo do\n  end.bar do\nend\n";

fn msg(end: &str, at: (usize, usize), rest: &str) -> String {
    format!("`{end}` at {}, {} is not aligned with {rest}.", at.0, at.1)
}

#[test]
fn either_style() {
    let (offenses, corrected) = run(MIXED, &style("either"));
    assert_eq!(
        offenses,
        vec![
            (
                4,
                6,
                msg("end", (4, 6), "`foo.bar` at 1, 0 or `.each do` at 2, 2"),
                true
            ),
            (7, 4, msg("}", (7, 4), "`x = foo.map { |y|` at 5, 0"), true),
            (9, 2, msg("end", (9, 2), "`a` at 8, 0"), true),
            (11, 2, msg("end", (11, 2), "`a, b` at 10, 0"), true),
            (14, 2, msg("end", (14, 2), "`foo.each do` at 12, 0"), true),
            (18, 2, msg("end", (18, 2), "`foo do` at 17, 0"), true),
            (21, 2, msg("end", (21, 2), "`foo do` at 20, 0"), true),
        ]
    );
    assert_eq!(
        corrected,
        "foo.bar\n  .each do\n    baz\nend\nx = foo.map { |y|\n  y\n}\na += foo do\nend\na, b = foo do\nend\nfoo.each do\n  _1\nend\nfoo&.each {\n  it }\nfoo do\nend&.bar do\nend\nfoo do\nend.bar do\nend\n"
    );
}

#[test]
fn start_of_block_style() {
    let (offenses, corrected) = run(MIXED, &style("start_of_block"));
    assert_eq!(
        offenses,
        vec![
            (4, 6, msg("end", (4, 6), "`.each do` at 2, 2"), true),
            (7, 4, msg("}", (7, 4), "`x = foo.map { |y|` at 5, 0"), true),
            (9, 2, msg("end", (9, 2), "`a += foo do` at 8, 0"), true),
            (11, 2, msg("end", (11, 2), "`a, b = foo do` at 10, 0"), true),
            (14, 2, msg("end", (14, 2), "`foo.each do` at 12, 0"), true),
            (18, 2, msg("end", (18, 2), "`foo do` at 17, 0"), true),
            (19, 0, msg("end", (19, 0), "`end&.bar do` at 18, 2"), true),
            (21, 2, msg("end", (21, 2), "`foo do` at 20, 0"), true),
            (22, 0, msg("end", (22, 0), "`end.bar do` at 21, 2"), true),
        ]
    );
    assert_eq!(
        corrected,
        "foo.bar\n  .each do\n    baz\n  end\nx = foo.map { |y|\n  y\n}\na += foo do\nend\na, b = foo do\nend\nfoo.each do\n  _1\nend\nfoo&.each {\n  it }\nfoo do\nend&.bar do\n  end\nfoo do\nend.bar do\n  end\n"
    );
}

#[test]
fn start_of_line_style() {
    let (offenses, _) = run(MIXED, &style("start_of_line"));
    assert_eq!(
        offenses[0],
        (4, 6, msg("end", (4, 6), "`foo.bar` at 1, 0"), true)
    );
    assert_eq!(offenses.len(), 7);
}

#[test]
fn do_on_an_argument_continuation_line() {
    let src = "foo(a,\n    b) do\n  x\n    end\nfoo a,\n    b do\n  x\nend\n";
    let (offenses, _) = run(src, &style("either"));
    assert_eq!(offenses, vec![]);
    let (offenses, corrected) = run(src, &style("start_of_block"));
    assert_eq!(
        offenses,
        vec![
            (4, 4, msg("end", (4, 4), "`foo(a,` at 1, 0"), true),
            (8, 0, msg("end", (8, 0), "`b do` at 6, 4"), true),
        ]
    );
    assert_eq!(
        corrected,
        "foo(a,\n    b) do\n  x\nend\nfoo a,\n    b do\n  x\n    end\n"
    );
}

#[test]
fn tabs_replace_the_indentation() {
    let src = "def m\n\tfoo.each do\n\t\tbar\n\t\t  end\n\tx = 1; y.map do\n\tend\nend\n";
    let tabs = "Layout/IndentationStyle:\n  EnforcedStyle: tabs\n";
    let (offenses, corrected) = run(src, &format!("{}{tabs}", style("start_of_line")));
    assert_eq!(
        offenses,
        vec![
            (4, 4, msg("end", (4, 4), "`foo.each do` at 2, 1"), true),
            (6, 1, msg("end", (6, 1), "`y.map do` at 5, 8"), true),
        ]
    );
    // The second anchor does not begin its line: spaces are added.
    assert_eq!(
        corrected,
        "def m\n\tfoo.each do\n\t\tbar\n\tend\n\tx = 1; y.map do\n\t       end\nend\n"
    );
}

#[test]
fn crlf_source() {
    let (offenses, corrected) = run("foo.each do\r\n  bar\r\n  end\r\n", &style("either"));
    assert_eq!(
        offenses,
        vec![(3, 2, msg("end", (3, 2), "`foo.each do` at 1, 0"), true)]
    );
    assert_eq!(corrected, "foo.each do\r\n  bar\r\nend\r\n");
}
