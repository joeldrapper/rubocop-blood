//! Expectations are upstream RuboCop 1.92.3's `--format json` output.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, message, edit begin, edit end) with byte
/// offsets; every correction removes the range.
type Row = (usize, usize, String, usize, usize);

fn run(src: &[u8], extra_config: &str) -> Vec<Row> {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-elaehk-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: 3.4\n{extra_config}"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = EmptyLinesAroundExceptionHandlingKeywords
        .configure(&cop_config, &config)
        .unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = super::super::FileContext::new(&path, &source, &parse, &config);
    let mut offenses = cop.investigate(&file);
    offenses.sort_by_key(|o| o.begin);
    let _ = std::fs::remove_dir_all(&dir);
    let idx = source.line_index();
    offenses
        .iter()
        .map(|o| {
            let (l, c) = idx.line_col(o.begin);
            assert!(o.correctable);
            assert_eq!(o.edits.len(), 1);
            let e = &o.edits[0];
            assert!(e.replacement.is_empty());
            assert_eq!((e.begin, e.end), (o.begin, o.end));
            (l, c + 1, o.message.clone(), e.begin, e.end)
        })
        .collect()
}

fn lines(rows: &[Row]) -> Vec<(usize, String)> {
    rows.iter().map(|r| (r.0, r.2.clone())).collect()
}

fn exp(e: &[(usize, &str)]) -> Vec<(usize, String)> {
    e.iter()
        .map(|&(l, m)| (l, format!("Extra empty line detected {m}.")))
        .collect()
}

const KEYWORDS: &str = "def m1
  a

rescue ArgumentError

rescue TypeError, NameError => e

  b

rescue => e
  c

end

def m2
  a
rescue
end

def m3
rescue

end

def self.m4

rescue
  x
ensure

end

begin
  a
rescue

else
  b
end

def bar
  x

rescue A

rescue => e

  y

else

ensure

end
";

#[test]
fn keywords_and_shared_lines() {
    // A blank line between two keywords is reported once, for the keyword
    // upstream visits first (`ensure`, `else`, then each `rescue`).
    assert_eq!(
        lines(&run(KEYWORDS.as_bytes(), "")),
        exp(&[
            (3, "before the `rescue`"),
            (5, "after the `rescue`"),
            (7, "after the `rescue`"),
            (9, "before the `rescue`"),
            (22, "after the `rescue`"),
            (26, "before the `rescue`"),
            (30, "after the `ensure`"),
            (36, "before the `else`"),
            (43, "before the `rescue`"),
            (45, "after the `rescue`"),
            (47, "after the `rescue`"),
            (49, "before the `else`"),
            (51, "before the `ensure`"),
            (53, "after the `ensure`"),
        ])
    );
}

const SAME_LINE: &str = "def m5; a
rescue
  b
end

begin rescue
  x

end

def m7
  a

rescue; end

begin
  a

rescue A
  b
else c end

begin
  x

ensure y end

begin
  x

ensure
  y end

def m11 = a rescue b
";

#[test]
fn keyword_on_opening_or_end_line() {
    assert_eq!(lines(&run(SAME_LINE.as_bytes(), "")), exp(&[]));
}

const MODIFIER: &str = "def m9

  a rescue b
end

def m10
  x

  a rescue b

end

x = begin

  a rescue b

end

begin
  a rescue b

  c
end

begin

  foo bar rescue baz
ensure

  z
end

foo {

  _1 rescue b

}
";

#[test]
fn lone_modifier_rescue_is_checked() {
    assert_eq!(
        lines(&run(MODIFIER.as_bytes(), "")),
        exp(&[
            (2, "before the `rescue`"),
            (14, "before the `rescue`"),
            (16, "after the `rescue`"),
            (21, "after the `rescue`"),
            (26, "before the `rescue`"),
            (29, "after the `ensure`"),
            (34, "before the `rescue`"),
            (36, "after the `rescue`"),
        ])
    );
}

const BLOCKS: &str = "foo do
  a

rescue

  b

end

foo
  .bar(1,
       2) do |x,
              y|

  x

rescue

ensure

end

foo do

rescue

  b
end
";

#[test]
fn blocks_with_block_body_styles() {
    assert_eq!(
        lines(&run(BLOCKS.as_bytes(), "")),
        exp(&[
            (3, "before the `rescue`"),
            (5, "after the `rescue`"),
            (16, "before the `rescue`"),
            (18, "before the `ensure`"),
            (20, "after the `ensure`"),
            (24, "before the `rescue`"),
            (26, "after the `rescue`"),
        ])
    );
    // Blank lines only up to the block's end or since its opening are left
    // to `Layout/EmptyLinesAroundBlockBody` under `empty_lines`.
    let el = "Layout/EmptyLinesAroundBlockBody:\n  EnforcedStyle: empty_lines\n";
    assert_eq!(
        lines(&run(BLOCKS.as_bytes(), el)),
        exp(&[
            (3, "before the `rescue`"),
            (5, "after the `rescue`"),
            (16, "before the `rescue`"),
            (18, "before the `ensure`"),
            (26, "after the `rescue`"),
        ])
    );
    // `for_enabled_cop` reads nothing from a disabled cop.
    let disabled = format!("{el}  Enabled: false\n");
    assert_eq!(
        lines(&run(BLOCKS.as_bytes(), &disabled)),
        lines(&run(BLOCKS.as_bytes(), ""))
    );
}

#[test]
fn crlf_removes_both_bytes() {
    let src = b"def x\r\n  a\r\n\r\nrescue\r\n\r\n  b\r\nend\r\n";
    assert_eq!(
        run(src, ""),
        vec![
            (
                3,
                1,
                "Extra empty line detected before the `rescue`.".to_string(),
                12,
                14
            ),
            (
                5,
                1,
                "Extra empty line detected after the `rescue`.".to_string(),
                22,
                24
            ),
        ]
    );
}

#[test]
fn whitespace_lines_are_not_empty() {
    let src = "begin\n  a\n  \nrescue\n\t\n  b\nend\n";
    assert_eq!(lines(&run(src.as_bytes(), "")), exp(&[]));
}
