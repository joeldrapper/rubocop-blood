//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::{FileContext, NativeCop};
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, message, correctable) per offense, the source
/// with every correction applied, and the cop errors' (line, message).
type Run = (
    Vec<(usize, usize, String, bool)>,
    String,
    Vec<(u64, String)>,
);

fn run(src: &str, yml: &str) -> Run {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-elaam-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: 3.4\n{yml}"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = EmptyLinesAroundAccessModifier
        .configure(&cop_config, &config)
        .unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = FileContext::new(&path, &source, &parse, &config);
    let mut offenses = cop.investigate(&file);
    offenses.sort_by_key(|o| o.begin);
    let idx = source.line_index();
    let mut all = Corrector::new(source.raw.len());
    let summary = offenses
        .iter()
        .map(|o| {
            if let Some(c) = &o.corrector {
                all.merge(c).unwrap();
            }
            let (l, c) = idx.line_col(o.begin);
            (l, c + 1, o.message.clone(), o.correctable)
        })
        .collect();
    let errors = file
        .errors
        .take()
        .into_iter()
        .map(|e| (e.line.unwrap(), e.message))
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    (
        summary,
        String::from_utf8(all.rewrite(&source.raw)).unwrap(),
        errors,
    )
}

const ONLY_BEFORE: &str = "Layout/EmptyLinesAroundAccessModifier:\n  EnforcedStyle: only_before\n";

fn both(m: &str) -> String {
    format!("Keep a blank line before and after `{m}`.")
}

#[test]
fn around_inserts_both_lines() {
    let src = "class Foo\n  def bar; end\n  private\n  def baz; end\nend\n";
    let (o, fixed, e) = run(src, "");
    assert_eq!(o, vec![(3, 3, both("private"), true)]);
    assert_eq!(
        fixed,
        "class Foo\n  def bar; end\n\n  private\n\n  def baz; end\nend\n"
    );
    assert!(e.is_empty());
}

#[test]
fn start_and_end_of_body() {
    let src =
        "class Foo\n  private\n  def baz; end\nend\nmodule M\n  def a; end\n\n  private\nend\n";
    let (o, fixed, _) = run(src, "");
    assert_eq!(
        o,
        vec![(2, 3, "Keep a blank line after `private`.".into(), true)]
    );
    assert_eq!(
        fixed,
        "class Foo\n  private\n\n  def baz; end\nend\nmodule M\n  def a; end\n\n  private\nend\n"
    );
}

#[test]
fn comment_and_arguments_and_def() {
    let src = "class Foo\n  def a; end\n\n  private # x\n  # y\n  def b; end\n  private :b\n  private def c; end\nend\n";
    let (o, _, _) = run(src, "");
    assert_eq!(o, vec![(4, 3, both("private"), true)]);
}

#[test]
fn blocks_and_constructors() {
    let src = "Foo = Struct.new(:a) do\n  protected\n  def x; end\nend\nfoo do\n  bar\n  private\nend\ndef m\n  private\n  x\nend\n";
    let (o, fixed, _) = run(src, "");
    assert_eq!(
        o,
        vec![
            (2, 3, "Keep a blank line after `protected`.".into(), true),
            (7, 3, both("private"), true),
        ]
    );
    // The last child of a block body gets no line after it
    // (`Layout/EmptyLinesAroundBlockBody` is `no_empty_lines`).
    assert_eq!(
        fixed,
        "Foo = Struct.new(:a) do\n  protected\n\n  def x; end\nend\nfoo do\n  bar\n\n  private\nend\ndef m\n  private\n  x\nend\n"
    );
}

#[test]
fn inside_if_and_module_function() {
    let src = "module M\n  if x\n    def a; end\n    module_function\n    def b; end\n  end\nend\n";
    let (o, _, _) = run(src, "");
    assert_eq!(o, vec![(4, 5, both("module_function"), true)]);
}

#[test]
fn only_before_removes_the_blank_line_after() {
    let src = "class Foo\n  def bar; end\n\n  private\n\n  def baz; end\n  protected\n  def q; end\nend\n";
    let (o, fixed, _) = run(src, ONLY_BEFORE);
    assert_eq!(
        o,
        vec![
            (4, 3, "Remove a blank line after `private`.".into(), true),
            (7, 3, "Keep a blank line before `protected`.".into(), true),
        ]
    );
    assert_eq!(
        fixed,
        "class Foo\n  def bar; end\n\n  private\n  def baz; end\n\n  protected\n  def q; end\nend\n"
    );
}

#[test]
fn crlf() {
    let src = "class Foo\r\n  def bar; end\r\n  private\r\n  def baz; end\r\nend\r\n";
    let (o, fixed, _) = run(src, "");
    assert_eq!(o, vec![(3, 3, both("private"), true)]);
    assert_eq!(
        fixed,
        "class Foo\r\n  def bar; end\r\n\n  private\n\r\n  def baz; end\r\nend\r\n"
    );
}

#[test]
fn last_line_raises() {
    let (o, _, e) = run("foo\nprivate", "");
    assert!(o.is_empty());
    assert_eq!(
        e,
        vec![(2, "undefined method `blank?' for nil".to_string())]
    );
    let (o, _, e) = run("private # x\n# y\n", "");
    assert!(o.is_empty());
    assert_eq!(
        e,
        vec![(1, "undefined method `any_block_type?' for nil".to_string())]
    );
}

#[test]
fn a_condition_equal_to_a_branch_is_a_modifier() {
    let positions = |src: &str| -> Vec<(usize, usize)> {
        run(src, "").0.iter().map(|o| (o.0, o.1)).collect()
    };
    assert_eq!(
        positions("class A\n  if private\n    private\n  end\nend\n"),
        [(2, 6), (3, 5)]
    );
    assert_eq!(
        positions("class A\n  if private\n    public\n  end\nend\n"),
        [(3, 5)]
    );
}
