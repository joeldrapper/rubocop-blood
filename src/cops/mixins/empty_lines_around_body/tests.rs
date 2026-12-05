//! The mixin's style logic, driven the way upstream's
//! `Layout/EmptyLinesAroundClassBody` drives it (`on_class`, `on_sclass`),
//! plus its helpers. Expectations are upstream RuboCop 1.92.3's output for
//! that cop under each `EnforcedStyle`.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use ruby_prism::{ClassNode, SingletonClassNode, Visit};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, message, edit begin, edit end, replacement).
type Row = (usize, usize, String, usize, usize, String);

struct ClassBody<'a, 'f> {
    src: &'a SourceFile,
    checker: Checker<'a, 'f>,
}

impl<'pr> Visit<'pr> for ClassBody<'_, '_> {
    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        let src = self.src;
        let loc = node.location();
        let target = Target {
            first_line: first_line(src, &loc),
            last_line: last_line(src, &loc),
            single_line: first_line(src, &loc) == last_line(src, &loc),
        };
        let adjusted = node.superclass().map(|s| last_line(src, &s.location()));
        let body = Body::from_prism(src, node.body());
        self.checker.check(target, body.as_ref(), adjusted);
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        let src = self.src;
        let loc = node.location();
        let target = Target {
            first_line: first_line(src, &loc),
            last_line: last_line(src, &loc),
            single_line: first_line(src, &loc) == last_line(src, &loc),
        };
        let body = Body::from_prism(src, node.body());
        self.checker.check(target, body.as_ref(), None);
        ruby_prism::visit_singleton_class_node(self, node);
    }
}

fn run(src: &str, style: Style) -> Vec<Row> {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-elab-mixin-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        "AllCops:\n  TargetRubyVersion: 3.4\n",
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = FileContext::new(&path, &source, &parse, &config);
    let mut v = ClassBody {
        src: &source,
        checker: Checker::new(&file, "Layout/EmptyLinesAroundClassBody", "class", style),
    };
    v.visit(&parse.node());
    let mut offenses = v.checker.into_offenses();
    offenses.sort_by_key(|o| o.begin);
    let _ = std::fs::remove_dir_all(&dir);
    let idx = source.line_index();
    offenses
        .iter()
        .map(|o| {
            let (l, c) = idx.line_col(o.begin);
            assert_eq!(o.edits.len(), 1);
            let e = &o.edits[0];
            (
                l,
                c + 1,
                o.message.clone(),
                e.begin,
                e.end,
                e.replacement_str().into_owned(),
            )
        })
        .collect()
}

fn rows(expected: &[(usize, usize, &str, usize, usize, &str)]) -> Vec<Row> {
    expected
        .iter()
        .map(|&(l, c, m, b, e, r)| (l, c, m.to_string(), b, e, r.to_string()))
        .collect()
}

const CLASSES: &str = r#"class A
  def a; end
end

class B

  def b; end

end

class C
  class D
    x
  end
end

class E

  class F

    x

  end

end

class G
  include Foo
  # comment
  def g; end
end

class H
  include Foo

  private
  def h; end
end

class I
  attr_reader :i
  private if x
end

class J < Base
  x = 1; def j; end
end

class K
  y
  # c1
  # c2
  protected
end

class << self
  z
end

class L
  include A
  def self.l; end
end

class M

  include A

  module N; end
end
"#;

#[test]
fn class_body_empty_lines_special() {
    let expected = [
        (
            2,
            1,
            "Empty line missing at class body beginning.",
            7,
            8,
            "\n\n",
        ),
        (
            3,
            1,
            "Empty line missing at class body end.",
            20,
            21,
            "\n\n",
        ),
        (
            14,
            1,
            "Empty line missing at class body end.",
            77,
            78,
            "\n\n",
        ),
        (
            18,
            1,
            "Extra empty line detected at class body beginning.",
            97,
            98,
            "",
        ),
        (
            20,
            1,
            "Extra empty line detected at class body beginning.",
            108,
            109,
            "",
        ),
        (
            24,
            1,
            "Extra empty line detected at class body end.",
            122,
            123,
            "",
        ),
        (
            29,
            1,
            "Empty line missing before first def definition",
            149,
            150,
            "\n\n",
        ),
        (
            31,
            1,
            "Empty line missing at class body end.",
            174,
            175,
            "\n\n",
        ),
        (
            38,
            1,
            "Empty line missing at class body end.",
            225,
            226,
            "\n\n",
        ),
        (
            42,
            1,
            "Empty line missing before first if definition",
            255,
            256,
            "\n\n",
        ),
        (
            43,
            1,
            "Empty line missing at class body end.",
            270,
            271,
            "\n\n",
        ),
        (
            47,
            1,
            "Empty line missing at class body end.",
            310,
            311,
            "\n\n",
        ),
        (
            51,
            1,
            "Empty line missing before first send definition",
            327,
            328,
            "\n\n",
        ),
        (
            54,
            1,
            "Empty line missing at class body end.",
            353,
            354,
            "\n\n",
        ),
        (
            58,
            1,
            "Empty line missing at class body end.",
            376,
            377,
            "\n\n",
        ),
        (
            62,
            1,
            "Empty line missing before first defs definition",
            401,
            402,
            "\n\n",
        ),
        (
            63,
            1,
            "Empty line missing at class body end.",
            419,
            420,
            "\n\n",
        ),
        (
            66,
            1,
            "Extra empty line detected at class body beginning.",
            433,
            434,
            "",
        ),
        (
            70,
            1,
            "Empty line missing at class body end.",
            462,
            463,
            "\n\n",
        ),
    ];
    assert_eq!(run(CLASSES, Style::EmptyLinesSpecial), rows(&expected));
}

#[test]
fn class_body_empty_lines_except_namespace() {
    let expected = [
        (
            2,
            1,
            "Empty line missing at class body beginning.",
            7,
            8,
            "\n\n",
        ),
        (
            3,
            1,
            "Empty line missing at class body end.",
            20,
            21,
            "\n\n",
        ),
        (
            13,
            1,
            "Empty line missing at class body beginning.",
            71,
            72,
            "\n\n",
        ),
        (
            14,
            1,
            "Empty line missing at class body end.",
            77,
            78,
            "\n\n",
        ),
        (
            18,
            1,
            "Extra empty line detected at class body beginning.",
            97,
            98,
            "",
        ),
        (
            24,
            1,
            "Extra empty line detected at class body end.",
            122,
            123,
            "",
        ),
        (
            28,
            1,
            "Empty line missing at class body beginning.",
            135,
            136,
            "\n\n",
        ),
        (
            31,
            1,
            "Empty line missing at class body end.",
            174,
            175,
            "\n\n",
        ),
        (
            34,
            1,
            "Empty line missing at class body beginning.",
            187,
            188,
            "\n\n",
        ),
        (
            38,
            1,
            "Empty line missing at class body end.",
            225,
            226,
            "\n\n",
        ),
        (
            41,
            1,
            "Empty line missing at class body beginning.",
            238,
            239,
            "\n\n",
        ),
        (
            43,
            1,
            "Empty line missing at class body end.",
            270,
            271,
            "\n\n",
        ),
        (
            46,
            1,
            "Empty line missing at class body beginning.",
            290,
            291,
            "\n\n",
        ),
        (
            47,
            1,
            "Empty line missing at class body end.",
            310,
            311,
            "\n\n",
        ),
        (
            50,
            1,
            "Empty line missing at class body beginning.",
            323,
            324,
            "\n\n",
        ),
        (
            54,
            1,
            "Empty line missing at class body end.",
            353,
            354,
            "\n\n",
        ),
        (
            57,
            1,
            "Empty line missing at class body beginning.",
            372,
            373,
            "\n\n",
        ),
        (
            58,
            1,
            "Empty line missing at class body end.",
            376,
            377,
            "\n\n",
        ),
        (
            61,
            1,
            "Empty line missing at class body beginning.",
            389,
            390,
            "\n\n",
        ),
        (
            63,
            1,
            "Empty line missing at class body end.",
            419,
            420,
            "\n\n",
        ),
        (
            70,
            1,
            "Empty line missing at class body end.",
            462,
            463,
            "\n\n",
        ),
    ];
    assert_eq!(
        run(CLASSES, Style::EmptyLinesExceptNamespace),
        rows(&expected)
    );
}

#[test]
fn class_body_beginning_only() {
    let expected = [
        (
            2,
            1,
            "Empty line missing at class body beginning.",
            7,
            8,
            "\n\n",
        ),
        (
            8,
            1,
            "Extra empty line detected at class body end.",
            48,
            49,
            "",
        ),
        (
            12,
            1,
            "Empty line missing at class body beginning.",
            61,
            62,
            "\n\n",
        ),
        (
            13,
            1,
            "Empty line missing at class body beginning.",
            71,
            72,
            "\n\n",
        ),
        (
            22,
            1,
            "Extra empty line detected at class body end.",
            115,
            116,
            "",
        ),
        (
            24,
            1,
            "Extra empty line detected at class body end.",
            122,
            123,
            "",
        ),
        (
            28,
            1,
            "Empty line missing at class body beginning.",
            135,
            136,
            "\n\n",
        ),
        (
            34,
            1,
            "Empty line missing at class body beginning.",
            187,
            188,
            "\n\n",
        ),
        (
            41,
            1,
            "Empty line missing at class body beginning.",
            238,
            239,
            "\n\n",
        ),
        (
            46,
            1,
            "Empty line missing at class body beginning.",
            290,
            291,
            "\n\n",
        ),
        (
            50,
            1,
            "Empty line missing at class body beginning.",
            323,
            324,
            "\n\n",
        ),
        (
            57,
            1,
            "Empty line missing at class body beginning.",
            372,
            373,
            "\n\n",
        ),
        (
            61,
            1,
            "Empty line missing at class body beginning.",
            389,
            390,
            "\n\n",
        ),
    ];
    assert_eq!(run(CLASSES, Style::BeginningOnly), rows(&expected));
}

#[test]
fn class_body_ending_only() {
    let expected = [
        (
            3,
            1,
            "Empty line missing at class body end.",
            20,
            21,
            "\n\n",
        ),
        (
            6,
            1,
            "Extra empty line detected at class body beginning.",
            34,
            35,
            "",
        ),
        (
            14,
            1,
            "Empty line missing at class body end.",
            77,
            78,
            "\n\n",
        ),
        (
            15,
            1,
            "Empty line missing at class body end.",
            83,
            84,
            "\n\n",
        ),
        (
            18,
            1,
            "Extra empty line detected at class body beginning.",
            97,
            98,
            "",
        ),
        (
            20,
            1,
            "Extra empty line detected at class body beginning.",
            108,
            109,
            "",
        ),
        (
            31,
            1,
            "Empty line missing at class body end.",
            174,
            175,
            "\n\n",
        ),
        (
            38,
            1,
            "Empty line missing at class body end.",
            225,
            226,
            "\n\n",
        ),
        (
            43,
            1,
            "Empty line missing at class body end.",
            270,
            271,
            "\n\n",
        ),
        (
            47,
            1,
            "Empty line missing at class body end.",
            310,
            311,
            "\n\n",
        ),
        (
            54,
            1,
            "Empty line missing at class body end.",
            353,
            354,
            "\n\n",
        ),
        (
            58,
            1,
            "Empty line missing at class body end.",
            376,
            377,
            "\n\n",
        ),
        (
            63,
            1,
            "Empty line missing at class body end.",
            419,
            420,
            "\n\n",
        ),
        (
            66,
            1,
            "Extra empty line detected at class body beginning.",
            433,
            434,
            "",
        ),
        (
            70,
            1,
            "Empty line missing at class body end.",
            462,
            463,
            "\n\n",
        ),
    ];
    assert_eq!(run(CLASSES, Style::EndingOnly), rows(&expected));
}

#[test]
fn class_body_empty_lines() {
    let expected = [
        (
            2,
            1,
            "Empty line missing at class body beginning.",
            7,
            8,
            "\n\n",
        ),
        (
            3,
            1,
            "Empty line missing at class body end.",
            20,
            21,
            "\n\n",
        ),
        (
            12,
            1,
            "Empty line missing at class body beginning.",
            61,
            62,
            "\n\n",
        ),
        (
            13,
            1,
            "Empty line missing at class body beginning.",
            71,
            72,
            "\n\n",
        ),
        (
            14,
            1,
            "Empty line missing at class body end.",
            77,
            78,
            "\n\n",
        ),
        (
            15,
            1,
            "Empty line missing at class body end.",
            83,
            84,
            "\n\n",
        ),
        (
            28,
            1,
            "Empty line missing at class body beginning.",
            135,
            136,
            "\n\n",
        ),
        (
            31,
            1,
            "Empty line missing at class body end.",
            174,
            175,
            "\n\n",
        ),
        (
            34,
            1,
            "Empty line missing at class body beginning.",
            187,
            188,
            "\n\n",
        ),
        (
            38,
            1,
            "Empty line missing at class body end.",
            225,
            226,
            "\n\n",
        ),
        (
            41,
            1,
            "Empty line missing at class body beginning.",
            238,
            239,
            "\n\n",
        ),
        (
            43,
            1,
            "Empty line missing at class body end.",
            270,
            271,
            "\n\n",
        ),
        (
            46,
            1,
            "Empty line missing at class body beginning.",
            290,
            291,
            "\n\n",
        ),
        (
            47,
            1,
            "Empty line missing at class body end.",
            310,
            311,
            "\n\n",
        ),
        (
            50,
            1,
            "Empty line missing at class body beginning.",
            323,
            324,
            "\n\n",
        ),
        (
            54,
            1,
            "Empty line missing at class body end.",
            353,
            354,
            "\n\n",
        ),
        (
            57,
            1,
            "Empty line missing at class body beginning.",
            372,
            373,
            "\n\n",
        ),
        (
            58,
            1,
            "Empty line missing at class body end.",
            376,
            377,
            "\n\n",
        ),
        (
            61,
            1,
            "Empty line missing at class body beginning.",
            389,
            390,
            "\n\n",
        ),
        (
            63,
            1,
            "Empty line missing at class body end.",
            419,
            420,
            "\n\n",
        ),
        (
            70,
            1,
            "Empty line missing at class body end.",
            462,
            463,
            "\n\n",
        ),
    ];
    assert_eq!(run(CLASSES, Style::EmptyLines), rows(&expected));
}

#[test]
fn class_body_no_empty_lines() {
    let expected = [
        (
            6,
            1,
            "Extra empty line detected at class body beginning.",
            34,
            35,
            "",
        ),
        (
            8,
            1,
            "Extra empty line detected at class body end.",
            48,
            49,
            "",
        ),
        (
            18,
            1,
            "Extra empty line detected at class body beginning.",
            97,
            98,
            "",
        ),
        (
            20,
            1,
            "Extra empty line detected at class body beginning.",
            108,
            109,
            "",
        ),
        (
            22,
            1,
            "Extra empty line detected at class body end.",
            115,
            116,
            "",
        ),
        (
            24,
            1,
            "Extra empty line detected at class body end.",
            122,
            123,
            "",
        ),
        (
            66,
            1,
            "Extra empty line detected at class body beginning.",
            433,
            434,
            "",
        ),
    ];
    assert_eq!(run(CLASSES, Style::NoEmptyLines), rows(&expected));
}

#[test]
fn styles_parse() {
    assert_eq!(Style::parse("no_empty_lines"), Some(Style::NoEmptyLines));
    assert_eq!(Style::parse("empty_lines"), Some(Style::EmptyLines));
    assert_eq!(
        Style::parse("empty_lines_except_namespace"),
        Some(Style::EmptyLinesExceptNamespace)
    );
    assert_eq!(
        Style::parse("empty_lines_special"),
        Some(Style::EmptyLinesSpecial)
    );
    assert_eq!(Style::parse("beginning_only"), Some(Style::BeginningOnly));
    assert_eq!(Style::parse("ending_only"), Some(Style::EndingOnly));
    assert_eq!(Style::parse("other"), None);
}

#[test]
fn comment_lines() {
    assert!(comment_line(b"# c"));
    assert!(comment_line(b"  \t# c"));
    assert!(comment_line(b"\r# c"));
    assert!(!comment_line(b""));
    assert!(!comment_line(b"x # c"));
}

#[test]
fn line_chars_span_one_buffer_character() {
    let file = |s: &[u8]| SourceFile::from_bytes(PathBuf::from("t.rb"), s.to_vec());
    assert_eq!(line_char(&file(b"a\n\nb\n"), 2), (2, 3));
    assert_eq!(line_char(&file(b"a\r\n\r\nb\r\n"), 2), (3, 5));
    // `\r\r\n`: the line is empty in `source_lines`; its first character is
    // the lone CR.
    assert_eq!(line_char(&file(b"a\n\r\r\nb\n"), 2), (2, 3));
    assert_eq!(line_char(&file("a\né\n".as_bytes()), 2), (2, 4));
    assert_eq!(
        line_char(&file(b"# encoding: iso-8859-1\n\xe9\n"), 2),
        (23, 24)
    );
}

#[test]
fn empty_lines_correction_replaces_the_preceding_line_break() {
    let file = |s: &[u8]| SourceFile::from_bytes(PathBuf::from("t.rb"), s.to_vec());
    let e = empty_line_correction(&file(b"a\r\nb\r\n"), Style::EmptyLines, 3, 4).unwrap();
    assert_eq!((e.begin, e.end, e.replacement), (1, 3, b"\n\n".to_vec()));
    let e = empty_line_correction(&file(b"a\nb\n"), Style::EmptyLines, 2, 3).unwrap();
    assert_eq!((e.begin, e.end, e.replacement), (1, 2, b"\n\n".to_vec()));
    let e = empty_line_correction(&file(b"a\n\nb\n"), Style::NoEmptyLines, 2, 3).unwrap();
    assert_eq!((e.begin, e.end, e.replacement), (2, 3, vec![]));
}

#[test]
fn handler_bodies_span_parser_rescue_and_ensure() {
    // (source, body first line, body last line), Parser's `rescue`/`ensure`
    // expression lines.
    let cases: &[(&str, usize, usize)] = &[
        ("foo do\n  a\nrescue\n  b\nend\n", 2, 4),
        ("foo do\nrescue\nend\n", 2, 2),
        ("foo do\n  a\nrescue A,\n  B\nend\n", 2, 4),
        ("foo do\n  a\nrescue => e\nend\n", 2, 3),
        ("foo do\n  a\nrescue\nelse\nend\n", 2, 4),
        ("foo do\n  a\nrescue\nelse\n  c\nend\n", 2, 5),
        ("foo do\n  a\nensure end\n", 2, 3),
        ("foo do\nensure\n  b\nend\n", 2, 3),
        ("foo do\n  a\nrescue\n  b\nensure\nend\n", 2, 5),
        (
            "foo do\n  x = <<~T\n    t\n  T\nrescue\n  y(<<~U)\n    u\n  U\nend\n",
            2,
            6,
        ),
    ];
    for &(src, first, last) in cases {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&file.raw);
        let root = parse.node();
        let call = root
            .as_program_node()
            .unwrap()
            .statements()
            .body()
            .iter()
            .next()
            .unwrap();
        let block = call.as_call_node().unwrap().block().unwrap();
        let body = Body::from_prism(&file, block.as_block_node().unwrap().body()).unwrap();
        assert_eq!((body.first_line, body.last_line), (first, last), "{src:?}");
        assert!(matches!(body.shape, Shape::Handler));
    }
}

/// `access_modifier_send?` matches a bare `private`/`protected`/`public`
/// only: an argument or a block pass is a third child of the `send`.
#[test]
fn access_modifiers_with_arguments_are_not_access_modifier_sends() {
    let src = "class A\n  private def a; end\nend\n\nclass B\n  x\n  private :y\nend\n\nclass C\n  x\n  private &b\nend\n\nclass D\n  private\nend\n";
    let expected = &[
        (
            3,
            1,
            "Empty line missing at class body end.",
            28,
            29,
            "\n\n",
        ),
        (
            8,
            1,
            "Empty line missing at class body end.",
            58,
            59,
            "\n\n",
        ),
        (
            13,
            1,
            "Empty line missing at class body end.",
            88,
            89,
            "\n\n",
        ),
        (
            16,
            1,
            "Empty line missing at class body beginning.",
            101,
            102,
            "\n\n",
        ),
        (
            17,
            1,
            "Empty line missing at class body end.",
            111,
            112,
            "\n\n",
        ),
    ];
    assert_eq!(run(src, Style::EmptyLinesSpecial), rows(expected));
}
