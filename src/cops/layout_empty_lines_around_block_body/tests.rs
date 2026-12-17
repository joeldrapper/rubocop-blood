//! Expectations are upstream RuboCop 1.92.3's `--format json` output
//! (positions in characters, as upstream reports them).

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length, message, edit begin, edit end,
/// replacement), edits in character offsets.
type Row = (usize, usize, usize, String, usize, usize, String);

fn run(src: &[u8], style: &str) -> Vec<Row> {
    let (rows, errors) = run_full(src, style);
    assert_eq!(errors, vec![]);
    rows
}

/// Offenses and the cop errors' (line, column).
fn run_full(src: &[u8], style: &str) -> (Vec<Row>, Vec<(u64, u64)>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-elab-{}-{}",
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
    let cop = EmptyLinesAroundBlockBody
        .configure(&cop_config, &config)
        .unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.to_vec());
    let parse = ruby_prism::parse(&source.raw);
    let file = super::super::FileContext::new(&path, &source, &parse, &config);
    let mut offenses = cop.investigate(&file);
    offenses.sort_by_key(|o| o.begin);
    let _ = std::fs::remove_dir_all(&dir);
    let errors = file
        .errors
        .borrow()
        .iter()
        .map(|e| {
            assert_eq!(e.cop, COP_NAME);
            assert_eq!(e.class, "NoMethodError");
            (e.line.unwrap(), e.column.unwrap())
        })
        .collect();
    let idx = source.line_index();
    let rows = offenses
        .iter()
        .map(|o| {
            let (l, c) = idx.line_col(o.begin);
            assert!(o.correctable);
            assert_eq!(o.edits.len(), 1);
            let e = &o.edits[0];
            (
                l,
                c + 1,
                idx.char_len(o.begin, o.end),
                o.message.clone(),
                idx.char_offset(e.begin),
                idx.char_offset(e.end),
                e.replacement_str().into_owned(),
            )
        })
        .collect();
    (rows, errors)
}

fn rows(expected: &[(usize, usize, usize, &str, usize, usize, &str)]) -> Vec<Row> {
    expected
        .iter()
        .map(|&(l, c, n, m, b, e, r)| (l, c, n, m.to_string(), b, e, r.to_string()))
        .collect()
}

const BASIC: &[u8] = b"foo do |x|\n\n  x\n\nend\n\nfoo {\n\n  bar\n\n}\n\nfoo { |a|\n\n}\n\nfoo do\n\nend\n\nfoo do\nend\n\nfoo { 1 }\n\nfoo { |x| x }\n";

#[test]
fn basic_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            2,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            11,
            12,
            "",
        ),
        (
            4,
            1,
            1,
            "Extra empty line detected at block body end.",
            16,
            17,
            "",
        ),
        (
            8,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            28,
            29,
            "",
        ),
        (
            10,
            1,
            1,
            "Extra empty line detected at block body end.",
            35,
            36,
            "",
        ),
        (
            14,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            49,
            50,
            "",
        ),
        (
            18,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            60,
            61,
            "",
        ),
    ];
    assert_eq!(run(BASIC, "no_empty_lines"), rows(expected));
}

#[test]
fn basic_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[];
    assert_eq!(run(BASIC, "empty_lines"), rows(expected));
}

const NUMIT: &[u8] =
    b"foo do\n\n  _1\n\nend\n\nfoo do\n\n  it\n\nend\n\nfoo { _1 +\n\n  2\n}\n\nbar { it\n\n}\n";

#[test]
fn numit_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            2,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            7,
            8,
            "",
        ),
        (
            4,
            1,
            1,
            "Extra empty line detected at block body end.",
            13,
            14,
            "",
        ),
        (
            8,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            26,
            27,
            "",
        ),
        (
            10,
            1,
            1,
            "Extra empty line detected at block body end.",
            32,
            33,
            "",
        ),
        (
            14,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            49,
            50,
            "",
        ),
        (
            19,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            66,
            67,
            "",
        ),
    ];
    assert_eq!(run(NUMIT, "no_empty_lines"), rows(expected));
}

#[test]
fn numit_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[(
        16,
        1,
        1,
        "Empty line missing at block body end.",
        53,
        54,
        "\n\n",
    )];
    assert_eq!(run(NUMIT, "empty_lines"), rows(expected));
}

const COMMENTS: &[u8] = b"foo do\n\n  # leading comment\n  x\n  # trailing comment\n\nend\n\nfoo do\n  # c1\n\n  x\n\n  # c2\nend\n\nfoo do # trailing on do\n\n  x\nend # trailing on end\n";

#[test]
fn comments_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            2,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            7,
            8,
            "",
        ),
        (
            6,
            1,
            1,
            "Extra empty line detected at block body end.",
            53,
            54,
            "",
        ),
        (
            18,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            115,
            116,
            "",
        ),
    ];
    assert_eq!(run(COMMENTS, "no_empty_lines"), rows(expected));
}

#[test]
fn comments_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            10,
            1,
            1,
            "Empty line missing at block body beginning.",
            65,
            66,
            "\n\n",
        ),
        (
            15,
            1,
            1,
            "Empty line missing at block body end.",
            85,
            86,
            "\n\n",
        ),
        (
            20,
            1,
            1,
            "Empty line missing at block body end.",
            119,
            120,
            "\n\n",
        ),
    ];
    assert_eq!(run(COMMENTS, "empty_lines"), rows(expected));
}

const HEREDOC: &[u8] = b"foo do\n\n  x = <<~TEXT\n    a\n\n  TEXT\n\nend\n\nfoo do\n  y(<<~A, <<~B)\n    one\n  A\n    two\n\n  B\nend\n\nbar { <<~X }\n\n  body\nX\n";

#[test]
fn heredoc_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            2,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            7,
            8,
            "",
        ),
        (
            7,
            1,
            1,
            "Extra empty line detected at block body end.",
            36,
            37,
            "",
        ),
    ];
    assert_eq!(run(HEREDOC, "no_empty_lines"), rows(expected));
}

#[test]
fn heredoc_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            11,
            1,
            1,
            "Empty line missing at block body beginning.",
            48,
            49,
            "\n\n",
        ),
        (
            17,
            1,
            1,
            "Empty line missing at block body end.",
            89,
            90,
            "\n\n",
        ),
    ];
    assert_eq!(run(HEREDOC, "empty_lines"), rows(expected));
}

const CRLF: &[u8] =
    b"foo do |x|\r\n\r\n  x\r\n\r\nend\r\n\r\nfoo {\r\n\r\n}\r\n\r\na do\r\r\n\r\r\n  b\r\nend\r\n";

#[test]
fn crlf_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            2,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            11,
            12,
            "",
        ),
        (
            4,
            1,
            1,
            "Extra empty line detected at block body end.",
            16,
            17,
            "",
        ),
        (
            8,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            28,
            29,
            "",
        ),
        (
            12,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            38,
            39,
            "",
        ),
    ];
    assert_eq!(run(CRLF, "no_empty_lines"), rows(expected));
}

#[test]
fn crlf_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[(
        14,
        1,
        1,
        "Empty line missing at block body end.",
        43,
        44,
        "\n\n",
    )];
    assert_eq!(run(CRLF, "empty_lines"), rows(expected));
}

const EDGE: &[u8] = b"foo do\n  a\n  .bar\nend\n\nfoo {\n  a\n  .b }\n\nfoo {\n  a\n  &.b }\n\nfoo do\n  x\nend\n.bar\n\nfoo do x\nend\n\nfoo do\n  x end\n\nfoo do |a| b\n  c\nend\n\nfoo do |a,\n  b| c\n  d\nend\n\nfoo do |a,\nb| end\n\nfoo do\n   \n  x\n  \x09\nend\n\nfoo(\n  a) do\n  b\n  .c\nend\n\nfoo { a\n.b\n}\n";

#[test]
fn edge_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[];
    assert_eq!(run(EDGE, "no_empty_lines"), rows(expected));
}

#[test]
fn edge_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            2,
            1,
            1,
            "Empty line missing at block body beginning.",
            6,
            7,
            "\n\n",
        ),
        (
            4,
            1,
            1,
            "Empty line missing at block body end.",
            17,
            18,
            "\n\n",
        ),
        (
            7,
            1,
            1,
            "Empty line missing at block body beginning.",
            28,
            29,
            "\n\n",
        ),
        (
            11,
            1,
            1,
            "Empty line missing at block body beginning.",
            46,
            47,
            "\n\n",
        ),
        (
            15,
            1,
            1,
            "Empty line missing at block body beginning.",
            66,
            67,
            "\n\n",
        ),
        (
            16,
            1,
            1,
            "Empty line missing at block body end.",
            70,
            71,
            "\n\n",
        ),
        (
            20,
            1,
            1,
            "Empty line missing at block body end.",
            89,
            90,
            "\n\n",
        ),
        (
            23,
            1,
            1,
            "Empty line missing at block body beginning.",
            101,
            102,
            "\n\n",
        ),
        (
            27,
            1,
            1,
            "Empty line missing at block body end.",
            127,
            128,
            "\n\n",
        ),
        (
            32,
            1,
            1,
            "Empty line missing at block body end.",
            154,
            155,
            "\n\n",
        ),
        (
            38,
            1,
            1,
            "Empty line missing at block body beginning.",
            185,
            186,
            "\n\n",
        ),
        (
            41,
            1,
            1,
            "Empty line missing at block body end.",
            197,
            198,
            "\n\n",
        ),
        (
            45,
            1,
            1,
            "Empty line missing at block body beginning.",
            215,
            216,
            "\n\n",
        ),
        (
            47,
            1,
            1,
            "Empty line missing at block body end.",
            224,
            225,
            "\n\n",
        ),
        (
            51,
            1,
            1,
            "Empty line missing at block body end.",
            240,
            241,
            "\n\n",
        ),
    ];
    assert_eq!(run(EDGE, "empty_lines"), rows(expected));
}

const SHAPES: &[u8] = b"foo do |a,\n        b|\n\n  a\nend\n\nfoo do |a,\n        b|\n  a\nend\n\n->(x) do\n\n  x\n\nend\n\n-> {\n\n  1\n\n}\n\n-> x, y {\n  x\n}\n\nlambda do\n  1\nend\n\nsuper do\n\n  1\nend\n\nsuper(1) {\n\n  2\n}\n\nfoo { ||\n\n  1\n}\n\nfoo { |;x|\n  x\n}\n\nfoo(bar do\n\n  1\nend) do\n\n  2\nend\n\na&.b do\n\n  1\nend\n";

#[test]
fn shapes_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            3,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            22,
            23,
            "",
        ),
        (
            13,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            72,
            73,
            "",
        ),
        (
            15,
            1,
            1,
            "Extra empty line detected at block body end.",
            77,
            78,
            "",
        ),
        (
            19,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            88,
            89,
            "",
        ),
        (
            21,
            1,
            1,
            "Extra empty line detected at block body end.",
            93,
            94,
            "",
        ),
        (
            33,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            142,
            143,
            "",
        ),
        (
            38,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            163,
            164,
            "",
        ),
        (
            43,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            180,
            181,
            "",
        ),
        (
            52,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            217,
            218,
            "",
        ),
        (
            55,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            230,
            231,
            "",
        ),
        (
            60,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            248,
            249,
            "",
        ),
    ];
    assert_eq!(run(SHAPES, "no_empty_lines"), rows(expected));
}

#[test]
fn shapes_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            5,
            1,
            1,
            "Empty line missing at block body end.",
            26,
            27,
            "\n\n",
        ),
        (
            9,
            1,
            1,
            "Empty line missing at block body beginning.",
            53,
            54,
            "\n\n",
        ),
        (
            10,
            1,
            1,
            "Empty line missing at block body end.",
            57,
            58,
            "\n\n",
        ),
        (
            25,
            1,
            1,
            "Empty line missing at block body beginning.",
            106,
            107,
            "\n\n",
        ),
        (
            26,
            1,
            1,
            "Empty line missing at block body end.",
            110,
            111,
            "\n\n",
        ),
        (
            29,
            1,
            1,
            "Empty line missing at block body beginning.",
            123,
            124,
            "\n\n",
        ),
        (
            30,
            1,
            1,
            "Empty line missing at block body end.",
            127,
            128,
            "\n\n",
        ),
        (
            35,
            1,
            1,
            "Empty line missing at block body end.",
            146,
            147,
            "\n\n",
        ),
        (
            40,
            1,
            1,
            "Empty line missing at block body end.",
            167,
            168,
            "\n\n",
        ),
        (
            45,
            1,
            1,
            "Empty line missing at block body end.",
            184,
            185,
            "\n\n",
        ),
        (
            48,
            1,
            1,
            "Empty line missing at block body beginning.",
            198,
            199,
            "\n\n",
        ),
        (
            49,
            1,
            1,
            "Empty line missing at block body end.",
            202,
            203,
            "\n\n",
        ),
        (
            54,
            1,
            1,
            "Empty line missing at block body end.",
            221,
            222,
            "\n\n",
        ),
        (
            57,
            1,
            1,
            "Empty line missing at block body end.",
            234,
            235,
            "\n\n",
        ),
        (
            62,
            1,
            1,
            "Empty line missing at block body end.",
            252,
            253,
            "\n\n",
        ),
    ];
    assert_eq!(run(SHAPES, "empty_lines"), rows(expected));
}

const MB: &[u8] = b"# encoding: utf-8\nfoo do\n\n  \"\xc3\xa9\"\n\nend\n\nfoo do\n\xe3\x81\x93\xe3\x82\x93\xe3\x81\xab\xe3\x81\xa1\xe3\x81\xaf\nend\n\nfoo do\n  x\n\xc3\xa9 = 1 end\n\nfoo {\n\n  \"\xc3\xbc\" }\n";

#[test]
fn mb_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            3,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            25,
            26,
            "",
        ),
        (
            5,
            1,
            1,
            "Extra empty line detected at block body end.",
            32,
            33,
            "",
        ),
        (
            17,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            84,
            85,
            "",
        ),
    ];
    assert_eq!(run(MB, "no_empty_lines"), rows(expected));
}

#[test]
fn mb_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            9,
            1,
            1,
            "Empty line missing at block body beginning.",
            44,
            45,
            "\n\n",
        ),
        (
            10,
            1,
            1,
            "Empty line missing at block body end.",
            50,
            51,
            "\n\n",
        ),
        (
            13,
            1,
            1,
            "Empty line missing at block body beginning.",
            62,
            63,
            "\n\n",
        ),
    ];
    assert_eq!(run(MB, "empty_lines"), rows(expected));
}

const RESCUE: &[u8] = b"foo do\n  a\nrescue\n  b\nend\n\nfoo do\n\n  a\nrescue => e\n  b\n\nend\n\nfoo do\nrescue\nend\n\nfoo do\n  a\nensure\n  b\nend\n\nfoo do\n  a\nensure end\n\nfoo do a\nrescue E then end\n\nfoo do\n  a\nrescue\nelse\n  c\nend\n\nfoo do\n  a\nrescue\nelse\nend\n\nfoo do\n  a\nrescue A,\n  B\nend\n\nfoo do\n  a\nrescue => e\nend\n\nfoo do\nensure\nend\n";

#[test]
fn rescue_no_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            8,
            1,
            1,
            "Extra empty line detected at block body beginning.",
            34,
            35,
            "",
        ),
        (
            12,
            1,
            1,
            "Extra empty line detected at block body end.",
            55,
            56,
            "",
        ),
    ];
    assert_eq!(run(RESCUE, "no_empty_lines"), rows(expected));
}

#[test]
fn rescue_empty_lines() {
    let expected: &[(usize, usize, usize, &str, usize, usize, &str)] = &[
        (
            2,
            1,
            1,
            "Empty line missing at block body beginning.",
            6,
            7,
            "\n\n",
        ),
        (
            5,
            1,
            1,
            "Empty line missing at block body end.",
            21,
            22,
            "\n\n",
        ),
        (
            16,
            1,
            1,
            "Empty line missing at block body beginning.",
            67,
            68,
            "\n\n",
        ),
        (
            17,
            1,
            1,
            "Empty line missing at block body end.",
            74,
            75,
            "\n\n",
        ),
        (
            20,
            1,
            1,
            "Empty line missing at block body beginning.",
            86,
            87,
            "\n\n",
        ),
        (
            23,
            1,
            1,
            "Empty line missing at block body end.",
            101,
            102,
            "\n\n",
        ),
        (
            26,
            1,
            1,
            "Empty line missing at block body beginning.",
            113,
            114,
            "\n\n",
        ),
        (
            33,
            1,
            1,
            "Empty line missing at block body beginning.",
            164,
            165,
            "\n\n",
        ),
        (
            37,
            1,
            1,
            "Empty line missing at block body end.",
            184,
            185,
            "\n\n",
        ),
        (
            40,
            1,
            1,
            "Empty line missing at block body beginning.",
            196,
            197,
            "\n\n",
        ),
        (
            43,
            1,
            1,
            "Empty line missing at block body end.",
            212,
            213,
            "\n\n",
        ),
        (
            46,
            1,
            1,
            "Empty line missing at block body beginning.",
            224,
            225,
            "\n\n",
        ),
        (
            49,
            1,
            1,
            "Empty line missing at block body end.",
            242,
            243,
            "\n\n",
        ),
        (
            52,
            1,
            1,
            "Empty line missing at block body beginning.",
            254,
            255,
            "\n\n",
        ),
        (
            54,
            1,
            1,
            "Empty line missing at block body end.",
            270,
            271,
            "\n\n",
        ),
        (
            57,
            1,
            1,
            "Empty line missing at block body beginning.",
            282,
            283,
            "\n\n",
        ),
        (
            58,
            1,
            1,
            "Empty line missing at block body end.",
            289,
            290,
            "\n\n",
        ),
    ];
    assert_eq!(run(RESCUE, "empty_lines"), rows(expected));
}

/// A heredoc opened on the last line of code whose body holds `__END__`
/// cuts `processed_source.lines` there: a block further down reads `nil`
/// and raises at the Parser block's start, keeping the offense its
/// beginning check added before.
#[test]
fn lines_cut_at_heredoc_data_marker() {
    let src = b"x = <<~E\n  #{foo do\n\n  y = <<~F\n__END__\nF\n\n  end}\nE\n";
    let expected = &[(
        3,
        1,
        1,
        "Extra empty line detected at block body beginning.",
        20,
        21,
        "",
    )];
    assert_eq!(
        run_full(src, "no_empty_lines"),
        (rows(expected), vec![(2, 4)])
    );
    let src = b"x = <<~E\n__END__\n#{-> do\n\ny\nend}\nE\n";
    assert_eq!(run_full(src, "empty_lines"), (vec![], vec![(3, 2)]));
    let src = b"x = <<~E\n__END__\n#{a.b(1) do |x|\n\ny\nend}\nE\n";
    assert_eq!(run_full(src, "no_empty_lines"), (vec![], vec![(3, 2)]));
}
