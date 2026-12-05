//! Expectations are upstream RuboCop 1.92.3's `--format json` output
//! (positions in characters, as upstream reports them), one string per
//! offense: `line:column/length [edit begin, edit end) replacement message`.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

fn run(src: &str, style: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-elamb-{}-{}",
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
    let cop = EmptyLinesAroundModuleBody
        .configure(&cop_config, &config)
        .unwrap();
    let path = dir.join("t.rb");
    let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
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
            format!(
                "{}:{}/{} [{}, {}) {:?} {}",
                l,
                c + 1,
                idx.char_len(o.begin, o.end),
                idx.char_offset(e.begin),
                idx.char_offset(e.end),
                e.replacement_str(),
                o.message
            )
        })
        .collect()
}

const BASIC: &str = "module Foo\n\n  def bar\n  end\n\nend\n\nmodule Baz\n  def qux; end\nend\n\nmodule Empty\nend\n\nmodule Empty2\n\nend\n\nmodule Empty3\n\n\nend\n\nmodule One; end\n\nmodule Two; def x; end; end\n\nmodule A\n  module B\n\n    x\n\n  end\nend\n\nmodule Ns\n\n  class C\n  end\n\nend\n\nmodule Ns2\n\n  class C; end\n  module D; end\n\nend\n";

#[test]
fn basic_no_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [11, 12) \"\" Extra empty line detected at module body beginning.",
        "5:1/1 [28, 29) \"\" Extra empty line detected at module body end.",
        "16:1/1 [97, 98) \"\" Extra empty line detected at module body beginning.",
        "20:1/1 [117, 118) \"\" Extra empty line detected at module body beginning.",
        "21:1/1 [118, 119) \"\" Extra empty line detected at module body end.",
        "30:1/1 [190, 191) \"\" Extra empty line detected at module body beginning.",
        "32:1/1 [197, 198) \"\" Extra empty line detected at module body end.",
        "37:1/1 [219, 220) \"\" Extra empty line detected at module body beginning.",
        "40:1/1 [236, 237) \"\" Extra empty line detected at module body end.",
        "44:1/1 [253, 254) \"\" Extra empty line detected at module body beginning.",
        "47:1/1 [285, 286) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(BASIC, "no_empty_lines"), expected);
}

#[test]
fn basic_empty_lines() {
    let expected: &[&str] = &[
        "9:1/1 [44, 45) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [59, 60) \"\\n\\n\" Empty line missing at module body end.",
        "29:1/1 [178, 179) \"\\n\\n\" Empty line missing at module body beginning.",
        "34:1/1 [203, 204) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(BASIC, "empty_lines"), expected);
}

#[test]
fn basic_empty_lines_except_namespace() {
    let expected: &[&str] = &[
        "9:1/1 [44, 45) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [59, 60) \"\\n\\n\" Empty line missing at module body end.",
        "37:1/1 [219, 220) \"\" Extra empty line detected at module body beginning.",
        "40:1/1 [236, 237) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(BASIC, "empty_lines_except_namespace"), expected);
}

#[test]
fn basic_empty_lines_special() {
    let expected: &[&str] = &[
        "9:1/1 [44, 45) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [59, 60) \"\\n\\n\" Empty line missing at module body end.",
        "30:1/1 [190, 191) \"\" Extra empty line detected at module body beginning.",
        "37:1/1 [219, 220) \"\" Extra empty line detected at module body beginning.",
        "40:1/1 [236, 237) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(BASIC, "empty_lines_special"), expected);
}

const COMMENTS: &str = "module Foo\n  # leading comment\n\n  def bar\n  end\n  # trailing comment\nend\n\nmodule Foo2\n\n  # leading comment\n  def bar\n  end\n\n  # trailing\n\nend\n\nmodule Foo3 # c\n  x\nend # c\n\nmodule Foo4\n  # only a comment\nend\n\nmodule Foo5\n\n  # only a comment\n\nend\n";

#[test]
fn comments_no_empty_lines() {
    let expected: &[&str] = &[
        "10:1/1 [86, 87) \"\" Extra empty line detected at module body beginning.",
        "16:1/1 [137, 138) \"\" Extra empty line detected at module body end.",
        "28:1/1 [220, 221) \"\" Extra empty line detected at module body beginning.",
        "30:1/1 [240, 241) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(COMMENTS, "no_empty_lines"), expected);
}

#[test]
fn comments_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [10, 11) \"\\n\\n\" Empty line missing at module body beginning.",
        "7:1/1 [68, 69) \"\\n\\n\" Empty line missing at module body end.",
        "20:1/1 [158, 159) \"\\n\\n\" Empty line missing at module body beginning.",
        "21:1/1 [162, 163) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(COMMENTS, "empty_lines"), expected);
}

#[test]
fn comments_empty_lines_except_namespace() {
    let expected: &[&str] = &[
        "2:1/1 [10, 11) \"\\n\\n\" Empty line missing at module body beginning.",
        "7:1/1 [68, 69) \"\\n\\n\" Empty line missing at module body end.",
        "20:1/1 [158, 159) \"\\n\\n\" Empty line missing at module body beginning.",
        "21:1/1 [162, 163) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(COMMENTS, "empty_lines_except_namespace"), expected);
}

#[test]
fn comments_empty_lines_special() {
    let expected: &[&str] = &[
        "2:1/1 [10, 11) \"\\n\\n\" Empty line missing at module body beginning.",
        "7:1/1 [68, 69) \"\\n\\n\" Empty line missing at module body end.",
        "21:1/1 [162, 163) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(COMMENTS, "empty_lines_special"), expected);
}

const CRLF: &str = "module Foo\r\n\r\n  def bar\r\n  end\r\n\r\nend\r\n\r\nmodule Baz\r\n  x\r\nend\r\n\r\nmodule E\r\n\r\nend\r\n\r\nmodule Ns\r\n  class C\r\n  end\r\nend\r\n\r\nmodule W\r\r\n\r\r\n  y\r\nend\r\n";

#[test]
fn crlf_no_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [11, 12) \"\" Extra empty line detected at module body beginning.",
        "5:1/1 [28, 29) \"\" Extra empty line detected at module body end.",
        "13:1/1 [63, 64) \"\" Extra empty line detected at module body beginning.",
        "22:1/1 [110, 111) \"\" Extra empty line detected at module body beginning.",
    ];
    assert_eq!(run(CRLF, "no_empty_lines"), expected);
}

#[test]
fn crlf_empty_lines() {
    let expected: &[&str] = &[
        "9:1/1 [44, 45) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [48, 49) \"\\n\\n\" Empty line missing at module body end.",
        "17:1/1 [78, 79) \"\\n\\n\" Empty line missing at module body beginning.",
        "19:1/1 [94, 95) \"\\n\\n\" Empty line missing at module body end.",
        "24:1/1 [115, 116) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(CRLF, "empty_lines"), expected);
}

#[test]
fn crlf_empty_lines_except_namespace() {
    let expected: &[&str] = &[
        "9:1/1 [44, 45) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [48, 49) \"\\n\\n\" Empty line missing at module body end.",
        "24:1/1 [115, 116) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(CRLF, "empty_lines_except_namespace"), expected);
}

#[test]
fn crlf_empty_lines_special() {
    let expected: &[&str] = &[
        "10:1/1 [48, 49) \"\\n\\n\" Empty line missing at module body end.",
        "22:1/1 [110, 111) \"\" Extra empty line detected at module body beginning.",
        "24:1/1 [115, 116) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(CRLF, "empty_lines_special"), expected);
}

const MB: &str = "module Unicode # ünïcödé\n\n  # ñ comment ✓\n  def café; \"日本語\"; end\n\nend\n\nmodule Zh # Ж\n  ж = \"ü\"\nend\n\nmodule Ns\n  module N # Ñ\n    x = \"😀\"\n  end\nend\n\nmodule Wide\n  \"日本\"\n\nend\n";

#[test]
fn mb_no_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [25, 26) \"\" Extra empty line detected at module body beginning.",
        "5:1/1 [65, 66) \"\" Extra empty line detected at module body end.",
        "20:1/1 [167, 168) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(MB, "no_empty_lines"), expected);
}

#[test]
fn mb_empty_lines() {
    let expected: &[&str] = &[
        "9:1/1 [84, 85) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [94, 95) \"\\n\\n\" Empty line missing at module body end.",
        "13:1/1 [109, 110) \"\\n\\n\" Empty line missing at module body beginning.",
        "14:1/1 [124, 125) \"\\n\\n\" Empty line missing at module body beginning.",
        "15:1/1 [136, 137) \"\\n\\n\" Empty line missing at module body end.",
        "16:1/1 [142, 143) \"\\n\\n\" Empty line missing at module body end.",
        "19:1/1 [159, 160) \"\\n\\n\" Empty line missing at module body beginning.",
    ];
    assert_eq!(run(MB, "empty_lines"), expected);
}

#[test]
fn mb_empty_lines_except_namespace() {
    let expected: &[&str] = &[
        "9:1/1 [84, 85) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [94, 95) \"\\n\\n\" Empty line missing at module body end.",
        "14:1/1 [124, 125) \"\\n\\n\" Empty line missing at module body beginning.",
        "15:1/1 [136, 137) \"\\n\\n\" Empty line missing at module body end.",
        "19:1/1 [159, 160) \"\\n\\n\" Empty line missing at module body beginning.",
    ];
    assert_eq!(run(MB, "empty_lines_except_namespace"), expected);
}

#[test]
fn mb_empty_lines_special() {
    let expected: &[&str] = &[
        "10:1/1 [94, 95) \"\\n\\n\" Empty line missing at module body end.",
        "15:1/1 [136, 137) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(MB, "empty_lines_special"), expected);
}

const SPECIAL: &str = "module Foo\n\n  x\nrescue\n  y\n\nend\n\nmodule Bar\n  x\nensure\n  z\nend\n\nmodule Baz\nrescue => e\nend\n\nmodule Qux\n\n  private\n\n  def x; end\n\nend\n\nmodule Q2\n  include Foo\n  def x; end\nend\n\nmodule Q3\n  include Foo\n\n  def x; end\nend\n\nmodule Q4\n  private def x; end\nend\n\nmodule Q5\n  def x; end\n  y\nend\n\nmodule Q6\n  extend self\n  # comment\n  def x; end\nend\n\nmodule Q7\n  a; def x; end\nend\n\nmodule Q8\n  protected if foo\n  def x; end\nend\n\nmodule Q9\n  x\n  public unless foo\nend\n\nmodule Q10\n  (def x; end)\nend\n\nmodule Q11\n  ()\nend\n\nmodule Q12\n  x\n  class << self\n  end\nend\n\nmodule Q13\n  y\n\n  class Z; end\nend\n\nmodule Q14\n  module A; end\n  def b; end\nend\n";

#[test]
fn special_no_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [11, 12) \"\" Extra empty line detected at module body beginning.",
        "6:1/1 [27, 28) \"\" Extra empty line detected at module body end.",
        "20:1/1 [103, 104) \"\" Extra empty line detected at module body beginning.",
        "24:1/1 [128, 129) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(SPECIAL, "no_empty_lines"), expected);
}

#[test]
fn special_empty_lines() {
    let expected: &[&str] = &[
        "10:1/1 [43, 44) \"\\n\\n\" Empty line missing at module body beginning.",
        "13:1/1 [58, 59) \"\\n\\n\" Empty line missing at module body end.",
        "16:1/1 [74, 75) \"\\n\\n\" Empty line missing at module body beginning.",
        "17:1/1 [86, 87) \"\\n\\n\" Empty line missing at module body end.",
        "28:1/1 [143, 144) \"\\n\\n\" Empty line missing at module body beginning.",
        "30:1/1 [170, 171) \"\\n\\n\" Empty line missing at module body end.",
        "33:1/1 [185, 186) \"\\n\\n\" Empty line missing at module body beginning.",
        "36:1/1 [213, 214) \"\\n\\n\" Empty line missing at module body end.",
        "39:1/1 [228, 229) \"\\n\\n\" Empty line missing at module body beginning.",
        "40:1/1 [249, 250) \"\\n\\n\" Empty line missing at module body end.",
        "43:1/1 [264, 265) \"\\n\\n\" Empty line missing at module body beginning.",
        "45:1/1 [281, 282) \"\\n\\n\" Empty line missing at module body end.",
        "48:1/1 [296, 297) \"\\n\\n\" Empty line missing at module body beginning.",
        "51:1/1 [335, 336) \"\\n\\n\" Empty line missing at module body end.",
        "54:1/1 [350, 351) \"\\n\\n\" Empty line missing at module body beginning.",
        "55:1/1 [366, 367) \"\\n\\n\" Empty line missing at module body end.",
        "58:1/1 [381, 382) \"\\n\\n\" Empty line missing at module body beginning.",
        "60:1/1 [413, 414) \"\\n\\n\" Empty line missing at module body end.",
        "63:1/1 [428, 429) \"\\n\\n\" Empty line missing at module body beginning.",
        "65:1/1 [452, 453) \"\\n\\n\" Empty line missing at module body end.",
        "68:1/1 [468, 469) \"\\n\\n\" Empty line missing at module body beginning.",
        "69:1/1 [483, 484) \"\\n\\n\" Empty line missing at module body end.",
        "72:1/1 [499, 500) \"\\n\\n\" Empty line missing at module body beginning.",
        "73:1/1 [504, 505) \"\\n\\n\" Empty line missing at module body end.",
        "76:1/1 [520, 521) \"\\n\\n\" Empty line missing at module body beginning.",
        "79:1/1 [546, 547) \"\\n\\n\" Empty line missing at module body end.",
        "82:1/1 [562, 563) \"\\n\\n\" Empty line missing at module body beginning.",
        "85:1/1 [582, 583) \"\\n\\n\" Empty line missing at module body end.",
        "88:1/1 [598, 599) \"\\n\\n\" Empty line missing at module body beginning.",
        "90:1/1 [627, 628) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(SPECIAL, "empty_lines"), expected);
}

#[test]
fn special_empty_lines_except_namespace() {
    let expected: &[&str] = &[
        "10:1/1 [43, 44) \"\\n\\n\" Empty line missing at module body beginning.",
        "13:1/1 [58, 59) \"\\n\\n\" Empty line missing at module body end.",
        "16:1/1 [74, 75) \"\\n\\n\" Empty line missing at module body beginning.",
        "17:1/1 [86, 87) \"\\n\\n\" Empty line missing at module body end.",
        "28:1/1 [143, 144) \"\\n\\n\" Empty line missing at module body beginning.",
        "30:1/1 [170, 171) \"\\n\\n\" Empty line missing at module body end.",
        "33:1/1 [185, 186) \"\\n\\n\" Empty line missing at module body beginning.",
        "36:1/1 [213, 214) \"\\n\\n\" Empty line missing at module body end.",
        "39:1/1 [228, 229) \"\\n\\n\" Empty line missing at module body beginning.",
        "40:1/1 [249, 250) \"\\n\\n\" Empty line missing at module body end.",
        "43:1/1 [264, 265) \"\\n\\n\" Empty line missing at module body beginning.",
        "45:1/1 [281, 282) \"\\n\\n\" Empty line missing at module body end.",
        "48:1/1 [296, 297) \"\\n\\n\" Empty line missing at module body beginning.",
        "51:1/1 [335, 336) \"\\n\\n\" Empty line missing at module body end.",
        "54:1/1 [350, 351) \"\\n\\n\" Empty line missing at module body beginning.",
        "55:1/1 [366, 367) \"\\n\\n\" Empty line missing at module body end.",
        "58:1/1 [381, 382) \"\\n\\n\" Empty line missing at module body beginning.",
        "60:1/1 [413, 414) \"\\n\\n\" Empty line missing at module body end.",
        "63:1/1 [428, 429) \"\\n\\n\" Empty line missing at module body beginning.",
        "65:1/1 [452, 453) \"\\n\\n\" Empty line missing at module body end.",
        "68:1/1 [468, 469) \"\\n\\n\" Empty line missing at module body beginning.",
        "69:1/1 [483, 484) \"\\n\\n\" Empty line missing at module body end.",
        "72:1/1 [499, 500) \"\\n\\n\" Empty line missing at module body beginning.",
        "73:1/1 [504, 505) \"\\n\\n\" Empty line missing at module body end.",
        "76:1/1 [520, 521) \"\\n\\n\" Empty line missing at module body beginning.",
        "79:1/1 [546, 547) \"\\n\\n\" Empty line missing at module body end.",
        "82:1/1 [562, 563) \"\\n\\n\" Empty line missing at module body beginning.",
        "85:1/1 [582, 583) \"\\n\\n\" Empty line missing at module body end.",
        "88:1/1 [598, 599) \"\\n\\n\" Empty line missing at module body beginning.",
        "90:1/1 [627, 628) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(SPECIAL, "empty_lines_except_namespace"), expected);
}

#[test]
fn special_empty_lines_special() {
    let expected: &[&str] = &[
        "2:1/1 [11, 12) \"\" Extra empty line detected at module body beginning.",
        "13:1/1 [58, 59) \"\\n\\n\" Empty line missing at module body end.",
        "17:1/1 [86, 87) \"\\n\\n\" Empty line missing at module body end.",
        "29:1/1 [157, 158) \"\\n\\n\" Empty line missing before first def definition",
        "30:1/1 [170, 171) \"\\n\\n\" Empty line missing at module body end.",
        "36:1/1 [213, 214) \"\\n\\n\" Empty line missing at module body end.",
        "40:1/1 [249, 250) \"\\n\\n\" Empty line missing at module body end.",
        "43:1/1 [264, 265) \"\\n\\n\" Empty line missing at module body beginning.",
        "45:1/1 [281, 282) \"\\n\\n\" Empty line missing at module body end.",
        "49:1/1 [310, 311) \"\\n\\n\" Empty line missing before first def definition",
        "51:1/1 [335, 336) \"\\n\\n\" Empty line missing at module body end.",
        "55:1/1 [366, 367) \"\\n\\n\" Empty line missing at module body end.",
        "58:1/1 [381, 382) \"\\n\\n\" Empty line missing at module body beginning.",
        "60:1/1 [413, 414) \"\\n\\n\" Empty line missing at module body end.",
        "64:1/1 [432, 433) \"\\n\\n\" Empty line missing before first if definition",
        "65:1/1 [452, 453) \"\\n\\n\" Empty line missing at module body end.",
        "68:1/1 [468, 469) \"\\n\\n\" Empty line missing at module body beginning.",
        "69:1/1 [483, 484) \"\\n\\n\" Empty line missing at module body end.",
        "73:1/1 [504, 505) \"\\n\\n\" Empty line missing at module body end.",
        "79:1/1 [546, 547) \"\\n\\n\" Empty line missing at module body end.",
        "85:1/1 [582, 583) \"\\n\\n\" Empty line missing at module body end.",
        "88:1/1 [598, 599) \"\\n\\n\" Empty line missing at module body beginning.",
        "90:1/1 [627, 628) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(SPECIAL, "empty_lines_special"), expected);
}

const SPECIAL2: &str = "module A1\n  private :foo\nend\n\nmodule A2\n\n  private :foo\n\nend\n\nmodule A3\n  private &b\nend\n\nmodule A4\n  private do\n  end\nend\n\nmodule A5\n  private()\nend\n\nmodule A6\n  x\n  private def y; end\nend\n\nmodule A7\n  x\n  protected :y if foo\nend\n\nmodule A8\n  x\n  public()\nend\n\nmodule A9\n  x\n  # c\n  private\nend\n\nmodule A10\n  x\n  private { }\nend\n\nmodule A11\n  x\n  self.private\nend\n\nmodule A12\n  x\n  def self.y; end\nend\n\nmodule A13\n  def self.y; end\nend\n\nmodule A14\n  x\n  private unless foo\n  y\nend\n\nmodule A15\n  x\n  if foo then private end\nend\n";

#[test]
fn special2_no_empty_lines() {
    let expected: &[&str] = &[
        "6:1/1 [40, 41) \"\" Extra empty line detected at module body beginning.",
        "8:1/1 [56, 57) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(SPECIAL2, "no_empty_lines"), expected);
}

#[test]
fn special2_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [9, 10) \"\\n\\n\" Empty line missing at module body beginning.",
        "3:1/1 [24, 25) \"\\n\\n\" Empty line missing at module body end.",
        "12:1/1 [71, 72) \"\\n\\n\" Empty line missing at module body beginning.",
        "13:1/1 [84, 85) \"\\n\\n\" Empty line missing at module body end.",
        "16:1/1 [99, 100) \"\\n\\n\" Empty line missing at module body beginning.",
        "18:1/1 [118, 119) \"\\n\\n\" Empty line missing at module body end.",
        "21:1/1 [133, 134) \"\\n\\n\" Empty line missing at module body beginning.",
        "22:1/1 [145, 146) \"\\n\\n\" Empty line missing at module body end.",
        "25:1/1 [160, 161) \"\\n\\n\" Empty line missing at module body beginning.",
        "27:1/1 [185, 186) \"\\n\\n\" Empty line missing at module body end.",
        "30:1/1 [200, 201) \"\\n\\n\" Empty line missing at module body beginning.",
        "32:1/1 [226, 227) \"\\n\\n\" Empty line missing at module body end.",
        "35:1/1 [241, 242) \"\\n\\n\" Empty line missing at module body beginning.",
        "37:1/1 [256, 257) \"\\n\\n\" Empty line missing at module body end.",
        "40:1/1 [271, 272) \"\\n\\n\" Empty line missing at module body beginning.",
        "43:1/1 [291, 292) \"\\n\\n\" Empty line missing at module body end.",
        "46:1/1 [307, 308) \"\\n\\n\" Empty line missing at module body beginning.",
        "48:1/1 [325, 326) \"\\n\\n\" Empty line missing at module body end.",
        "51:1/1 [341, 342) \"\\n\\n\" Empty line missing at module body beginning.",
        "53:1/1 [360, 361) \"\\n\\n\" Empty line missing at module body end.",
        "56:1/1 [376, 377) \"\\n\\n\" Empty line missing at module body beginning.",
        "58:1/1 [398, 399) \"\\n\\n\" Empty line missing at module body end.",
        "61:1/1 [414, 415) \"\\n\\n\" Empty line missing at module body beginning.",
        "62:1/1 [432, 433) \"\\n\\n\" Empty line missing at module body end.",
        "65:1/1 [448, 449) \"\\n\\n\" Empty line missing at module body beginning.",
        "68:1/1 [477, 478) \"\\n\\n\" Empty line missing at module body end.",
        "71:1/1 [493, 494) \"\\n\\n\" Empty line missing at module body beginning.",
        "73:1/1 [523, 524) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(SPECIAL2, "empty_lines"), expected);
}

#[test]
fn special2_empty_lines_except_namespace() {
    let expected: &[&str] = &[
        "2:1/1 [9, 10) \"\\n\\n\" Empty line missing at module body beginning.",
        "3:1/1 [24, 25) \"\\n\\n\" Empty line missing at module body end.",
        "12:1/1 [71, 72) \"\\n\\n\" Empty line missing at module body beginning.",
        "13:1/1 [84, 85) \"\\n\\n\" Empty line missing at module body end.",
        "16:1/1 [99, 100) \"\\n\\n\" Empty line missing at module body beginning.",
        "18:1/1 [118, 119) \"\\n\\n\" Empty line missing at module body end.",
        "21:1/1 [133, 134) \"\\n\\n\" Empty line missing at module body beginning.",
        "22:1/1 [145, 146) \"\\n\\n\" Empty line missing at module body end.",
        "25:1/1 [160, 161) \"\\n\\n\" Empty line missing at module body beginning.",
        "27:1/1 [185, 186) \"\\n\\n\" Empty line missing at module body end.",
        "30:1/1 [200, 201) \"\\n\\n\" Empty line missing at module body beginning.",
        "32:1/1 [226, 227) \"\\n\\n\" Empty line missing at module body end.",
        "35:1/1 [241, 242) \"\\n\\n\" Empty line missing at module body beginning.",
        "37:1/1 [256, 257) \"\\n\\n\" Empty line missing at module body end.",
        "40:1/1 [271, 272) \"\\n\\n\" Empty line missing at module body beginning.",
        "43:1/1 [291, 292) \"\\n\\n\" Empty line missing at module body end.",
        "46:1/1 [307, 308) \"\\n\\n\" Empty line missing at module body beginning.",
        "48:1/1 [325, 326) \"\\n\\n\" Empty line missing at module body end.",
        "51:1/1 [341, 342) \"\\n\\n\" Empty line missing at module body beginning.",
        "53:1/1 [360, 361) \"\\n\\n\" Empty line missing at module body end.",
        "56:1/1 [376, 377) \"\\n\\n\" Empty line missing at module body beginning.",
        "58:1/1 [398, 399) \"\\n\\n\" Empty line missing at module body end.",
        "61:1/1 [414, 415) \"\\n\\n\" Empty line missing at module body beginning.",
        "62:1/1 [432, 433) \"\\n\\n\" Empty line missing at module body end.",
        "65:1/1 [448, 449) \"\\n\\n\" Empty line missing at module body beginning.",
        "68:1/1 [477, 478) \"\\n\\n\" Empty line missing at module body end.",
        "71:1/1 [493, 494) \"\\n\\n\" Empty line missing at module body beginning.",
        "73:1/1 [523, 524) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(SPECIAL2, "empty_lines_except_namespace"), expected);
}

#[test]
fn special2_empty_lines_special() {
    let expected: &[&str] = &[
        "3:1/1 [24, 25) \"\\n\\n\" Empty line missing at module body end.",
        "6:1/1 [40, 41) \"\" Extra empty line detected at module body beginning.",
        "13:1/1 [84, 85) \"\\n\\n\" Empty line missing at module body end.",
        "18:1/1 [118, 119) \"\\n\\n\" Empty line missing at module body end.",
        "21:1/1 [133, 134) \"\\n\\n\" Empty line missing at module body beginning.",
        "22:1/1 [145, 146) \"\\n\\n\" Empty line missing at module body end.",
        "27:1/1 [185, 186) \"\\n\\n\" Empty line missing at module body end.",
        "32:1/1 [226, 227) \"\\n\\n\" Empty line missing at module body end.",
        "36:1/1 [245, 246) \"\\n\\n\" Empty line missing before first send definition",
        "37:1/1 [256, 257) \"\\n\\n\" Empty line missing at module body end.",
        "41:1/1 [275, 276) \"\\n\\n\" Empty line missing before first send definition",
        "43:1/1 [291, 292) \"\\n\\n\" Empty line missing at module body end.",
        "48:1/1 [325, 326) \"\\n\\n\" Empty line missing at module body end.",
        "53:1/1 [360, 361) \"\\n\\n\" Empty line missing at module body end.",
        "57:1/1 [380, 381) \"\\n\\n\" Empty line missing before first defs definition",
        "58:1/1 [398, 399) \"\\n\\n\" Empty line missing at module body end.",
        "61:1/1 [414, 415) \"\\n\\n\" Empty line missing at module body beginning.",
        "62:1/1 [432, 433) \"\\n\\n\" Empty line missing at module body end.",
        "66:1/1 [452, 453) \"\\n\\n\" Empty line missing before first if definition",
        "68:1/1 [477, 478) \"\\n\\n\" Empty line missing at module body end.",
        "73:1/1 [523, 524) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(SPECIAL2, "empty_lines_special"), expected);
}

const EDGE: &str = "module Foo::\n  Bar\n\n  x\n\nend\n\nmodule Foo; x\n  .bar\n\nend\n\nmodule Baz\n  foo\n    .bar\n  x\n    .baz\nend\n\nmodule H\n  x = <<~T\n\n  T\n\nend\n\nmodule H2\n  x = <<~T\n    a\n\n  T\nend\n\nclass K\n  module L\n\n    m\n\n  end\nend\n\nx = Module.new do\n\nend\n\nmodule Outer\n  module Inner\n\n  end\nend\n\nmodule M; x\n\nend\n\nmodule N\n\n  x; end\n\nmodule Deep\n  module A\n    module B\n      c\n    end\n  end\nend\n";

#[test]
fn edge_no_empty_lines() {
    let expected: &[&str] = &[
        "5:1/1 [24, 25) \"\" Extra empty line detected at module body end.",
        "10:1/1 [51, 52) \"\" Extra empty line detected at module body end.",
        "24:1/1 [126, 127) \"\" Extra empty line detected at module body end.",
        "36:1/1 [188, 189) \"\" Extra empty line detected at module body beginning.",
        "38:1/1 [195, 196) \"\" Extra empty line detected at module body end.",
        "48:1/1 [259, 260) \"\" Extra empty line detected at module body beginning.",
        "53:1/1 [283, 284) \"\" Extra empty line detected at module body beginning.",
        "57:1/1 [298, 299) \"\" Extra empty line detected at module body beginning.",
    ];
    assert_eq!(run(EDGE, "no_empty_lines"), expected);
}

#[test]
fn edge_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [12, 13) \"\\n\\n\" Empty line missing at module body beginning.",
        "14:1/1 [67, 68) \"\\n\\n\" Empty line missing at module body beginning.",
        "18:1/1 [95, 96) \"\\n\\n\" Empty line missing at module body end.",
        "21:1/1 [109, 110) \"\\n\\n\" Empty line missing at module body beginning.",
        "28:1/1 [141, 142) \"\\n\\n\" Empty line missing at module body beginning.",
        "32:1/1 [163, 164) \"\\n\\n\" Empty line missing at module body end.",
        "47:1/1 [243, 244) \"\\n\\n\" Empty line missing at module body beginning.",
        "50:1/1 [265, 266) \"\\n\\n\" Empty line missing at module body end.",
        "61:1/1 [320, 321) \"\\n\\n\" Empty line missing at module body beginning.",
        "62:1/1 [331, 332) \"\\n\\n\" Empty line missing at module body beginning.",
        "63:1/1 [344, 345) \"\\n\\n\" Empty line missing at module body beginning.",
        "64:1/1 [352, 353) \"\\n\\n\" Empty line missing at module body end.",
        "65:1/1 [360, 361) \"\\n\\n\" Empty line missing at module body end.",
        "66:1/1 [366, 367) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(EDGE, "empty_lines"), expected);
}

#[test]
fn edge_empty_lines_except_namespace() {
    let expected: &[&str] = &[
        "2:1/1 [12, 13) \"\\n\\n\" Empty line missing at module body beginning.",
        "14:1/1 [67, 68) \"\\n\\n\" Empty line missing at module body beginning.",
        "18:1/1 [95, 96) \"\\n\\n\" Empty line missing at module body end.",
        "21:1/1 [109, 110) \"\\n\\n\" Empty line missing at module body beginning.",
        "28:1/1 [141, 142) \"\\n\\n\" Empty line missing at module body beginning.",
        "32:1/1 [163, 164) \"\\n\\n\" Empty line missing at module body end.",
        "63:1/1 [344, 345) \"\\n\\n\" Empty line missing at module body beginning.",
        "64:1/1 [352, 353) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(EDGE, "empty_lines_except_namespace"), expected);
}

#[test]
fn edge_empty_lines_special() {
    let expected: &[&str] = &[
        "18:1/1 [95, 96) \"\\n\\n\" Empty line missing at module body end.",
        "32:1/1 [163, 164) \"\\n\\n\" Empty line missing at module body end.",
        "36:1/1 [188, 189) \"\" Extra empty line detected at module body beginning.",
        "53:1/1 [283, 284) \"\" Extra empty line detected at module body beginning.",
        "57:1/1 [298, 299) \"\" Extra empty line detected at module body beginning.",
        "64:1/1 [352, 353) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(EDGE, "empty_lines_special"), expected);
}

const MULTI: &str = "\n\nmodule Foo\n\n\n\n  x\n\n\n\nend\n";

#[test]
fn multi_no_empty_lines() {
    let expected: &[&str] = &[
        "4:1/1 [13, 14) \"\" Extra empty line detected at module body beginning.",
        "10:1/1 [22, 23) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(MULTI, "no_empty_lines"), expected);
}

#[test]
fn multi_empty_lines() {
    let expected: &[&str] = &[];
    assert_eq!(run(MULTI, "empty_lines"), expected);
}

#[test]
fn multi_empty_lines_except_namespace() {
    let expected: &[&str] = &[];
    assert_eq!(run(MULTI, "empty_lines_except_namespace"), expected);
}

#[test]
fn multi_empty_lines_special() {
    let expected: &[&str] =
        &["4:1/1 [13, 14) \"\" Extra empty line detected at module body beginning."];
    assert_eq!(run(MULTI, "empty_lines_special"), expected);
}

const WS: &str = "module Foo\n  \n  x\n  \nend\n\nmodule Bar\n\t\n  y\nend\n";

#[test]
fn ws_no_empty_lines() {
    let expected: &[&str] = &[];
    assert_eq!(run(WS, "no_empty_lines"), expected);
}

#[test]
fn ws_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [10, 11) \"\\n\\n\" Empty line missing at module body beginning.",
        "5:1/1 [20, 21) \"\\n\\n\" Empty line missing at module body end.",
        "8:1/1 [36, 37) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [42, 43) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(WS, "empty_lines"), expected);
}

#[test]
fn ws_empty_lines_except_namespace() {
    let expected: &[&str] = &[
        "2:1/1 [10, 11) \"\\n\\n\" Empty line missing at module body beginning.",
        "5:1/1 [20, 21) \"\\n\\n\" Empty line missing at module body end.",
        "8:1/1 [36, 37) \"\\n\\n\" Empty line missing at module body beginning.",
        "10:1/1 [42, 43) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(WS, "empty_lines_except_namespace"), expected);
}

#[test]
fn ws_empty_lines_special() {
    let expected: &[&str] = &[
        "5:1/1 [20, 21) \"\\n\\n\" Empty line missing at module body end.",
        "10:1/1 [42, 43) \"\\n\\n\" Empty line missing at module body end.",
    ];
    assert_eq!(run(WS, "empty_lines_special"), expected);
}

const NOEOL: &str = "module Foo\n\n  x\n\nend";

#[test]
fn noeol_no_empty_lines() {
    let expected: &[&str] = &[
        "2:1/1 [11, 12) \"\" Extra empty line detected at module body beginning.",
        "4:1/1 [16, 17) \"\" Extra empty line detected at module body end.",
    ];
    assert_eq!(run(NOEOL, "no_empty_lines"), expected);
}

#[test]
fn noeol_empty_lines() {
    let expected: &[&str] = &[];
    assert_eq!(run(NOEOL, "empty_lines"), expected);
}

#[test]
fn noeol_empty_lines_except_namespace() {
    let expected: &[&str] = &[];
    assert_eq!(run(NOEOL, "empty_lines_except_namespace"), expected);
}

#[test]
fn noeol_empty_lines_special() {
    let expected: &[&str] =
        &["2:1/1 [11, 12) \"\" Extra empty line detected at module body beginning."];
    assert_eq!(run(NOEOL, "empty_lines_special"), expected);
}
