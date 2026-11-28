//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use std::path::PathBuf;

/// (1-based line, 1-based column, character length) of the offense, and
/// the source with its edit applied, for both lexers.
fn run(src: &[u8]) -> Option<((usize, usize, usize), Vec<u8>)> {
    let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.to_vec());
    let parse = ruby_prism::parse(&file.raw);
    let prism = check(&file, &Tokens::new(&file));
    let wq = check(&file, &Tokens::whitequark(&file, &parse.node()));
    assert_eq!(prism, wq, "Prism and Parser lexers disagree");
    let o = prism?;
    assert_eq!(o.edits.len(), 1);
    let e = &o.edits[0];
    let idx = file.line_index();
    let (l, c) = idx.line_col(o.begin);
    let mut out = src.to_vec();
    out.splice(e.begin..e.end, e.replacement.iter().copied());
    Some(((l, c + 1, idx.char_len(o.begin, o.end)), out))
}

fn pos(src: &str) -> Option<(usize, usize, usize)> {
    run(src.as_bytes()).map(|(p, _)| p)
}

fn corrected(src: &str) -> String {
    String::from_utf8(run(src.as_bytes()).unwrap().1).unwrap()
}

#[test]
fn indented_first_line() {
    assert_eq!(pos("  def f\n  end\n"), Some((1, 3, 3)));
    assert_eq!(corrected("  def f\n  end\n"), "def f\n  end\n");
    assert_eq!(pos("def f\nend\n"), None);
    assert_eq!(corrected("\t \tx = 1\n"), "x = 1\n");
}

#[test]
fn comments_blank_lines_and_begin_end() {
    assert_eq!(pos("# c\n\n   x = 1\n"), Some((3, 4, 1)));
    assert_eq!(corrected("# c\n\n   x = 1\n"), "# c\n\nx = 1\n");
    assert_eq!(pos("  # c\nx\n"), None);
    assert_eq!(pos("\n\n x\n"), Some((3, 2, 1)));
    assert_eq!(pos("=begin\n  a\n=end\n  x\n"), Some((4, 3, 1)));
    assert_eq!(pos("=begin\n=end\nx\n"), None);
}

#[test]
fn nothing_to_check() {
    assert_eq!(pos(""), None);
    assert_eq!(pos("   \n\n"), None);
    assert_eq!(pos("# a\n  # b\n"), None);
    assert_eq!(pos("__END__\n  x\n"), None);
}

#[test]
fn indented_end_is_an_identifier_for_prism() {
    // Parser's own lexer (target Ruby < 3.3) reads `  __END__` as the data
    // marker and gives no tokens; the native Parser-gem stream does not.
    let file = SourceFile::from_bytes(PathBuf::from("t.rb"), b"  __END__\n".to_vec());
    let o = check(&file, &Tokens::new(&file)).unwrap();
    assert_eq!((o.begin, o.end), (2, 9));
    assert_eq!((o.edits[0].begin, o.edits[0].end), (0, 2));
}

#[test]
fn bom_multibyte_and_crlf() {
    // The BOM is the character in column 0.
    assert_eq!(pos("\u{FEFF}x\n"), None);
    assert_eq!(pos("\u{FEFF}  x\n"), Some((1, 4, 1)));
    assert_eq!(corrected("\u{FEFF}  x\n"), "\u{FEFF}x\n");
    assert_eq!(pos("# é\n  s = \"é\"\n"), Some((2, 3, 1)));
    // A string with an interpolation-free newline starts with tSTRING_BEG.
    assert_eq!(pos("  \"é\nü\"\n"), Some((1, 3, 1)));
    assert_eq!(pos("  héllo = 1\n"), Some((1, 3, 5)));
    assert_eq!(corrected("# c\r\n\r\n  x\r\n"), "# c\r\n\r\nx\r\n");
    assert_eq!(pos("\r  x\n"), Some((1, 4, 1)));
    assert_eq!(pos(" \rx\n"), None);
    assert_eq!(pos("\x0cx\n"), None);
    assert_eq!(pos("\x0b x\n"), Some((1, 3, 1)));
    assert_eq!(pos("\u{FEFF}\tx\n"), Some((1, 3, 1)));
    assert_eq!(pos("\u{A0}x = 1\n"), None);
}
