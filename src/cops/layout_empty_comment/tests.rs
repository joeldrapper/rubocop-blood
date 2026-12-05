//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::{FileContext, NativeCop};
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length) per offense, and the source with every
/// offense's edits applied.
type Summary = Vec<(usize, usize, usize)>;

fn run(src: &[u8], options: &str) -> (Summary, Vec<u8>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-empty-comment-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!(
            "AllCops:\n  TargetRubyVersion: 3.4\nLayout/EmptyComment:\n  Enabled: true\n{options}"
        ),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = EmptyComment.configure(&cop_config, &config).unwrap();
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

const NO_BORDER: &str = "  AllowBorderComment: false\n";
const NO_MARGIN: &str = "  AllowMarginComment: false\n";
const NEITHER: &str = "  AllowBorderComment: false\n  AllowMarginComment: false\n";

#[test]
fn margin_comments_are_chunked() {
    let src = "#\n# Description\n#\nclass Foo\nend\n\n#\n#\nclass Bar\nend\n";
    let (offenses, corrected) = run(src.as_bytes(), "");
    assert_eq!(offenses, vec![(7, 1, 1), (8, 1, 1)]);
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "#\n# Description\n#\nclass Foo\nend\n\nclass Bar\nend\n"
    );
    let (offenses, _) = run(src.as_bytes(), NO_MARGIN);
    assert_eq!(offenses, vec![(1, 1, 1), (3, 1, 1), (7, 1, 1), (8, 1, 1)]);
}

#[test]
fn border_comments() {
    let src = "def foo\nend\n\n#################\n\n# ##\n#\n";
    // `# ##` above `#` at the same column: one chunk, not empty.
    let (offenses, _) = run(src.as_bytes(), "");
    assert!(offenses.is_empty());
    let (offenses, corrected) = run(src.as_bytes(), NO_BORDER);
    assert_eq!(offenses, vec![(4, 1, 17)]);
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "def foo\nend\n\n\n# ##\n#\n"
    );
    let (offenses, corrected) = run(src.as_bytes(), NEITHER);
    assert_eq!(offenses, vec![(4, 1, 17), (7, 1, 1)]);
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "def foo\nend\n\n\n# ##\n"
    );
    // `###` above `##` at the same column: one chunk, both reported.
    let (offenses, _) = run(b"###\n##\n#x\n", NEITHER);
    assert_eq!(offenses, vec![(1, 1, 3), (2, 1, 2)]);
}

#[test]
fn trailing_whitespace_and_inline_comments() {
    let src = "foo #\nbar  #\t \n  #   \nx = 1 ###\n";
    let (offenses, corrected) = run(src.as_bytes(), "");
    // `foo #`, `bar  #` start at different columns: separate chunks.
    assert_eq!(offenses, vec![(1, 5, 1), (2, 6, 3), (3, 3, 4)]);
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "foo\nbar\nx = 1 ###\n"
    );
    let (offenses, corrected) = run(src.as_bytes(), NO_BORDER);
    assert_eq!(offenses.len(), 4);
    assert_eq!(String::from_utf8(corrected).unwrap(), "foo\nbar\nx = 1\n");
}

#[test]
fn inline_comments_chunk_by_column() {
    let src = "a #\nb  #\nc #\n";
    let (offenses, _) = run(src.as_bytes(), "");
    assert_eq!(offenses, vec![(1, 3, 1), (2, 4, 1), (3, 3, 1)]);
    // An empty inline comment above a non-empty one at its column is kept.
    let (offenses, _) = run(b"ab #\ncd # text\n", "");
    assert!(offenses.is_empty());
    let (offenses, _) = run(b"ab #\ncd # text\n", NO_MARGIN);
    assert_eq!(offenses, vec![(1, 4, 1)]);
}

#[test]
fn begin_blocks_join_the_chunk_above() {
    let src = "#\n=begin\n#\n=end\n#\n=begin\nx\n=end\n\n#\n";
    let (offenses, corrected) = run(src.as_bytes(), "");
    assert_eq!(offenses, vec![(10, 1, 1)]);
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "#\n=begin\n#\n=end\n#\n=begin\nx\n=end\n\n"
    );
    let (offenses, _) = run(src.as_bytes(), NO_MARGIN);
    assert_eq!(offenses, vec![(1, 1, 1), (5, 1, 1), (10, 1, 1)]);
}

#[test]
fn heredocs_and_strings() {
    let src = "x = <<~EOS #\n  #\nEOS\ny = \"\n#\n\"\ns = \"#{ # \n1 }\"\n";
    let (offenses, corrected) = run(src.as_bytes(), "");
    assert_eq!(offenses, vec![(1, 12, 1), (7, 9, 2)]);
    // A comment after a heredoc opener is inline: the opener line stays.
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "x = <<~EOS\n  #\nEOS\ny = \"\n#\n\"\ns = \"#{\n1 }\"\n"
    );
}

#[test]
fn multibyte_columns() {
    let src = "# é\n#\nx = \"é\" #\n  #\ny = :ü   #\n";
    let (offenses, corrected) = run(src.as_bytes(), "");
    assert_eq!(offenses, vec![(3, 9, 1), (4, 3, 1), (5, 10, 1)]);
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "# é\n#\nx = \"é\"\ny = :ü\n"
    );
}

#[test]
fn bom_is_a_column_and_not_blank() {
    let (offenses, corrected) = run(b"\xef\xbb\xbf#\n#\nfoo\n", "");
    assert_eq!(offenses, vec![(1, 2, 1), (2, 1, 1)]);
    assert_eq!(corrected, b"\xef\xbb\xbf\nfoo\n");
}

#[test]
fn crlf() {
    let src = b"#\r\n# Desc\r\n#\r\n\r\n#\r\nfoo #\r\n#\r\r\nx\r\n#\r";
    let (offenses, corrected) = run(src, "");
    assert_eq!(offenses, vec![(5, 1, 1), (6, 5, 1), (7, 1, 2), (9, 1, 2)]);
    // `chomp` hides the lone CR before a CRLF, so its line break stays.
    assert_eq!(corrected, b"#\r\n# Desc\r\n#\r\n\r\nfoo\r\n\r\nx\r\n");
}

#[test]
fn whitespace_and_nul_are_stripped() {
    let src = b"#\x00\n#\x0b\n\x0c#\nx\n\t#\n";
    let (offenses, corrected) = run(src, "");
    assert_eq!(offenses, vec![(1, 1, 2), (2, 1, 2), (3, 2, 1), (5, 2, 1)]);
    assert_eq!(corrected, b"x\n");
}

#[test]
fn end_of_file() {
    let (offenses, corrected) = run(b"x = 1\n#", "");
    assert_eq!(offenses, vec![(2, 1, 1)]);
    assert_eq!(corrected, b"x = 1\n");
    let (offenses, _) = run(b"x = 1\n#\n__END__\n#\n", "");
    assert_eq!(offenses, vec![(2, 1, 1)]);
}
