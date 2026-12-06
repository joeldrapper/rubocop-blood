//! Expectations are upstream RuboCop 1.92.3's `--format json` output
//! (positions in characters, as upstream reports them).

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

const BEGINNING: &str = "Extra empty line detected at `begin` body beginning.";
const END: &str = "Extra empty line detected at `begin` body end.";

type Row = (usize, usize, usize, String, usize, usize);

/// Each offense as (line, 1-based column, length, message) and its one edit
/// as raw byte offsets. Every edit removes exactly the offense's range.
fn run_raw(src: &[u8]) -> Vec<Row> {
    let (offenses, errors) = run_full(src);
    assert_eq!(errors, vec![]);
    offenses
}

/// [`run_raw`]'s rows, and each cop error as (1-based line, 0-based column).
fn run_full(src: &[u8]) -> (Vec<Row>, Vec<(u64, u64)>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-elabb-{}-{}",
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
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = EmptyLinesAroundBeginBody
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
            assert_eq!(e.message, "undefined method `empty?' for nil");
            (e.line.unwrap(), e.column.unwrap())
        })
        .collect();
    let idx = source.line_index();
    let offenses = offenses
        .iter()
        .map(|o| {
            let (l, c) = idx.line_col(o.begin);
            assert!(o.correctable);
            assert_eq!(o.edits.len(), 1);
            let e = &o.edits[0];
            assert_eq!((e.begin, e.end), (o.begin, o.end));
            assert!(e.replacement.is_empty());
            (
                l,
                c + 1,
                idx.char_len(o.begin, o.end),
                o.message.clone(),
                e.begin,
                e.end,
            )
        })
        .collect();
    (offenses, errors)
}

fn run(src: &[u8]) -> Vec<(usize, usize, usize, String)> {
    run_raw(src)
        .into_iter()
        .map(|(l, c, n, m, _, _)| (l, c, n, m))
        .collect()
}

fn rows(expected: &[(usize, &str)]) -> Vec<(usize, usize, usize, String)> {
    expected
        .iter()
        .map(|&(l, m)| (l, 1, 1, m.to_string()))
        .collect()
}

#[test]
fn basic() {
    let src = b"begin\n\n  foo\n\nend\n\nbegin\n  foo\nend\n\nbegin\n\n\n  foo\n\n\nend\n";
    assert_eq!(
        run(src),
        rows(&[(2, BEGINNING), (4, END), (12, BEGINNING), (16, END)])
    );
}

#[test]
fn rescue_else_ensure() {
    // Only the lines after `begin` and before `end` are this cop's.
    let src = b"begin\n\n  foo\n\nrescue Foo => e\n\n  bar\n\nelse\n\n  baz\n\nensure\n\n  qux\n\nend\n\nbegin\n\nrescue\n\nend\n\nbegin\n\nensure\nend\n";
    assert_eq!(
        run(src),
        rows(&[
            (2, BEGINNING),
            (16, END),
            (20, BEGINNING),
            (22, END),
            (26, BEGINNING),
        ])
    );
}

#[test]
fn post_loops() {
    let src = b"begin\n\n  foo\n\nend while bar\n\nbegin\n\n  foo\n\nend until bar\n\nx += 1 while begin\n\n  y\n\nend\n";
    assert_eq!(
        run(src),
        rows(&[
            (2, BEGINNING),
            (4, END),
            (8, BEGINNING),
            (10, END),
            (14, BEGINNING),
            (16, END),
        ])
    );
}

#[test]
fn nested() {
    // `begin begin\n\nend end`: both begins report line 2 once.
    let src = b"begin\n\n  begin\n\n    foo\n\n  end\n\nend\n\nbegin begin\n\nend end\n\nbegin\n  begin\n\n    foo\n  end\nend\n\nbegin begin\n\n  x\n\nend\nend\n";
    assert_eq!(
        run(src),
        rows(&[
            (2, BEGINNING),
            (4, BEGINNING),
            (6, END),
            (8, END),
            (12, BEGINNING),
            (17, BEGINNING),
            (23, BEGINNING),
            (25, END),
        ])
    );
}

#[test]
fn empty_and_single_line() {
    // `begin\n\nend` reports its one line once, as the beginning;
    // whitespace-only lines are not empty.
    let src = b"begin\n\nend\n\nbegin\nend\n\nbegin; end\n\nbegin end\n\nbegin\n\n\nend\n\nbegin\n  \nend\n\nbegin\n\t\n  x\n\t\nend\n";
    assert_eq!(
        run(src),
        rows(&[(2, BEGINNING), (13, BEGINNING), (14, END)])
    );
}

#[test]
fn comments() {
    let src = b"begin # comment\n\n  foo\n\n  # trailing\nend\n\nbegin\n  # leading\n\n  foo\n\nend # done\n\nbegin\n=begin\ndoc\n=end\n\nend\n";
    assert_eq!(run(src), rows(&[(2, BEGINNING), (12, END), (19, END)]));
}

#[test]
fn expressions() {
    let src = b"x = begin\n\n  1\n\nend\n\ndef foo = begin\n\n  1\nend\n\nfoo(begin\n\n  1\n\nend)\n\n\"#{begin\n\n  1\n\nend}\"\n\nbegin\n\n  1\nend.to_s\n\nfoo&.bar(begin\n\n  2\nend)\n\ny = -> { begin\n\n  3\n\nend }\n";
    assert_eq!(
        run(src),
        rows(&[
            (2, BEGINNING),
            (4, END),
            (8, BEGINNING),
            (13, BEGINNING),
            (15, END),
            (19, BEGINNING),
            (21, END),
            (25, BEGINNING),
            (30, BEGINNING),
            (35, BEGINNING),
            (37, END),
        ])
    );
}

#[test]
fn not_kwbegin() {
    // `BEGIN`/`END` blocks, a `rescue` modifier and a method's implicit
    // begin are not `kwbegin`.
    let src = b"BEGIN {\n\n  foo\n\n}\n\nEND {\n\n  foo\n\n}\n\nfoo rescue\n\nbar\n\ndef foo\n\n  1\n\nrescue\n\n  2\n\nend\n";
    assert_eq!(run(src), rows(&[]));
}

#[test]
fn multibyte() {
    let src = "s = '\u{e9}\u{65e5}\u{672c}'; begin\n\n  '\u{fc}' # \u{f1}\n\nend\n\nbegin # \u{65e5}\u{672c}\u{8a9e}\n\n  \"\u{65e5}\u{672c}\"\n\nend\n";
    assert_eq!(
        run(src.as_bytes()),
        rows(&[(2, BEGINNING), (4, END), (8, BEGINNING), (10, END)])
    );
}

#[test]
fn crlf() {
    // An empty CRLF line is one character, and the correction removes both
    // bytes. `begin\r\r\n\r\nend` reports its line once.
    let src = b"begin\r\n\r\n  foo\r\n\r\nend\r\n\r\nbegin\r\n  foo\r\n\r\nrescue\r\n\r\nend\r\n\r\nbegin\r\r\n\r\nend\r\n";
    let got = run_raw(src);
    let expected = [
        (2, BEGINNING, 7),
        (4, END, 16),
        (11, END, 49),
        (15, BEGINNING, 66),
    ];
    assert_eq!(got.len(), expected.len());
    for (g, (l, m, b)) in got.iter().zip(expected) {
        assert_eq!(
            (g.0, g.1, g.2, g.3.as_str(), g.4, g.5),
            (l, 1, 1, m, b, b + 2)
        );
    }
}

#[test]
fn no_final_newline() {
    assert_eq!(
        run(b"begin\n\n  foo\n\nend"),
        rows(&[(2, BEGINNING), (4, END)])
    );
    assert_eq!(run(b"begin\n\nend"), rows(&[(2, BEGINNING)]));
}

/// A heredoc opened on the last line of code whose body has a line
/// `__END__` cuts `processed_source.lines` there; `check_line` then reads
/// `nil` and raises (expectations from upstream 1.92.3).
#[test]
fn heredoc_data_marker_line_raises() {
    let lines = |src: &[u8]| {
        let (o, e) = run_full(src);
        (o.into_iter().map(|r| (r.0, r.3)).collect::<Vec<_>>(), e)
    };
    let none: Vec<(usize, String)> = vec![];
    // The beginning check raises: no offense.
    assert_eq!(
        lines(b"x\nfoo(<<~X)\n__END__\n#{begin\n\n  a\n\nend}\nX\n"),
        (none.clone(), vec![(4, 2)])
    );
    assert_eq!(
        lines(b"foo <<~X\n__END__\n#{begin\n  a\nend}\nX\n"),
        (none.clone(), vec![(3, 2)])
    );
    assert_eq!(
        lines(b"foo(<<~X)\r\n__END__\r\n#{begin\r\n\r\n  a\r\nend}\r\nX\r\n"),
        (none.clone(), vec![(3, 2)])
    );
    // Each kwbegin raises on its own; a single-line one is not checked.
    assert_eq!(
        lines(
            b"foo(<<~X)\n__END__\n#{begin\n\n  begin\n\n    a\n  end\nend}\n#{begin; b; end}\nX\n"
        ),
        (none.clone(), vec![(3, 2), (5, 2)])
    );
    assert_eq!(
        lines("\u{e9} = foo(<<~X)\n__END__\n#{ begin\n  a\nend}\nX\n".as_bytes()),
        (none.clone(), vec![(3, 3)])
    );
    // Only the `end` is past the cut: the beginning offense stays.
    assert_eq!(
        lines(b"foo(<<~X)\n#{begin\n\n  bar(<<~Y)\n__END__\nY\n\nend}\nX\n"),
        (vec![(3, BEGINNING.to_string())], vec![(2, 2)])
    );
    // Offenses of earlier begins stay.
    assert_eq!(
        lines(b"begin\n\n  x\n\nend\nfoo(<<~X)\n__END__\n#{begin\n\n  a\nend}\nX\n"),
        (
            vec![(2, BEGINNING.to_string()), (4, END.to_string())],
            vec![(8, 2)]
        )
    );
    // Near misses: code after the heredoc, `__END__ `, a begin after it.
    assert_eq!(
        lines(b"foo(<<~X)\n__END__\n#{begin\n\n  a\nend}\nX\nbar\n"),
        (vec![(4, BEGINNING.to_string())], vec![])
    );
    assert_eq!(
        lines(b"foo(<<~X)\n__END__ \n#{begin\n\n  a\nend}\nX\n"),
        (vec![(4, BEGINNING.to_string())], vec![])
    );
    assert_eq!(
        lines(b"foo(<<~X)\n__END__\nX\nbegin\n\n  a\nend\n"),
        (vec![(5, BEGINNING.to_string())], vec![])
    );
}
