use super::*;

fn file(src: &str) -> SourceFile {
    SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), src.as_bytes().to_vec())
}

fn dump(src: &str) -> Vec<(String, usize, usize, String)> {
    let f = file(src);
    let t = Tokens::new(&f);
    t.as_slice()
        .iter()
        .map(|k| {
            (
                k.kind.name().to_string(),
                k.begin,
                k.end,
                t.text_str(k).into_owned(),
            )
        })
        .collect()
}

fn kinds(src: &str) -> Vec<String> {
    dump(src).into_iter().map(|t| t.0).collect()
}

#[test]
fn basic_call() {
    assert_eq!(
        dump("foo(1, :a) # c\n"),
        vec![
            ("tIDENTIFIER".into(), 0, 3, "foo".into()),
            ("tLPAREN2".into(), 3, 4, "(".into()),
            ("tINTEGER".into(), 4, 5, "1".into()),
            ("tCOMMA".into(), 5, 6, ",".into()),
            ("tSYMBOL".into(), 7, 9, "a".into()),
            ("tRPAREN".into(), 9, 10, ")".into()),
            ("tCOMMENT".into(), 11, 14, "# c".into()),
            ("tNL".into(), 14, 15, "".into()),
        ]
    );
}

#[test]
fn strings_and_heredocs() {
    assert_eq!(
        kinds("x = 'a'\n"),
        ["tIDENTIFIER", "tEQL", "tSTRING", "tNL"]
    );
    assert_eq!(
        kinds("x = \"a#{b}c\"\n"),
        [
            "tIDENTIFIER",
            "tEQL",
            "tSTRING_BEG",
            "tSTRING_CONTENT",
            "tSTRING_DBEG",
            "tIDENTIFIER",
            "tSTRING_DEND",
            "tSTRING_CONTENT",
            "tSTRING_END",
            "tNL"
        ]
    );
    let d = dump("x = <<~E\n  a\n E\n");
    assert_eq!(d[2], ("tSTRING_BEG".into(), 4, 8, "<<\"".into()));
    assert_eq!(d[3], ("tSTRING_CONTENT".into(), 9, 13, "a\n".into()));
    assert_eq!(d[4], ("tSTRING_END".into(), 13, 15, "E".into()));
    assert_eq!(d[5].0, "tNL");
}

#[test]
fn crlf_offsets_are_raw() {
    let d = dump("a = 1 # c\r\nb\r\n");
    assert_eq!(d[3], ("tCOMMENT".into(), 6, 9, "# c".into()));
    // The newline token covers the whole CRLF.
    assert_eq!(d[4], ("tNL".into(), 9, 11, "".into()));
    assert_eq!(d[5], ("tIDENTIFIER".into(), 11, 12, "b".into()));
}

#[test]
fn within_and_sorted() {
    let src = "foo(<<~A, b)\n  x\nA\nc\n";
    let f = file(src);
    let t = Tokens::new(&f);
    let sorted: Vec<_> = t.sorted().map(|k| k.begin).collect();
    let mut s2 = sorted.clone();
    s2.sort();
    assert_eq!(sorted, s2);
    let w: Vec<_> = t.within(0, 3).map(|k| k.kind).collect();
    assert_eq!(w, [Kind::tIDENTIFIER]);
}

#[test]
fn legacy_encodings_lex_utf8_text_at_raw_offsets() {
    // "# encoding: iso-8859-1\nx = 'é'\n" with é as the single byte 0xE9.
    let mut raw = b"# encoding: iso-8859-1\nx = '".to_vec();
    raw.push(0xe9);
    raw.extend_from_slice(b"'\n");
    let f = SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), raw);
    let t = Tokens::new(&f);
    let s = t
        .as_slice()
        .iter()
        .find(|k| k.kind == Kind::tSTRING)
        .unwrap();
    assert_eq!((s.begin, s.end), (27, 30));
    assert_eq!(t.text_str(s), "é");
}

#[test]
fn whitequark_non_ascii_constants_are_identifiers() {
    let src = "Été::Ça.new\nx.Ça\n";
    let f = file(src);
    let parse = ruby_prism::parse(src.as_bytes());
    let wq: Vec<&str> = Tokens::whitequark(&f, &parse.node())
        .as_slice()
        .iter()
        .map(|t| t.kind.name())
        .collect();
    assert_eq!(
        wq,
        [
            "tIDENTIFIER",
            "tCOLON2",
            "tIDENTIFIER",
            "tDOT",
            "tIDENTIFIER",
            "tNL",
            "tIDENTIFIER",
            "tDOT",
            "tIDENTIFIER",
            "tNL",
        ]
    );
    // Prism-based tokens keep them as constants, as `PrismLexer` does.
    assert_eq!(kinds(src)[0], "tCONSTANT");
}

#[test]
fn whitequark_end_marker_before_cr_is_an_identifier() {
    let src = "x = 1\n__END__\r\r\ndata  \n";
    let f = file(src);
    let parse = ruby_prism::parse(src.as_bytes());
    let wq: Vec<(&str, usize, usize)> = Tokens::whitequark(&f, &parse.node())
        .as_slice()
        .iter()
        .map(|t| (t.kind.name(), t.begin, t.end))
        .collect();
    assert_eq!(
        &wq[4..],
        [
            ("tIDENTIFIER", 6, 13),
            ("tNL", 14, 16),
            ("tIDENTIFIER", 16, 20),
            ("tNL", 22, 23)
        ]
    );
    // Prism reads the data marker, as upstream's Prism lexer does.
    assert_eq!(kinds(src).len(), 4);
}

#[test]
fn whitequark_indented_end_marker_ends_the_file() {
    let wq = |src: &str| -> Vec<&'static str> {
        let f = file(src);
        let parse = ruby_prism::parse(src.as_bytes());
        Tokens::whitequark(&f, &parse.node())
            .as_slice()
            .iter()
            .map(|t| t.kind.name())
            .collect()
    };
    assert_eq!(wq("x\n  __END__\nfoo\n"), ["tIDENTIFIER", "tNL"]);
    assert_eq!(wq("# c\n\t__END__"), ["tCOMMENT"]);
    assert_eq!(wq("  __END__\r\nfoo\n"), Vec::<&str>::new());
    assert_eq!(wq("\u{feff}__END__\nx\n"), Vec::<&str>::new());
    assert_eq!(
        wq("x\n \x0c\x0b\r\t__END__\ndata\n"),
        ["tIDENTIFIER", "tNL"]
    );
    // Not at a line start for Parser, or not alone on its line.
    assert_eq!(wq("[\n  __END__\n]\n").len(), 5);
    assert_eq!(wq("x\n  __END__ \nfoo\n").len(), 6);
    // Prism-based tokens read an identifier.
    assert_eq!(kinds("x\n  __END__\nfoo\n").len(), 6);
}

fn whitequark_dump(src: &str) -> Vec<(String, usize, usize, String)> {
    let f = file(src);
    let parse = ruby_prism::parse(src.as_bytes());
    let t = Tokens::whitequark(&f, &parse.node());
    t.as_slice()
        .iter()
        .map(|k| {
            (
                k.kind.name().to_string(),
                k.begin,
                k.end,
                t.text_str(k).into_owned(),
            )
        })
        .collect()
}

#[test]
fn whitequark_comment_keeps_cr_before_crlf() {
    // Raw `\r\r\n` is `\r\n` in the buffer source: Parser's comment keeps
    // the CR, Prism's lexer (via `PrismLexer`) chomps it.
    let src = "a = 1 # x\r\r\nb\n";
    let wq = whitequark_dump(src);
    assert_eq!(wq[3], ("tCOMMENT".into(), 6, 10, "# x\r".into()));
    assert_eq!(wq[4], ("tNL".into(), 10, 12, "".into()));
    assert_eq!(dump(src)[3], ("tCOMMENT".into(), 6, 9, "# x".into()));
    // A lone CR at the end of the file too.
    assert_eq!(
        whitequark_dump("# x\r"),
        [("tCOMMENT".into(), 0, 4, "# x\r".into())]
    );
    assert_eq!(dump("# x\r"), [("tCOMMENT".into(), 0, 3, "# x".into())]);
}

#[test]
fn whitequark_embdoc_at_end_of_file() {
    // Without a final newline, Parser's range ends two characters past the
    // end of the buffer.
    let wq = whitequark_dump("x\n=begin\nfoo\n=end");
    assert_eq!(
        wq[2],
        ("tCOMMENT".into(), 2, 19, "=begin\nfoo\n=end".into())
    );
    assert_eq!(dump("x\n=begin\nfoo\n=end")[2].2, 17);
    // CRLF: raw offsets, still two past the end.
    let wq = whitequark_dump("x\r\n=begin\r\nfoo\r\n=end");
    assert_eq!(
        wq[2],
        ("tCOMMENT".into(), 3, 22, "=begin\nfoo\n=end".into())
    );
    // With a final newline the range is the comment's.
    let wq = whitequark_dump("x\n=begin\nfoo\n=end\n");
    assert_eq!(
        wq[2],
        ("tCOMMENT".into(), 2, 18, "=begin\nfoo\n=end\n".into())
    );
    let wq = whitequark_dump("x\r\n=begin\r\nfoo\r\n=end\r\n");
    assert_eq!(wq[2].1..wq[2].2, 3..22);
}

#[test]
fn whitequark_newline_before_comment_at_end_of_file() {
    let kinds = |src: &str| -> Vec<(String, usize)> {
        whitequark_dump(src)
            .into_iter()
            .map(|(k, b, _, _)| (k, b))
            .collect()
    };
    let t = |k: &str, b: usize| (k.to_string(), b);
    // Parser's lookahead past comment lines needs a newline after each one:
    // the deferred newline comes out before a comment that ends the file.
    assert_eq!(
        kinds("a\n# y"),
        [t("tIDENTIFIER", 0), t("tNL", 1), t("tCOMMENT", 2)]
    );
    assert_eq!(
        kinds("a\n# y\n  # z"),
        [
            t("tIDENTIFIER", 0),
            t("tCOMMENT", 2),
            t("tNL", 1),
            t("tCOMMENT", 8)
        ]
    );
    // ... and before an `=begin` comment.
    assert_eq!(
        kinds("a\n# y\n=begin\n=end\n"),
        [
            t("tIDENTIFIER", 0),
            t("tCOMMENT", 2),
            t("tNL", 1),
            t("tCOMMENT", 6)
        ]
    );
    // With a final newline it is deferred past the run.
    assert_eq!(
        kinds("a\n# y\n"),
        [t("tIDENTIFIER", 0), t("tCOMMENT", 2), t("tNL", 1)]
    );
    // Prism-based tokens defer it past the run either way.
    assert_eq!(dump("a\n# y")[1].0, "tCOMMENT");
}

#[test]
fn whitequark_heredoc_empty_lines_do_not_stop_the_comment_lookahead() {
    let kinds = |src: &str| -> Vec<String> {
        whitequark_dump(src)
            .into_iter()
            .skip_while(|(k, _, _, _)| k != "tRPAREN")
            .map(|(k, _, _, _)| k)
            .collect()
    };
    // The lexer resumes after the heredoc's body: an empty line inside it
    // (in its text or in an interpolation) is not between the newline and
    // the comment, so the newline still follows the comment.
    for src in [
        "foo(<<~X)\nx\n\ny\nX\n# c\n",
        "foo(<<~X)\n#{a\n\n}\nX\n# c\n",
    ] {
        assert_eq!(kinds(src), ["tRPAREN", "tCOMMENT", "tNL"], "{src:?}");
    }
    // An empty line after the body does stop it.
    assert_eq!(
        kinds("foo(<<~X)\nx\n\nX\n\n# c\n"),
        ["tRPAREN", "tNL", "tCOMMENT"]
    );
}
