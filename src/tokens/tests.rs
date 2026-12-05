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
