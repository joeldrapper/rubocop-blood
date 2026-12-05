//! Spot checks; expectations taken from upstream RuboCop 1.92.3.

use super::*;
use crate::config::{ConfigOptions, ConfigStore};
use crate::cops::NativeCop;
use crate::source::SourceFile;
use std::sync::atomic::{AtomicUsize, Ordering};

static N: AtomicUsize = AtomicUsize::new(0);

/// (line, 1-based column, length, message, correctable) per offense, and
/// the source with every offense's edits applied.
type Summary = Vec<(usize, usize, usize, String, bool)>;

fn run(src: &[u8], options: &str) -> (Summary, Vec<u8>) {
    let dir = std::env::temp_dir().join(format!(
        "rubocop-native-space-around-operators-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(".rubocop.yml"),
        format!("AllCops:\n  TargetRubyVersion: 3.4\nLayout/SpaceAroundOperators:\n{options}"),
    )
    .unwrap();
    let mut opts = ConfigOptions::new(dir.clone());
    opts.home = None;
    opts.xdg_config_home = None;
    let store = ConfigStore::new(opts).unwrap();
    let config = store.for_dir(&dir).unwrap();
    let cop_config = config.for_badge_owned(COP_NAME);
    let cop = SpaceAroundOperators
        .configure(&cop_config, &config)
        .unwrap();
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
            let (l, c) = idx.line_col(o.begin);
            (
                l,
                c + 1,
                idx.char_len(o.begin, o.end),
                o.message.clone(),
                o.correctable,
            )
        })
        .collect();
    let mut edits: Vec<(usize, usize, Vec<u8>)> = offenses
        .iter()
        .flat_map(|o| match &o.corrector {
            Some(c) => c.as_replacements(),
            None => o
                .edits
                .iter()
                .map(|e| (e.begin, e.end, e.replacement.clone()))
                .collect(),
        })
        .collect();
    edits.sort_by_key(|e| std::cmp::Reverse(e.0));
    let mut out = src.to_vec();
    for (begin, end, replacement) in edits {
        out.splice(begin..end, replacement);
    }
    let _ = std::fs::remove_dir_all(&dir);
    (summary, out)
}

fn missing(op: &str) -> String {
    format!("Surrounding space missing for operator `{op}`.")
}

fn single(op: &str) -> String {
    format!("Operator `{op}` should be surrounded by a single space.")
}

fn detected(op: &str) -> String {
    format!("Space around operator `{op}` detected.")
}

const DEFAULTS: &str = "  Enabled: true\n";

#[test]
fn binary_operators_and_assignments() {
    let src = "x=a+b\ny = a  *  b\nz = -a + !b\na += 1\nb||=2\n";
    let (offenses, corrected) = run(src.as_bytes(), DEFAULTS);
    assert_eq!(
        offenses,
        vec![
            (1, 2, 1, missing("="), true),
            (1, 4, 1, missing("+"), true),
            (2, 8, 1, single("*"), true),
            (5, 2, 3, missing("||="), true),
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "x = a + b\ny = a * b\nz = -a + !b\na += 1\nb ||= 2\n"
    );
}

#[test]
fn exponent_and_rational_styles() {
    let src = "a ** b\nc**d\nx = y / 3r\nz = 1 / 3r\n";
    let (offenses, corrected) = run(src.as_bytes(), DEFAULTS);
    // `int / rational` is a rational literal: never checked.
    assert_eq!(
        offenses,
        vec![
            (1, 3, 2, detected("**"), true),
            (3, 7, 1, detected("/"), true)
        ]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "a**b\nc**d\nx = y/3r\nz = 1 / 3r\n"
    );
    let opts = "  Enabled: true\n  EnforcedStyleForExponentOperator: space\n  \
                EnforcedStyleForRationalLiterals: space\n";
    let (offenses, corrected) = run(src.as_bytes(), opts);
    assert_eq!(offenses, vec![(2, 2, 2, missing("**"), true)]);
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "a ** b\nc ** d\nx = y / 3r\nz = 1 / 3r\n"
    );
}

#[test]
fn setters_index_assignment_and_safe_navigation() {
    // `a[1]=2` is a setter `send`; `&.` calls are never checked.
    let src = "a.b=1\na[1]=2\na&.b=1\na&.+(1)\nx = a.+(b)\n";
    let (offenses, corrected) = run(src.as_bytes(), DEFAULTS);
    assert_eq!(
        offenses,
        vec![(1, 4, 1, missing("="), true), (2, 5, 1, missing("="), true)]
    );
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "a.b = 1\na[1] = 2\na&.b=1\na&.+(1)\nx = a.+(b)\n"
    );
}

#[test]
fn ternaries_pairs_rescue_class_and_patterns() {
    let src = "x = a ? 1 :2\nh = {a => 1, b=>2}\nbegin\nrescue E=>e\nend\nclass A<B; end\n\
               class <<self; end\ncase x\nin Integer=>n then 1\nin Float|String then 2\nend\nx=>y\n";
    let (offenses, _) = run(src.as_bytes(), DEFAULTS);
    let starts: Vec<(usize, usize, String)> =
        offenses.into_iter().map(|o| (o.0, o.1, o.3)).collect();
    assert_eq!(
        starts,
        vec![
            (1, 11, missing(":")),
            (2, 15, missing("=>")),
            (4, 9, missing("=>")),
            (6, 8, missing("<")),
            (7, 7, missing("<<")),
            (9, 11, missing("=>")),
            (10, 9, missing("|")),
            (12, 2, missing("=>")),
        ]
    );
}

#[test]
fn alignment() {
    let src = "a   = 1\nbb  = 2\nccc = 3\n\nx  = 1\nyy = 2\nfoo  = 1\n\
               h = {\n  1 =>  2,\n  11 => 3\n}\nv = a  + b\nw = cc + d\n";
    let (offenses, _) = run(src.as_bytes(), DEFAULTS);
    // `foo  = 1` lines up with nothing.
    assert_eq!(offenses, vec![(7, 6, 1, single("="), true)]);
    let (offenses, _) = run(
        src.as_bytes(),
        "  Enabled: true\n  AllowForAlignment: false\n",
    );
    // Extra space before an operator is then accepted (upstream returns
    // early); only extra space after one is reported.
    assert_eq!(offenses, vec![(9, 5, 2, single("=>"), true)]);
}

#[test]
fn newlines_comments_and_continuations() {
    let src = "x = a+\n  b\ny = a =  # c\n  1\nz = a +\\\n  b\nw = a\\\n  + b\n";
    let (offenses, corrected) = run(src.as_bytes(), DEFAULTS);
    assert_eq!(offenses, vec![(1, 6, 1, missing("+"), true)]);
    assert_eq!(
        String::from_utf8(corrected).unwrap(),
        "x = a +\n  b\ny = a =  # c\n  1\nz = a +\\\n  b\nw = a\\\n  + b\n"
    );
}

#[test]
fn crlf_and_multibyte() {
    let src = b"x = \"\xc3\xa9\"+1\r\ny = a+\r\n  b\r\n";
    let (offenses, corrected) = run(src, DEFAULTS);
    assert_eq!(
        offenses,
        vec![(1, 8, 1, missing("+"), true), (2, 6, 1, missing("+"), true)]
    );
    assert_eq!(
        corrected,
        b"x = \"\xc3\xa9\" + 1\r\ny = a +\n  b\r\n".to_vec()
    );
}

#[test]
fn force_equal_sign_alignment_inserts_after() {
    let dir_opts = "  Enabled: true\nLayout/ExtraSpacing:\n  ForceEqualSignAlignment: true\n";
    let (offenses, corrected) = run(b"a  =1\nb +=2\n", dir_opts);
    assert_eq!(
        offenses,
        vec![
            (1, 4, 1, missing("="), true),
            (2, 3, 2, missing("+="), true)
        ]
    );
    assert_eq!(corrected, b"a  = 1\nb += 2\n".to_vec());
}
