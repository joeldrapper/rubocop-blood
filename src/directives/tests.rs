//! Cases from upstream's specs (comment_config_spec.rb,
//! redundant_cop_disable_directive_spec.rb), expected values checked
//! against `rubocop _1.92.3_`.

use super::*;
use crate::offense::Offense;

fn build(src: &str, cfg: &StaticConfig) -> CommentConfig {
    let parse = ruby_prism::parse(src.as_bytes());
    let comments = comments(&parse);
    let reg = CopIndex::rubocop_1_92_3();
    CommentConfig::new(src.as_bytes(), &parse, &comments, "t.rb", &reg, cfg)
        .expect("comment config")
}

/// 1-based lines on which `cop` is disabled.
fn disabled_lines(cc: &CommentConfig, cop: &str, n: usize) -> Vec<usize> {
    (0..n)
        .filter(|l| !cc.cop_enabled_at_line(cop, *l))
        .map(|l| l + 1)
        .collect()
}

#[test]
fn disable_enable_ranges() {
    let src = "# rubocop:disable Metrics/MethodLength with a comment why\n\
               def some_method\n  puts 'foo'\nend\n\
               # rubocop:enable Metrics/MethodLength\n\
               \n\
               # rubocop:disable all\n\
               some_method\n\
               # rubocop:enable all\n\
               # rubocop:disable Layout/LineLength\n\
               x = 1\n\
               y = 2 # rubocop:disable Style/NumericLiterals\n\
               # rubocop:enable Layout/LineLength\n";
    let cc = build(src, &StaticConfig::rubocop_1_92_3());
    assert_eq!(
        disabled_lines(&cc, "Metrics/MethodLength", 14),
        [1, 2, 3, 4, 5, 7, 8, 9]
    );
    assert_eq!(
        disabled_lines(&cc, "Layout/LineLength", 14),
        [7, 8, 9, 10, 11, 12, 13]
    );
    assert_eq!(
        disabled_lines(&cc, "Style/NumericLiterals", 14),
        [7, 8, 9, 12]
    );
    assert_eq!(disabled_lines(&cc, "Lint/Syntax", 14), Vec::<usize>::new());
}

#[test]
fn disable_next_scopes_to_statement() {
    let src = "# rubocop:disable-next Style/For -- why\n\
               foo(\n  1\n)\n\
               bar\n\
               # rubocop:disable-next Style/For\n\
               \n\
               baz\n";
    let cc = build(src, &StaticConfig::rubocop_1_92_3());
    assert_eq!(disabled_lines(&cc, "Style/For", 8), [2, 3, 4]);
    assert_eq!(cc.detached_next_directives(), [1]);
    let line2 = src.find("foo").unwrap();
    assert_eq!(
        cc.suppression_reason("Style/For", line2, line2 + 3)
            .as_deref(),
        Some("why")
    );
}

#[test]
fn enable_opts_in_config_disabled_cop() {
    let src = "# rubocop:enable Style/Copyright\nx = 1\n";
    let cc = build(src, &StaticConfig::rubocop_1_92_3());
    assert!(cc.cop_opted_in("Style/Copyright"));
    // Disabled in the config until the enable directive.
    assert_eq!(disabled_lines(&cc, "Style/Copyright", 2), [1]);
    assert!(cc.extra_enabled_comments().is_empty());
}

fn offense(src: &str, cop: &str, line: usize) -> Offense {
    let begin: usize = src.split_inclusive('\n').take(line - 1).map(str::len).sum();
    Offense {
        cop_name: cop.to_string(),
        severity: crate::offense::Severity::Convention,
        message: String::new(),
        begin,
        end: begin + 1,
        correctable: false,
        edits: vec![],
    }
}

fn redundant(src: &str, offenses: &[Offense]) -> Vec<(String, String)> {
    let cfg = StaticConfig::rubocop_1_92_3();
    let cc = build(src, &cfg);
    let reg = CopIndex::rubocop_1_92_3();
    let opts = RedundantOptions::default();
    assert!(redundant_check_runs(&cc, &cfg, &opts, true));
    let res = redundant_disables(src.as_bytes(), &cc, &reg, &cfg, &opts, offenses);
    assert_eq!(res.error, None);
    res.offenses
        .iter()
        .filter(|o| !o.disabled)
        .map(|o| {
            let mut fixed = src.as_bytes().to_vec();
            for e in o.offense.edits.iter().rev() {
                fixed.splice(e.begin..e.end, e.replacement.bytes());
            }
            (o.offense.message.clone(), String::from_utf8(fixed).unwrap())
        })
        .collect()
}

#[test]
fn redundant_whole_comment() {
    let src = "# rubocop:disable Layout/LineLength\nx = 1\n# rubocop:enable Layout/LineLength\n";
    let r = redundant(src, &[]);
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].0, "Unnecessary disabling of `Layout/LineLength`.");
    assert_eq!(r[0].1, "x = 1\n# rubocop:enable Layout/LineLength\n");
}

#[test]
fn redundant_some_cops_in_list() {
    let src = "x = 1 # rubocop:disable Style/NumericLiterals, Lint/UselessAssignment, Foo/Bar\n";
    let off = offense(src, "Lint/UselessAssignment", 1);
    let r = redundant(src, &[off]);
    let msgs: Vec<&str> = r.iter().map(|(m, _)| m.as_str()).collect();
    assert_eq!(
        msgs,
        [
            "Unnecessary disabling of `Style/NumericLiterals`.",
            "Unnecessary disabling of `Foo/Bar` (unknown cop)."
        ]
    );
    assert_eq!(
        r[0].1,
        "x = 1 # rubocop:disable Lint/UselessAssignment, Foo/Bar\n"
    );
}

#[test]
fn redundant_did_you_mean() {
    let src = "x = 1 # rubocop:disable Lint/LineLength\n";
    let r = redundant(src, &[]);
    assert_eq!(
        r[0].0,
        "Unnecessary disabling of `Lint/LineLength` (did you mean `Layout/LineLength`?)."
    );
    // Unknown cops are reported, not removed.
    assert_eq!(r[0].1, src);
}
