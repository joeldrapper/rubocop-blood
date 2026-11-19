//! Cases from upstream's specs (comment_config_spec.rb,
//! redundant_cop_disable_directive_spec.rb), expected values checked
//! against `rubocop _1.92.3_`.

use super::*;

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

