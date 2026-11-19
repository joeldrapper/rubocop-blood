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
        ..Default::default()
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
                fixed.splice(e.begin..e.end, e.replacement.iter().copied());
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

#[test]
fn ambiguous_bare_name_is_an_error() {
    let src = "x = 1 # rubocop:disable MultipleComparison\n";
    let parse = ruby_prism::parse(src.as_bytes());
    let comments = comments(&parse);
    let reg = CopIndex::rubocop_1_92_3();
    let cfg = StaticConfig::rubocop_1_92_3();
    let err = CommentConfig::new(src.as_bytes(), &parse, &comments, "/p/t.rb", &reg, &cfg)
        .err()
        .expect("error");
    assert_eq!(
        err.message,
        "Ambiguous cop name `MultipleComparison` used in /p/t.rb needs department qualifier. \
         Did you mean Lint/MultipleComparison or Style/MultipleComparison?"
    );
}

#[test]
fn bare_names_warn_and_syntax_quirk() {
    // As upstream prints for this file: one warning per lookup.
    let src = "x = 1 # rubocop:disable LineLength, line_length\n\
               # rubocop:disable Syntax\n\
               # rubocop:enable Syntax\n";
    let cc = build(src, &StaticConfig::rubocop_1_92_3());
    let w = "Run `rubocop -a --only Migration/DepartmentName` to fix.";
    assert_eq!(
        cc.warnings(),
        [
            format!("no department given for LineLength. {w}"),
            format!("no department given for Syntax. {w}"),
            format!("no department given for Syntax. {w}"),
        ]
    );
    // `Syntax` resolves to Lint/Syntax, which a qualified name can't disable.
    assert!(!cc.cop_enabled_at_line("Lint/Syntax", 1));
    assert!(!cc.cop_enabled_at_line("Layout/LineLength", 0));
}

#[test]
fn no_rubocop_in_source_means_no_ranges() {
    let cc = build("x = 1 # nothing here\n", &StaticConfig::rubocop_1_92_3());
    assert!(cc.cop_disabled_line_ranges().is_empty());
    // A config-disabled cop is not reported as disabled either.
    assert!(cc.cop_enabled_at_line("Style/Copyright", 0));
}

#[test]
fn redundant_pass_conditions() {
    let src = "x = 1 # rubocop:disable Style/For\n";
    let mut cfg = StaticConfig::rubocop_1_92_3();
    let cc = build(src, &cfg);
    let opts = RedundantOptions::default();
    assert!(redundant_check_runs(&cc, &cfg, &opts, true));
    assert!(!redundant_check_runs(&cc, &cfg, &opts, false));
    let only = RedundantOptions {
        only: true,
        ..RedundantOptions::default()
    };
    assert!(!redundant_check_runs(&cc, &cfg, &only, true));
    let except = RedundantOptions {
        except: Some(vec!["Lint".to_string()]),
        ..RedundantOptions::default()
    };
    assert!(!redundant_check_runs(&cc, &cfg, &except, true));
    cfg.set_enabled("Lint/RedundantCopDisableDirective", "false");
    assert!(!redundant_check_runs(&cc, &cfg, &opts, true));
    // An enable directive opts the cop back in.
    let src =
        "# rubocop:enable Lint/RedundantCopDisableDirective\nx = 1 # rubocop:disable Style/For\n";
    let cc = build(src, &cfg);
    assert!(redundant_check_runs(&cc, &cfg, &opts, true));
}

#[test]
fn redundant_crlf_correction() {
    let src = "# rubocop:disable Style/For\r\nx = 1 # rubocop:disable Style/NumericLiterals\r\n";
    let r = redundant(src, &[]);
    assert_eq!(r.len(), 2);
    assert_eq!(r[0].1, "x = 1 # rubocop:disable Style/NumericLiterals\r\n");
    assert_eq!(r[1].1, "# rubocop:disable Style/For\r\nx = 1\r\n");
}
