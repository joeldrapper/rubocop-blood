//! CLI-level differential check:
//!
//! `DIRECTIVES_CLI_RAW=raw.json DIRECTIVES_CLI_FINAL=final.json cargo test directives::difftest_cli -- --ignored --nocapture`
//!
//! `raw.json` is `rubocop _1.92.3_ --force-default-config --cache false
//! --format json --ignore-disable-comments FILES`, `final.json` the same run
//! without `--ignore-disable-comments`. The final offenses must be the raw
//! ones minus those disabled here, plus this pass's (with the same
//! correction edits).

use super::difftest::byte_of;
use super::*;
use crate::offense::{Offense, Severity};
use serde_json::Value;

/// Byte offset `chars` characters after `from` (a CRLF is one character).
fn advance_chars(src: &[u8], from: usize, chars: i64) -> usize {
    let mut pos = from;
    let mut n = 0;
    while n < chars && pos < src.len() {
        if src[pos] == b'\r' && src.get(pos + 1) == Some(&b'\n') {
            pos += 2;
        } else {
            pos += 1;
            while pos < src.len() && (src[pos] & 0xC0) == 0x80 {
                pos += 1;
            }
        }
        n += 1;
    }
    pos
}

/// Character offset in Parser's CRLF-normalized buffer of a byte offset.
fn char_pos(src: &[u8], byte: usize) -> i64 {
    let seg = &src[..byte];
    let crs = seg.windows(2).filter(|w| w == b"\r\n").count();
    (seg.iter().filter(|b| (**b & 0xC0) != 0x80).count() - crs) as i64
}

type Key = (String, usize, usize, String, Vec<(i64, i64, String)>);

#[test]
#[ignore]
fn cli_differential() {
    let (Ok(raw_path), Ok(final_path)) = (
        std::env::var("DIRECTIVES_CLI_RAW"),
        std::env::var("DIRECTIVES_CLI_FINAL"),
    ) else {
        eprintln!("set DIRECTIVES_CLI_RAW and DIRECTIVES_CLI_FINAL");
        return;
    };
    let load = |p: &str| -> Value {
        serde_json::from_str(&std::fs::read_to_string(p).expect("read")).expect("json")
    };
    let raw_json = load(&raw_path);
    let final_json = load(&final_path);
    let reg = CopIndex::rubocop_1_92_3();
    // The run's options and config, mirroring what upstream was given.
    let list = |var: &str| -> Option<Vec<String>> {
        std::env::var(var).ok().map(|v| {
            v.split(',')
                .filter(|s| !s.is_empty())
                .map(str::to_string)
                .collect()
        })
    };
    let mut cfg = StaticConfig::rubocop_1_92_3();
    let mut opts = RedundantOptions::default();
    if std::env::var("DIRECTIVES_CLI_DISABLED_BY_DEFAULT").is_ok() {
        for v in cfg.enabled.values_mut() {
            *v = "false".to_string();
        }
    }
    for set in list("DIRECTIVES_CLI_SET").unwrap_or_default() {
        if let Some((cop, value)) = set.split_once('=') {
            cfg.set_enabled(cop, value);
        }
    }
    if let Some(except) = list("DIRECTIVES_CLI_EXCEPT") {
        cfg.except = except.clone();
        opts.except = Some(except);
    }
    if let Some(only) = list("DIRECTIVES_CLI_ONLY") {
        cfg.only = only;
        opts.only = true;
    }
    // With `--ignore-disable-comments` (pass the raw run as both files),
    // nothing is disabled, the pass's own offenses included.
    opts.ignore_disable_comments = std::env::var("DIRECTIVES_CLI_IGNORE").is_ok();
    cfg.excluded = list("DIRECTIVES_CLI_EXCLUDED")
        .unwrap_or_default()
        .into_iter()
        .collect();
    let (mut files, mut bad_files, mut compared, mut redundant_seen) = (0, 0, 0, 0);
    let empty = vec![];
    let raw_files = raw_json["files"].as_array().unwrap_or(&empty);
    let final_files = final_json["files"].as_array().unwrap_or(&empty);
    for (rf, ff) in raw_files.iter().zip(final_files) {
        let path = rf["path"].as_str().unwrap_or_default();
        assert_eq!(path, ff["path"].as_str().unwrap_or_default());
        // Relative paths are relative to where upstream ran: the JSON's directory.
        let full = std::path::Path::new(&raw_path)
            .parent()
            .unwrap_or(std::path::Path::new("."))
            .join(path);
        let src = std::fs::read(&full).expect("read source");
        let mut line_starts = vec![0];
        for (i, b) in src.iter().enumerate() {
            if *b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        let to_offense = |o: &Value| -> Offense {
            let loc = &o["location"];
            let begin = byte_of(
                &src,
                &line_starts,
                loc["start_line"].as_i64().unwrap_or(1),
                loc["start_column"].as_i64().unwrap_or(1) - 1,
            );
            Offense {
                cop_name: o["cop_name"].as_str().unwrap_or_default().to_string(),
                severity: Severity::Convention,
                message: o["message"].as_str().unwrap_or_default().to_string(),
                begin,
                end: advance_chars(&src, begin, loc["length"].as_i64().unwrap_or(0)),
                correctable: false,
                edits: vec![],
                ..Default::default()
            }
        };
        let raw: Vec<Offense> = rf["offenses"]
            .as_array()
            .unwrap_or(&empty)
            .iter()
            .map(to_offense)
            .filter(|o| o.cop_name != "Lint/RedundantCopDisableDirective")
            .collect();
        let valid = !raw.iter().any(|o| o.cop_name == "Lint/Syntax");
        // `Exclude` of Lint/RedundantCopDisableDirective matching this file.
        let mut cfg = cfg.clone();
        if let Ok(name) = std::env::var("DIRECTIVES_CLI_EXCLUDED_FILE")
            && path.ends_with(&name)
        {
            cfg.excluded
                .insert("Lint/RedundantCopDisableDirective".to_string());
        }
        let parse = ruby_prism::parse(&src);
        let cmts = comments(&parse);
        let cc = CommentConfig::new(&src, &parse, &cmts, path, &reg, &cfg).expect("comment config");
        let key = |o: &Offense, edits: Vec<(i64, i64, String)>| -> Key {
            (o.cop_name.clone(), o.begin, o.end, o.message.clone(), edits)
        };
        let mut mine: Vec<Key> = raw
            .iter()
            .filter(|o| {
                opts.ignore_disable_comments || !cc.offense_disabled(&o.cop_name, o.begin, o.end)
            })
            .map(|o| key(o, vec![]))
            .collect();
        if redundant_check_runs(&cc, &cfg, &opts, valid) {
            let res = redundant_disables(&src, &cc, &reg, &cfg, &opts, &raw);
            assert_eq!(res.error, None);
            for o in res.offenses.iter().filter(|o| !o.disabled) {
                let edits = o
                    .offense
                    .edits
                    .iter()
                    .map(|e| {
                        (
                            char_pos(&src, e.begin),
                            char_pos(&src, e.end),
                            e.replacement_str().into_owned(),
                        )
                    })
                    .collect();
                mine.push(key(&o.offense, edits));
            }
        }
        let mut theirs: Vec<Key> = Vec::new();
        for o in ff["offenses"].as_array().unwrap_or(&empty) {
            let off = to_offense(o);
            let mut edits = vec![];
            if off.cop_name == "Lint/RedundantCopDisableDirective" {
                redundant_seen += 1;
                for e in o["correction"]["edits"].as_array().unwrap_or(&empty) {
                    edits.push((
                        e["begin_pos"].as_i64().unwrap_or(0),
                        e["end_pos"].as_i64().unwrap_or(0),
                        e["replacement"].as_str().unwrap_or_default().to_string(),
                    ));
                }
            }
            theirs.push(key(&off, edits));
        }
        mine.sort();
        theirs.sort();
        files += 1;
        compared += theirs.len();
        if mine != theirs {
            bad_files += 1;
            let only_mine: Vec<_> = mine
                .iter()
                .filter(|m| !theirs.contains(m))
                .take(4)
                .collect();
            let only_theirs: Vec<_> = theirs
                .iter()
                .filter(|t| !mine.contains(t))
                .take(4)
                .collect();
            println!(
                "MISMATCH {path}\n  only mine:   {only_mine:?}\n  only theirs: {only_theirs:?}"
            );
        }
    }
    println!(
        "{files} files, {compared} final offenses ({redundant_seen} redundant-directive), {bad_files} files differ"
    );
}
