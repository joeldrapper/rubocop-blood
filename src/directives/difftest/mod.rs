//! Differential check against upstream's directive state.
//!
//! `DIRECTIVES_DIFF=<file.jsonl> cargo test directives::difftest -- --ignored --nocapture`
//! where the JSON lines come from `dump.rb` (`ruby dump.rb LIST OUT.jsonl`,
//! `TARGET=3.4` for Prism's translation layer, `MODE=bounds` for comments
//! and statement scopes only), which runs RuboCop 1.92.3's
//! `ProcessedSource#comment_config`, all default cops (with disable
//! comments ignored) and `Lint/RedundantCopDisableDirective` on each file,
//! with the default configuration. Each record: `path`, `comments`
//! (`[line, col, text]`), `comment_only` (lines), `bounds` (`[line, begin,
//! end]` for `statement_scope_after(line - 1)`), and in full mode `ranges`,
//! `detached`, `opt_in`, `extra`, `raw` offenses (`[cop, line, col,
//! last_line, last_col, disabled]`), `redundant` (`[message, line, col,
//! last_line, last_col, status]`) and `corrected` (source after the pass's
//! corrections).
//!
//! Inputs used so far: the `<<~RUBY` sources of upstream's
//! comment_config_spec.rb, directive_comment_spec.rb and
//! redundant_cop_disable_directive_spec.rb (`extract.rb`), the corpus files
//! containing `rubocop:`, random corpus files (`MODE=bounds`), and
//! `fixtures/` (CRLF, BOM, multibyte, next-statement directives, quirks).
//! `gen_cops.rb` regenerates `../cops_1_92_3.tsv`.

use super::*;
use crate::offense::{Offense, Severity};
use serde_json::Value;

/// Byte offset of a Parser (1-based line, character column) position.
pub(super) fn byte_of(src: &[u8], line_starts: &[usize], line: i64, col: i64) -> usize {
    let start = line_starts[(line - 1) as usize];
    let mut pos = start;
    let mut n = 0;
    while n < col && pos < src.len() {
        if src[pos] == b'\r' && src.get(pos + 1) == Some(&b'\n') {
            pos += 1;
            continue;
        }
        let ch_len = match src[pos] {
            b if b < 0x80 => 1,
            b if b >= 0xF0 => 4,
            b if b >= 0xE0 => 3,
            b if b >= 0xC0 => 2,
            _ => 1,
        };
        pos += ch_len;
        n += 1;
    }
    pos
}

fn line_col(src: &[u8], line_starts: &[usize], byte: usize) -> (i64, i64) {
    let line = match line_starts.binary_search(&byte) {
        Ok(i) => i,
        Err(i) => i - 1,
    };
    let seg = &src[line_starts[line]..byte];
    let crs = seg.windows(2).filter(|w| w == b"\r\n").count();
    let chars = seg.iter().filter(|b| (**b & 0xC0) != 0x80).count() - crs;
    (line as i64 + 1, chars as i64)
}

fn inf(v: &Value) -> i64 {
    match v {
        Value::String(s) if s == "inf" => POS_INF,
        Value::String(s) if s == "-inf" => NEG_INF,
        v => v.as_i64().unwrap_or(0),
    }
}

fn apply_edits(src: &[u8], edits: &[crate::offense::Edit]) -> Vec<u8> {
    let mut edits: Vec<_> = edits.to_vec();
    edits.sort_by_key(|e| (e.begin, e.end));
    // Merge overlapping deletions (TreeRewriter accepts crossing deletions).
    let mut merged: Vec<crate::offense::Edit> = Vec::new();
    for e in edits {
        if let Some(last) = merged.last_mut()
            && e.begin < last.end
            && e.replacement.is_empty()
            && last.replacement.is_empty()
        {
            last.end = last.end.max(e.end);
            continue;
        }
        merged.push(e);
    }
    let mut out = src.to_vec();
    for e in merged.iter().rev() {
        out.splice(e.begin..e.end, e.replacement.iter().copied());
    }
    out
}

#[test]
#[ignore]
fn differential() {
    let Ok(input) = std::env::var("DIRECTIVES_DIFF") else {
        eprintln!("set DIRECTIVES_DIFF");
        return;
    };
    let reg = CopIndex::rubocop_1_92_3();
    let cfg = StaticConfig::rubocop_1_92_3();
    let text = std::fs::read_to_string(input).expect("read input");
    let mut stats = std::collections::BTreeMap::<&str, (usize, usize)>::new();
    let mut check = |what: &'static str, ok: bool, path: &str, detail: String| {
        let e = stats.entry(what).or_default();
        e.0 += 1;
        if !ok {
            e.1 += 1;
            if e.1 <= 8 {
                println!("MISMATCH {what} {path}: {detail}");
            }
        }
    };
    for rec in text.lines() {
        let rec: Value = serde_json::from_str(rec).expect("json");
        let path = rec["path"].as_str().unwrap_or_default().to_string();
        if let Some(err) = rec.get("error") {
            println!("upstream error {path}: {err}");
            continue;
        }
        if !rec["valid"].as_bool().unwrap_or(true) {
            // Only `Lint/Syntax` reports on such files, and the Parser gem's
            // comment list is cut short where it gave up.
            check("skipped (syntax error)", true, &path, String::new());
            continue;
        }
        let src = std::fs::read(&path).expect("read source");
        let mut line_starts = vec![0];
        for (i, b) in src.iter().enumerate() {
            if *b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        let parse = ruby_prism::parse(&src);
        let cmts = comments(&parse);

        // Comments.
        let mine: Vec<Value> = cmts
            .iter()
            .map(|c| {
                let (l, col) = line_col(&src, &line_starts, c.begin);
                let t = String::from_utf8_lossy(c.text(&src)).replace("\r\n", "\n");
                serde_json::json!([l, col, t])
            })
            .collect();
        let theirs = rec["comments"].as_array().cloned().unwrap_or_default();
        check(
            "comments",
            mine == theirs,
            &path,
            format!("{} vs {}", mine.len(), theirs.len()),
        );

        let cc = match CommentConfig::new(&src, &parse, &cmts, &path, &reg, &cfg) {
            Ok(cc) => cc,
            Err(e) => {
                check("build", false, &path, e.message);
                continue;
            }
        };

        // Comment-only lines that matter: comment lines, and lines after a
        // comment-only line.
        let only: Vec<i64> = rec["comment_only"]
            .as_array()
            .map(|a| a.iter().filter_map(Value::as_i64).collect())
            .unwrap_or_default();
        let lines = rec["lines"].as_i64().unwrap_or(0);
        let comment_lines: std::collections::HashSet<i64> =
            theirs.iter().filter_map(|c| c[0].as_i64()).collect();
        let mut bad = vec![];
        for l in 1..=lines {
            if !(comment_lines.contains(&l) || only.contains(&(l - 1))) {
                continue;
            }
            let up = only.contains(&l);
            if up != cc.lines.comment_only_line(l) {
                bad.push(l);
            }
        }
        check(
            "comment_only",
            bad.is_empty(),
            &path,
            format!("lines {bad:?}"),
        );

        if let Some(bounds) = rec.get("bounds").and_then(Value::as_array) {
            let mut bad = vec![];
            for b in bounds {
                let l = b[0].as_i64().unwrap_or(0);
                // Only lines after a comment can follow a directive.
                if !comment_lines.contains(&(l - 1)) {
                    continue;
                }
                let want = (b[1].as_i64().unwrap_or(0), b[2].as_i64().unwrap_or(0));
                let got = cc.statement_scope_for_test(Some(&parse), l - 1);
                if got != Some(want) {
                    bad.push(format!("{l}: {want:?} got {got:?}"));
                }
            }
            check("bounds", bad.is_empty(), &path, bad.join("; "));
        }

        let Some(ranges) = rec.get("ranges").and_then(Value::as_array) else {
            continue;
        };
        let mine: Vec<(String, Vec<(i64, i64)>)> = cc
            .cop_disabled_line_ranges()
            .iter()
            .map(|(c, rs)| (c.clone(), rs.iter().map(|r| (r.begin, r.end)).collect()))
            .collect();
        let theirs: Vec<(String, Vec<(i64, i64)>)> = ranges
            .iter()
            .map(|e| {
                let rs = e[1]
                    .as_array()
                    .map(|a| a.iter().map(|r| (inf(&r[0]), inf(&r[1]))).collect())
                    .unwrap_or_default();
                (e[0].as_str().unwrap_or_default().to_string(), rs)
            })
            .collect();
        let detail = {
            let diff: Vec<String> = theirs
                .iter()
                .filter(|t| !mine.contains(t))
                .map(|t| format!("want {t:?} got {:?}", mine.iter().find(|m| m.0 == t.0)))
                .chain(
                    mine.iter()
                        .filter(|m| !theirs.iter().any(|t| t.0 == m.0))
                        .map(|m| format!("extra {m:?}")),
                )
                .take(3)
                .collect();
            diff.join("; ")
        };
        check("ranges", mine == theirs, &path, detail);

        let detached: Vec<i64> = cc
            .detached_next_directives()
            .iter()
            .map(|&i| cc.directives()[i].line)
            .collect();
        let want: Vec<i64> = rec["detached"]
            .as_array()
            .map(|a| a.iter().filter_map(Value::as_i64).collect())
            .unwrap_or_default();
        check(
            "detached",
            detached == want,
            &path,
            format!("{detached:?} vs {want:?}"),
        );

        let mut opt: Vec<String> = cc.opt_in_cops().iter().cloned().collect();
        opt.sort();
        let want: Vec<String> = rec["opt_in"]
            .as_array()
            .map(|a| {
                a.iter()
                    .filter_map(|v| v.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default();
        check("opt_in", opt == want, &path, format!("{opt:?} vs {want:?}"));

        let extra: Vec<Value> = cc
            .extra_enabled_comments()
            .iter()
            .map(|(c, names)| serde_json::json!([cc.lines.line_of(c.begin), names]))
            .collect();
        let want = rec["extra"].as_array().cloned().unwrap_or_default();
        check(
            "extra",
            extra == want,
            &path,
            format!("{extra:?} vs {want:?}"),
        );

        // Raw offenses: disabled flags.
        let raw: Vec<Offense> = rec["raw"]
            .as_array()
            .map(|a| {
                a.iter()
                    .map(|o| Offense {
                        cop_name: o[0].as_str().unwrap_or_default().to_string(),
                        severity: Severity::Convention,
                        message: String::new(),
                        begin: byte_of(
                            &src,
                            &line_starts,
                            o[1].as_i64().unwrap_or(1),
                            o[2].as_i64().unwrap_or(0),
                        ),
                        end: byte_of(
                            &src,
                            &line_starts,
                            o[3].as_i64().unwrap_or(1),
                            o[4].as_i64().unwrap_or(0),
                        ),
                        correctable: false,
                        edits: vec![],
                        ..Default::default()
                    })
                    .collect()
            })
            .unwrap_or_default();
        let flags: Vec<bool> = rec["raw"]
            .as_array()
            .map(|a| a.iter().map(|o| o[5].as_bool().unwrap_or(false)).collect())
            .unwrap_or_default();
        let bad: Vec<String> = raw
            .iter()
            .zip(&flags)
            .filter(|(o, f)| cc.offense_disabled(&o.cop_name, o.begin, o.end) != **f)
            .map(|(o, f)| {
                format!(
                    "{} at {:?} upstream disabled={f}",
                    o.cop_name,
                    line_col(&src, &line_starts, o.begin)
                )
            })
            .collect();
        check("disabled", bad.is_empty(), &path, bad.join("; "));

        // The redundant-directive pass.
        let opts = RedundantOptions::default();
        // The harness runs the cop on every file; `on_new_investigation`
        // only runs on valid syntax.
        let res = if rec["valid"].as_bool().unwrap_or(true) {
            redundant_disables(&src, &cc, &reg, &cfg, &opts, &raw)
        } else {
            RedundantResult::default()
        };
        if let Some(e) = &res.error {
            check("redundant_error", false, &path, e.clone());
        }
        let mine: Vec<Value> = res
            .offenses
            .iter()
            .map(|o| {
                let (l, c) = line_col(&src, &line_starts, o.offense.begin);
                let (ll, lc) = line_col(&src, &line_starts, o.offense.end);
                serde_json::json!([o.offense.message, l, c, ll, lc, o.disabled])
            })
            .collect();
        let theirs: Vec<Value> = rec["redundant"]
            .as_array()
            .map(|a| {
                a.iter()
                    .map(|o| {
                        let mut v = o.as_array().cloned().unwrap_or_default();
                        // Upstream's messages are annotated with the cop name.
                        if let Some(Value::String(m)) = v.first_mut() {
                            *m = m
                                .trim_start_matches("Lint/RedundantCopDisableDirective: ")
                                .to_string();
                        }
                        let disabled = v.pop().and_then(|s| s.as_str().map(|s| s == "disabled"));
                        v.push(Value::Bool(disabled.unwrap_or(false)));
                        Value::Array(v)
                    })
                    .collect()
            })
            .unwrap_or_default();
        check(
            "redundant",
            mine == theirs,
            &path,
            format!("\n  mine   {mine:?}\n  theirs {theirs:?}"),
        );

        let edits: Vec<crate::offense::Edit> = res
            .offenses
            .iter()
            .filter(|o| !o.disabled)
            .flat_map(|o| o.offense.edits.clone())
            .collect();
        let corrected = String::from_utf8_lossy(&apply_edits(&src, &edits)).replace("\r\n", "\n");
        let want = rec["corrected"]
            .as_str()
            .map(str::to_string)
            .unwrap_or_else(|| String::from_utf8_lossy(&src).replace("\r\n", "\n"));
        check(
            "corrected",
            corrected == want,
            &path,
            format!("\n--- mine\n{corrected}\n--- theirs\n{want}"),
        );
    }
    for (what, (n, bad)) in &stats {
        println!("{what}: {n} checked, {bad} mismatches");
    }
}
