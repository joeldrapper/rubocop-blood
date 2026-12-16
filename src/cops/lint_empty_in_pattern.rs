//! `Lint/EmptyInPattern`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_case_match` and flags every
//! `in_pattern` branch whose body is nil, unless `AllowComments` finds a
//! comment (and no `# rubocop:disable` of the cop) in `CommentsHelp`'s line
//! range. It never corrects. Parser-vs-Prism mapping:
//!
//! * A Parser `case_match` is Prism's `CaseMatchNode`; its `in_pattern`s are
//!   the `InNode`s, whose body is nil when `statements` is absent or empty.
//! * The offense is the `in_pattern`'s expression: `keyword_map` joins the
//!   `in` keyword with the last of pattern/guard, so a `then` is not part of
//!   it. Prism wraps a guarded pattern in a modifier `IfNode`/`UnlessNode`
//!   ending where the guard ends, so the end is the pattern node's end.
//! * `find_end_line` (no `if`/block branch applies) takes the right
//!   sibling's first line: the next `in`, else the `else` body (an
//!   `empty_else` at the `else` keyword when the body is empty, otherwise
//!   the body's first statement, so comments between `else` and that
//!   statement count); for the last branch without `else`, the `end`
//!   keyword's line. The range is `in`'s line up to that line, exclusive.

use super::util::{line0, offense};
use crate::config::value::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::{CaseMatchNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/EmptyInPattern";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyInPattern),
    notes: "0 diffs (native-confirmed) on the spec corpus, the 5 repos (own and default config), \
            `AllowComments: false` on the default repos, and edge files (guards, `then`, \
            unbracketed array/hash/find patterns, trailing comma, `else` with and without \
            body, `=begin` comments, disable directives, one-line `case`, CRLF, BOM, \
            ISO-8859-1 magic encoding) at TargetRubyVersion 2.7 (also the fallback) and 3.4 \
            and with `ParserEngine: parser_prism`, under both `AllowComments` values; \
            never corrects; a `ParserEngine` other than `parser_whitequark`/`parser_prism` \
            goes to the bridge",
};

pub struct EmptyInPattern;

struct Settings {
    allow_comments: bool,
}

impl super::NativeCop for EmptyInPattern {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let engine = config.parser_engine();
        if engine != "parser_prism" && engine != "parser_whitequark" {
            return Err("unsupported ParserEngine".into());
        }
        Ok(Box::new(Settings {
            allow_comments: cop_config.get("AllowComments").is_some_and(Value::truthy),
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            allow_comments: self.allow_comments,
            comment_lines: if self.allow_comments {
                file.parse
                    .comments()
                    .map(|c| line0(file.source, c.location().start() as usize))
                    .collect()
            } else {
                HashSet::new()
            },
            out: vec![],
        };
        w.visit(&file.parse.node());
        w.out
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    allow_comments: bool,
    /// 0-based first line of every comment (`comment_index`).
    comment_lines: HashSet<usize>,
    out: Vec<Offense>,
}

impl Walker<'_, '_> {
    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    fn on_case_match(&mut self, node: &CaseMatchNode<'_>) {
        let branches: Vec<_> = node
            .conditions()
            .iter()
            .filter_map(|n| n.as_in_node())
            .collect();
        for (i, branch) in branches.iter().enumerate() {
            if branch
                .statements()
                .is_some_and(|s| s.body().iter().next().is_some())
            {
                continue;
            }
            let begin = branch.in_keyword_loc().start() as usize;
            let end = branch.pattern().location().end() as usize;
            if self.allow_comments {
                // `find_end_line`: the right sibling's line, else the `end`.
                let end_byte = if let Some(next) = branches.get(i + 1) {
                    next.in_keyword_loc().start()
                } else if let Some(e) = node.else_clause() {
                    match e.statements().and_then(|s| s.body().iter().next()) {
                        Some(first) => first.location().start(),
                        None => e.else_keyword_loc().start(),
                    }
                } else {
                    node.end_keyword_loc().start()
                } as usize;
                if self.has_comments(self.line(begin), self.line(end_byte)) {
                    continue;
                }
            }
            self.out.push(offense(
                COP_NAME,
                Severity::Warning,
                "Avoid `in` branches without a body.".to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    /// `contains_comments?(node) && !comments_contain_disables?(node, name)`
    /// for the 0-based line range `start...end`.
    fn has_comments(&self, start: usize, end: usize) -> bool {
        if !(start..end).any(|l| self.comment_lines.contains(&l)) {
            return false;
        }
        // Lines 1-based; the node's range is exclusive, a directive's inclusive.
        let (s, e) = (start as i64 + 1, end as i64 + 1);
        let disabled = self
            .file
            .comment_config
            .and_then(|cc| cc.disabled_ranges_for(COP_NAME))
            .is_some_and(|ranges| {
                ranges.iter().any(|r| {
                    let (a, b) = (r.begin, r.end);
                    (s < e && a <= s && b >= e - 1) || (a <= b && s <= a && b < e)
                })
            });
        !disabled
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_case_match_node(&mut self, node: &CaseMatchNode<'pr>) {
        self.on_case_match(node);
        ruby_prism::visit_case_match_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// The offense lines (1-based) for `src` under `.rubocop.yml` `options`
    /// (which must configure natively, or the runner would bridge the cop).
    fn lines(all_cops: &str, options: &str, src: &str) -> Vec<usize> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-empty-in-pattern-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  NewCops: disable\n{all_cops}{options}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop = EmptyInPattern
            .configure(&config.for_badge_owned(COP_NAME), &config)
            .expect("configures natively");
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let out = cop
            .investigate(&file)
            .into_iter()
            .map(|o| line0(&source, o.begin) + 1)
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        out
    }

    const SRC: &str = "case x\nin 1\n  # noop\nin 2\nend\n";

    #[test]
    fn configures_natively() {
        let v27 = "  TargetRubyVersion: 2.7\n";
        let prism = "  TargetRubyVersion: 3.4\n  ParserEngine: parser_prism\n";
        let on = "Lint/EmptyInPattern:\n  AllowComments: true\n";
        let off = "Lint/EmptyInPattern:\n  AllowComments: false\n";
        for all_cops in [v27, prism] {
            assert_eq!(lines(all_cops, "", SRC), [4]);
            assert_eq!(lines(all_cops, on, SRC), [4]);
            assert_eq!(lines(all_cops, off, SRC), [2, 4]);
        }
    }
}
