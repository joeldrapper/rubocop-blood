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
    status: super::Status::Ported,
    native: Some(&EmptyInPattern),
    notes: "a `ParserEngine` other than `parser_whitequark`/`parser_prism` goes to the bridge",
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
