//! `Lint/EmptyWhen`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every `when` branch of a `case` (not
//! `case ... in`) whose body is nil, unless `AllowComments` is truthy, the
//! `CommentsHelp#contains_comments?` line range holds a comment and
//! `comments_contain_disables?` is false. No autocorrect. Parser-vs-Prism
//! mapping:
//!
//! * `case` = CaseNode; `when` = WhenNode; nil body = no `statements`
//!   (`when x`, `when x then`, `when x;`).
//! * Offense range = Parser's `when` expression without a body: from the
//!   `when` keyword through the last condition (`then` excluded).
//! * `find_end_line(when)`: the right sibling's first line. That is the next
//!   WhenNode's keyword line, or, for the last `when`, the first line of the
//!   else body (its first statement; not the `else` keyword), or, when the
//!   `else` is missing or empty (nil sibling), the case's `end` line. The
//!   comment lines scanned are `when line ... end line` (exclusive), so the
//!   last `when` before an empty `else` also sees the comments of that
//!   `else`, as upstream does.
//! * `comments_contain_disables?`: the cop's disabled line ranges (inclusive,
//!   `i64::MIN/MAX` for infinities) against the exclusive `when` line range,
//!   with Ruby's `Range#cover?` semantics in both directions.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CaseNode, Visit};

pub const COP_NAME: &str = "Lint/EmptyWhen";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyWhen),
    notes: "0 diffs: spec corpus, 5 repos src+default, AllowComments: false variant, \
            edge cases (then/;/splat, else with comment-only/stmts, disable ranges, \
            heredoc, CRLF, multibyte, case-in). No autocorrect upstream.",
};

const MSG: &str = "Avoid `when` branches without a body.";

pub struct EmptyWhen;

pub struct Cfg {
    allow_comments: bool,
}

impl super::NativeCop for EmptyWhen {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allow_comments = cop_config.get("AllowComments").is_some_and(|v| v.truthy());
        Ok(Box::new(Cfg { allow_comments }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let lines = file.source.line_index();
        let comment_lines: Vec<i64> = file
            .parse
            .comments()
            .map(|c| lines.line_of(c.location().start() as usize) as i64 + 1)
            .collect();
        let mut w = Walker {
            cfg: self,
            file,
            comment_lines,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    /// 1-based line of every comment.
    comment_lines: Vec<i64>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    fn line(&self, byte: u32) -> i64 {
        self.file.source.line_index().line_of(byte as usize) as i64 + 1
    }

    fn check(&mut self, node: &CaseNode<'_>) {
        let whens: Vec<_> = node
            .conditions()
            .iter()
            .filter_map(|n| n.as_when_node())
            .collect();
        for (i, w) in whens.iter().enumerate() {
            if w.statements().is_some() {
                continue;
            }
            let begin = w.when_keyword_loc().start();
            let end = w
                .conditions()
                .iter()
                .last()
                .map_or(w.when_keyword_loc().end(), |c| c.location().end());
            let start_line = self.line(begin);
            let next = match whens.get(i + 1) {
                Some(n) => n.when_keyword_loc().start(),
                None => node
                    .else_clause()
                    .and_then(|e| e.statements())
                    .and_then(|s| s.body().iter().next())
                    .map_or(node.end_keyword_loc().start(), |s| s.location().start()),
            };
            let end_line = self.line(next);
            if self.cfg.allow_comments
                && self.contains_comments(start_line, end_line)
                && !self.comments_contain_disables(start_line, end_line)
            {
                continue;
            }
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin as usize,
                end as usize,
                None,
            ));
        }
    }

    fn contains_comments(&self, s: i64, e: i64) -> bool {
        self.comment_lines.iter().any(|&l| s <= l && l < e)
    }

    /// `disable_range.cover?(s...e) || (s...e).cover?(disable_range)`.
    fn comments_contain_disables(&self, s: i64, e: i64) -> bool {
        let Some(ranges) = self
            .file
            .comment_config
            .and_then(|cc| cc.disabled_ranges_for(COP_NAME))
        else {
            return false;
        };
        ranges.iter().any(|r| {
            let (a, b) = (r.begin, r.end);
            // (a..b).cover?(s...e): non-empty, a <= s, b >= max = e - 1.
            let outer = s < e && a <= s && b >= e - 1;
            // (s...e).cover?(a..b): non-empty, s <= a, b < e.
            let inner = a <= b && s <= a && b < e;
            outer || inner
        })
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        self.check(node);
        ruby_prism::visit_case_node(self, node);
    }
}
