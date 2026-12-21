//! `Style/MultilineIfThen`, matched on Prism's AST.
//!
//! Upstream (`OnNormalIfUnless#on_if`) looks at every non-modifier,
//! non-ternary `if`/`unless`/`elsif` whose own `loc.begin` is a `then`
//! keyword, when the node spans several lines and the `then` is not on the
//! line where the `if` branch (the body run when the condition holds)
//! starts. In Prism each of those is an `IfNode`/`UnlessNode` with a
//! `then_keyword_loc` (an `elsif` is a nested `IfNode`).
//!
//! `multiline?` and `own_then?` read the node's expression: an
//! `if`/`unless` runs from its keyword to its `end`; an `elsif` (no `end` of
//! its own) is its keyword joined with where `condition_map` ends it: the
//! else branch (a following `elsif`'s expression, or the `else` body), else
//! the `else` keyword, else the body, else the `begin` token, else the
//! condition.
//!
//! The `begin` token depends on the parser engine. The Parser gem gives an
//! `elsif` without a `then` none. Prism (`parser_prism`, Ruby 3.3+) gives it
//! the previous branch's `then`, which lies before the `elsif`; the
//! translator's `condition_map` then joins the keyword with that `then` when
//! the `elsif` has no body and no else branch, so the expression contains
//! the borrowed `then`, `own_then?` holds, and upstream reports (and
//! removes) the earlier branch's `then` with an `elsif` message. The port
//! reproduces that, and drops a second offense at a range already reported
//! (`current_offense_locations`), as when the `if` itself reported it.
//!
//! The correction removes the `then` with the spaces and tabs, then the
//! newlines (a CRLF is one newline of the buffer), to its left
//! (`range_with_surrounding_space(side: :left)`).

use super::nodes::Kind;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{IfNode, Location, StatementsNode, UnlessNode};

pub const COP_NAME: &str = "Style/MultilineIfThen";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineIfThen),
    notes: "verified 0 diffs: spec corpus, 5 default repos, TargetRubyVersion 2.7/3.4 (Parser/Prism) on rails/mastodon/sinatra, edge files (CRLF, BOM, multibyte, tabs, heredoc, comments, Prism borrowed elsif then), acdiff -a/-A",
};

pub struct MultilineIfThen;

struct Configured;

impl super::NativeCop for MultilineIfThen {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let prism = file.config.parser_engine() != "parser_whitequark";
        check(&file.source.raw, file.nodes(), prism)
    }
}

pub fn check(src: &[u8], nodes: &super::nodes::NodeIndex<'_>, prism: bool) -> Vec<Offense> {
    let mut v = Checker {
        src,
        prism,
        line_starts: line_starts(src),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]) {
        let node = nodes.node(id);
        if let Some(n) = node.as_if_node() {
            v.on_if(&n);
        } else if let Some(n) = node.as_unless_node() {
            v.on_unless(&n);
        }
    }
    v.offenses
}

/// Byte offsets where each line starts (a CRLF ends a line at its `\n`, as
/// the buffer's normalized source does).
fn line_starts(src: &[u8]) -> Vec<usize> {
    let mut starts = vec![0];
    starts.extend(
        src.iter()
            .enumerate()
            .filter(|(_, b)| **b == b'\n')
            .map(|(i, _)| i + 1),
    );
    starts
}

struct Checker<'a> {
    src: &'a [u8],
    /// The Prism translator builds the AST (its `elsif` `begin` tokens).
    prism: bool,
    line_starts: Vec<usize>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        match self.line_starts.binary_search(&byte) {
            Ok(i) => i,
            Err(i) => i - 1,
        }
    }

    /// The line where the `if` branch starts, if there is one.
    fn body_line(&self, body: Option<StatementsNode<'_>>) -> Option<usize> {
        let body = body?;
        let first = body.body().iter().next()?;
        Some(self.line(first.location().start() as usize))
    }

    /// `node.multiline? && node.loc.begin.line != node.if_branch&.loc&.line`,
    /// then the offense.
    fn on_normal_if_unless(
        &mut self,
        keyword: &[u8],
        (start, last): (usize, usize),
        then: Location<'_>,
        body: Option<StatementsNode<'_>>,
    ) {
        let (then_begin, then_end) = (then.start() as usize, then.end() as usize);
        // `own_then?`: `then?` and the expression contains it.
        if then.as_slice() != b"then" || then_begin < start || then_end > last {
            return;
        }
        if self.line(start) == self.line(last) {
            return;
        }
        if self.body_line(body) == Some(self.line(then_begin)) {
            return;
        }
        // `current_offense_locations`.
        if self
            .offenses
            .iter()
            .any(|o| o.begin == then_begin && o.end == then_end)
        {
            return;
        }
        let s = self.src;
        let mut b = then_begin;
        while b > 0 && matches!(s[b - 1], b' ' | b'\t') {
            b -= 1;
        }
        while b > 0 && s[b - 1] == b'\n' {
            b -= 1;
            if b > 0 && s[b - 1] == b'\r' {
                b -= 1;
            }
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Do not use `then` for multi-line `{}`.",
                String::from_utf8_lossy(keyword)
            ),
            begin: then_begin,
            end: then_end,
            correctable: true,
            edits: vec![Edit {
                begin: b,
                end: then_end,
                replacement: Vec::new(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

fn range(loc: Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// The expression of an `elsif`: `condition_map`'s `keyword.join(end_l)`
/// (see the module docs).
fn elsif_range(node: &IfNode<'_>, prism: bool) -> (usize, usize) {
    let kw = range(node.if_keyword_loc().expect("an elsif has a keyword"));
    let begin_t = if prism {
        node.then_keyword_loc()
    } else {
        own_then(node)
    };
    let end_l = match node.subsequent() {
        Some(sub) => {
            if let Some(e) = sub.as_else_node() {
                match e.statements() {
                    Some(st) => range(st.location()),
                    None => range(e.else_keyword_loc()),
                }
            } else if let Some(i) = sub.as_if_node() {
                elsif_range(&i, prism)
            } else {
                range(sub.location())
            }
        }
        None => match (node.statements(), begin_t) {
            (Some(st), _) => range(st.location()),
            (None, Some(t)) => range(t),
            (None, None) => range(node.predicate().location()),
        },
    };
    (kw.0.min(end_l.0), kw.1.max(end_l.1))
}

/// The node's own `then_keyword_loc`: the Parser gem's `loc.begin`.
fn own_then<'pr>(node: &IfNode<'pr>) -> Option<Location<'pr>> {
    let then = node.then_keyword_loc()?;
    let start = node.if_keyword_loc().map_or(0, |k| k.start());
    (then.start() >= start).then_some(then)
}

impl Checker<'_> {
    fn on_if<'pr>(&mut self, node: &IfNode<'pr>) {
        if let (Some(kw), Some(then)) = (node.if_keyword_loc(), node.then_keyword_loc()) {
            let keyword = kw.as_slice();
            let expr = if keyword == b"elsif" {
                Some(elsif_range(node, self.prism))
            } else {
                // A modifier `if` has no `then`, so this is a normal `if`.
                node.end_keyword_loc()
                    .map(|e| (kw.start() as usize, e.end() as usize))
            };
            if let Some(expr) = expr {
                self.on_normal_if_unless(keyword, expr, then, node.statements());
            }
        }
    }

    fn on_unless<'pr>(&mut self, node: &UnlessNode<'pr>) {
        if let (Some(then), Some(end)) = (node.then_keyword_loc(), node.end_keyword_loc()) {
            let kw = node.unless_keyword_loc();
            self.on_normal_if_unless(
                kw.as_slice(),
                (kw.start() as usize, end.end() as usize),
                then,
                node.statements(),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String, String)> {
        run_with(src, false)
    }

    fn run_with(src: &str, prism: bool) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(
            src.as_bytes(),
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            prism,
        )
        .into_iter()
        .map(|o| {
            let e = &o.edits[0];
            (
                src[o.begin..o.end].to_string(),
                o.message,
                src[e.begin..e.end].to_string(),
            )
        })
        .collect()
    }

    fn msg(kw: &str) -> String {
        format!("Do not use `then` for multi-line `{kw}`.")
    }

    #[test]
    fn offenses() {
        assert_eq!(
            run("if cond then\nend\n"),
            vec![("then".into(), msg("if"), " then".into())]
        );
        assert_eq!(
            run("unless cond then\n  a\nend\n"),
            vec![("then".into(), msg("unless"), " then".into())]
        );
        assert_eq!(
            run("if cond \t\n\r\nthen\n  a\nend\n"),
            vec![("then".into(), msg("if"), "\n\r\nthen".into())]
        );
        assert_eq!(
            run("if a then b\nelsif c then\n  d\nend\n"),
            vec![("then".into(), msg("elsif"), " then".into())]
        );
        assert_eq!(
            run("if a then b\nelsif c\nthen\nend\n"),
            vec![("then".into(), msg("elsif"), "\nthen".into())]
        );
    }

    #[test]
    fn no_offenses() {
        assert!(run("if cond then a\nelsif cond then b\nend\n").is_empty());
        assert!(run("if cond then a end\n").is_empty());
        assert!(run("if cond then end\n").is_empty());
        assert!(run("a if b\n").is_empty());
        assert!(run("a ? b : c\n").is_empty());
        assert!(run("if a;\n b\nend\n").is_empty());
        assert!(run("if a then b\nelsif c\n  d\nend\n").is_empty());
        assert!(run("if a then b\nelsif c then\nend\n").is_empty());
        assert!(run("if a then b\nelsif c\nend\n").is_empty());
        assert!(run("if a then\n  b\nelsif c\n  d\nend\n").len() == 1);
        assert!(run("if a\nthen b\nend\n").is_empty());
    }

    #[test]
    fn prism_borrowed_then() {
        // The `elsif` borrows the `if`'s `then`; its expression spans both.
        assert_eq!(
            run_with("if a then b\nelsif c\nend\n", true),
            vec![("then".into(), msg("elsif"), " then".into())]
        );
        // Reported once, by the `if`.
        assert_eq!(
            run_with("if a then\n  b\nelsif c\nend\n", true),
            vec![("then".into(), msg("if"), " then".into())]
        );
        assert!(run_with("if a then b\nelsif c\n  d\nend\n", true).is_empty());
        assert!(run_with("if a then b elsif c\nend\n", true).is_empty());
    }
}
