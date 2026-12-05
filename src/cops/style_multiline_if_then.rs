//! `Style/MultilineIfThen`, matched on Prism's AST.
//!
//! Upstream (`OnNormalIfUnless#on_if`) looks at every non-modifier,
//! non-ternary `if`/`unless`/`elsif` whose own `loc.begin` is a `then`
//! keyword, when the node spans several lines and the `then` is not on the
//! line where the `if` branch (the body run when the condition holds)
//! starts. In Prism each of those is an `IfNode`/`UnlessNode` with a
//! `then_keyword_loc` (an `elsif` is a nested `IfNode`). Prism gives an
//! `elsif` without a `then` its parent's, which lies before the `elsif`;
//! upstream's `own_then?` drops it, and so does this port (the Parser gem
//! gives such an `elsif` no `loc.begin` at all).
//!
//! `multiline?` reads the Parser node's expression: an `if`/`unless` ends at
//! its `end`; an `elsif` (no `end` of its own) ends where Parser's
//! `condition_map` ends it: the else body, else the `else` keyword, else the
//! body, else the `then`, else the condition (a following `elsif` ends where
//! that one does).
//!
//! The correction removes the `then` with the spaces and tabs, then the
//! newlines (a CRLF is one newline of the buffer), to its left
//! (`range_with_surrounding_space(side: :left)`).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{IfNode, Location, Node, StatementsNode, UnlessNode, Visit};

pub const COP_NAME: &str = "Style/MultilineIfThen";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&MultilineIfThen),
    notes: "zero diffs: spec corpus and real-world corpus",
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
        check(&file.source.raw, &file.parse.node())
    }
}

pub fn check(src: &[u8], root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        src,
        line_starts: line_starts(src),
        offenses: vec![],
    };
    v.visit(root);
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
        start: usize,
        last: usize,
        then: Location<'_>,
        body: Option<StatementsNode<'_>>,
    ) {
        // `own_then?`: Prism hands an `elsif` without a `then` its parent's.
        if then.as_slice() != b"then" || (then.start() as usize) < start {
            return;
        }
        if self.line(start) == self.line(last) {
            return;
        }
        let (then_begin, then_end) = (then.start() as usize, then.end() as usize);
        if self.body_line(body) == Some(self.line(then_begin)) {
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

/// The end of the Parser expression of an `elsif` (see the module docs).
fn elsif_end(node: &IfNode<'_>) -> usize {
    match node.subsequent() {
        Some(sub) => {
            if let Some(e) = sub.as_else_node() {
                match e.statements() {
                    Some(st) => st.location().end() as usize,
                    None => e.else_keyword_loc().end() as usize,
                }
            } else if let Some(i) = sub.as_if_node() {
                elsif_end(&i)
            } else {
                sub.location().end() as usize
            }
        }
        None => match (node.statements(), own_then(node)) {
            (Some(st), _) => st.location().end() as usize,
            (None, Some(t)) => t.end() as usize,
            (None, None) => node.predicate().location().end() as usize,
        },
    }
}

/// The node's own `then_keyword_loc` (see `own_then?` upstream).
fn own_then<'pr>(node: &IfNode<'pr>) -> Option<Location<'pr>> {
    let then = node.then_keyword_loc()?;
    let start = node.if_keyword_loc().map_or(0, |k| k.start());
    (then.start() >= start).then_some(then)
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        if let (Some(kw), Some(then)) = (node.if_keyword_loc(), node.then_keyword_loc()) {
            let keyword = kw.as_slice();
            let start = kw.start() as usize;
            let last = if keyword == b"elsif" {
                Some(elsif_end(node))
            } else {
                // A modifier `if` has no `then`, so this is a normal `if`.
                node.end_keyword_loc().map(|e| e.end() as usize)
            };
            if let Some(last) = last {
                self.on_normal_if_unless(keyword, start, last, then, node.statements());
            }
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        if let (Some(then), Some(end)) = (node.then_keyword_loc(), node.end_keyword_loc()) {
            let kw = node.unless_keyword_loc();
            self.on_normal_if_unless(
                kw.as_slice(),
                kw.start() as usize,
                end.end() as usize,
                then,
                node.statements(),
            );
        }
        ruby_prism::visit_unless_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &result.node())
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
}
