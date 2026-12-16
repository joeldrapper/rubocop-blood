//! `Style/WhileUntilDo`, matched on Prism's AST.
//!
//! Upstream's `on_while`/`on_until` see Parser's `while`/`until` nodes:
//! the keyword and modifier forms (Prism's `WhileNode`/`UntilNode`), not
//! `begin ... end while` (`while_post`, Prism's begin-modifier flag), which
//! has no `do` anyway. The node must span several lines (`multiline?`: the
//! node's first and last lines differ) and its `loc.begin` must be `do`
//! (Prism's `do_keyword_loc`). It is accepted when the body starts on the
//! `do` line (`same_line?(node.loc.begin, node.body)`: the body's first
//! line, which for Parser's multi-statement `begin` is its first
//! statement's). The offense is the `do` keyword; the correction removes
//! from the end of the condition through `do`.

use super::util::{line0, offense};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node, StatementsNode, UntilNode, Visit, WhileNode};

pub const COP_NAME: &str = "Style/WhileUntilDo";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&WhileUntilDoCop),
    notes: "0 diffs (1.92.3): copdiff spec+10 repo dirs (15), difftest repos (12) and rubocop specs (9), -a/-A repos (12) and minicorpus (3), native autocorrect; scratch edge cases (49) at Ruby 2.7, 3.3, 3.4 prism/whitequark, AutoCorrect false/contextual, Severity, Exclude: CRLF, iso-8859-1, multibyte, heredoc and multi-line conditions, `\\`-continued `do`, comments after `do`, modifiers, `begin...end while`, numblock/itblock",
};

pub struct WhileUntilDoCop;

struct Configured;

impl super::NativeCop for WhileUntilDoCop {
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
        check(file.source, &file.parse.node())
    }
}

pub fn check(source: &SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'s> {
    source: &'s SourceFile,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn check_loop(
        &mut self,
        keyword: &str,
        whole: Location<'_>,
        do_loc: Option<Location<'_>>,
        predicate: Node<'_>,
        body: Option<StatementsNode<'_>>,
    ) {
        let src = self.source;
        // `node.multiline? && node.do?`
        let Some(do_loc) = do_loc else { return };
        if do_loc.as_slice() != b"do" {
            return;
        }
        if line0(src, whole.start() as usize) == line0(src, whole.end() as usize) {
            return;
        }
        // `same_line_body?`: the body's first line is the `do` line.
        let do_line = line0(src, do_loc.start() as usize);
        if let Some(first) = body.and_then(|b| b.body().iter().next())
            && line0(src, first.location().start() as usize) == do_line
        {
            return;
        }
        let cond_end = predicate.location().end() as usize;
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Do not use `do` with multi-line `{keyword}`."),
            do_loc.start() as usize,
            do_loc.end() as usize,
            Some(vec![Edit {
                begin: cond_end,
                end: do_loc.end() as usize,
                replacement: vec![],
                replacement_json: None,
            }]),
        ));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        if !node.is_begin_modifier() {
            self.check_loop(
                "while",
                node.location(),
                node.do_keyword_loc(),
                node.predicate(),
                node.statements(),
            );
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        if !node.is_begin_modifier() {
            self.check_loop(
                "until",
                node.location(),
                node.do_keyword_loc(),
                node.predicate(),
                node.statements(),
            );
        }
        ruby_prism::visit_until_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&file, &result.node())
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                (
                    src[o.begin..o.end].to_string(),
                    src[e.begin..e.end].to_string(),
                )
            })
            .collect()
    }

    #[test]
    fn offenses() {
        let pair = |a: &str, b: &str| vec![(a.to_string(), b.to_string())];
        assert_eq!(run("while cond do\nend\n"), pair("do", " do"));
        assert_eq!(run("until cond do\nend\n"), pair("do", " do"));
        assert_eq!(run("while i < 3 do\n  i += 1\nend\n"), pair("do", " do"));
        assert_eq!(run("while (a)  do\n  b\nend\n"), pair("do", "  do"));
        assert_eq!(run("while a \\\n  do\n  b\nend\n"), pair("do", " \\\n  do"));
        assert_eq!(run("while a do\n\n  b; c\nend\n"), pair("do", " do"));
    }

    #[test]
    fn no_offenses() {
        assert!(run("while cond do something end").is_empty());
        assert!(run("until cond do something end").is_empty());
        assert!(run("while i < 3 do i += 1\nend\n").is_empty());
        assert!(run("while i < 3 ||\n      j < 3 do i += 1\nend\n").is_empty());
        assert!(run("while cond\nend\n").is_empty());
        assert!(run("begin\n  a\nend while b\n").is_empty());
        assert!(run("a while b\n").is_empty());
    }
}
