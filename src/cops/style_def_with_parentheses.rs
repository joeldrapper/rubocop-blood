//! `Style/DefWithParentheses`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `def`/`defs` whose `args` node
//! is empty but has a source range, i.e. written as `()`, and removes that
//! range unless the parentheses are needed.
//!
//! Parser-vs-Prism mapping:
//!
//! * `def`/`defs` are both a `DefNode` (`defs` has a receiver); the node's
//!   expression is the `DefNode`'s location in both.
//! * An empty Parser `args` with a source range is a `DefNode` without
//!   `parameters` but with `lparen_loc`/`rparen_loc`; the range runs from
//!   `(` to `)`. Any parameter (`&`, `...`, `*`, `**nil`, ...) gives Prism
//!   `parameters` and Parser a non-empty `args`.
//! * `endless?` (`!loc.end`) is a missing `end_keyword_loc`; `loc.assignment`
//!   is `equal_loc`.
//! * `SPACES_BEFORE_ASSIGNMENT` runs on Parser's buffer source, which turns
//!   `\r\n` into `\n`, so a `\\\r\n` in the raw source counts as `\\\n`.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Visit};

pub const COP_NAME: &str = "Style/DefWithParentheses";

const MSG: &str = "Omit the parentheses in defs when the method doesn't accept any arguments.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DefWithParentheses),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            autocorrect -a/-A on rails, mastodon, discourse and the spec corpus",
};

pub struct DefWithParentheses;

struct Configured;

impl super::NativeCop for DefWithParentheses {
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

pub fn check(src: &[u8], root: &ruby_prism::Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        src,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_def(&mut self, node: &DefNode<'_>) {
        if node.parameters().is_some() {
            return;
        }
        let (Some(lparen), Some(rparen)) = (node.lparen_loc(), node.rparen_loc()) else {
            return;
        };
        let (begin, end) = (lparen.start() as usize, rparen.end() as usize);
        if self.parentheses_required(node, end) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: vec![],
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    fn parentheses_required(&self, node: &DefNode<'_>, end_pos: usize) -> bool {
        if self.src.get(end_pos) == Some(&b';') {
            return false;
        }
        if node.end_keyword_loc().is_some() {
            let loc = node.location();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            // `single_line?`: no newline inside the def's expression.
            return !self.src[b..e].contains(&b'\n');
        }
        let Some(eq) = node.equal_loc() else {
            return true;
        };
        !spaces_before_assignment(&self.src[end_pos..eq.start() as usize])
    }
}

/// `/\A(?:[ \t]|\\\n)+\z/` on the buffer source (`\r\n` read as `\n`).
fn spaces_before_assignment(s: &[u8]) -> bool {
    if s.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < s.len() {
        match s[i] {
            b' ' | b'\t' => i += 1,
            b'\\' if s.get(i + 1) == Some(&b'\n') => i += 2,
            b'\\' if s.get(i + 1) == Some(&b'\r') && s.get(i + 2) == Some(&b'\n') => i += 3,
            _ => return false,
        }
    }
    true
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &result.node())
            .into_iter()
            .map(|o| src[o.begin..o.end].to_string())
            .collect()
    }

    #[test]
    fn offenses() {
        assert_eq!(run("def func()\nend\n"), vec!["()"]);
        assert_eq!(run("def Test.func()\n  x\nend\n"), vec!["()"]);
        assert_eq!(run("def foo() = x\n"), vec!["()"]);
        assert_eq!(run("def foo() =x\n"), vec!["()"]);
        assert_eq!(run("def foo() \\\n  = x\n"), vec!["()"]);
        assert_eq!(run("def foo() \\\r\n  = x\r\n"), vec!["()"]);
        assert_eq!(run("def foo(\n) = x\n"), vec!["(\n)"]);
        assert_eq!(run("def foo(); end\n"), vec!["()"]);
        assert_eq!(run("def foo(); bar; end\n"), vec!["()"]);
    }

    #[test]
    fn no_offenses() {
        assert!(run("def foo()= x\n").is_empty());
        assert!(run("def foo()=x\n").is_empty());
        assert!(run("def foo()\n  = x\n").is_empty());
        assert!(run("def foo() # c\n  = x\n").is_empty());
        assert!(run("def func(a)\nend\n").is_empty());
        assert!(run("def func\nend\n").is_empty());
        assert!(run("def to_s() join '/' end").is_empty());
        assert!(run("def foo(&)\nend\n").is_empty());
        assert!(run("def foo(...)\nend\n").is_empty());
    }
}
