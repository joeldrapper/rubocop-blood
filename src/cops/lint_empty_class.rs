//! `Lint/EmptyClass`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_class` and `on_sclass`: a `class`
//! without a body and without a parent class, or a `class << expr` without a
//! body, is an offense at the whole node (`class` through `end`), unless
//! `AllowComments` is truthy and `processed_source.contains_comment?` finds a
//! comment starting on any line from the node's first to its last line (line
//! based, so a comment after `end` on the same line, or before `class` on the
//! same line, counts too). No autocorrect.
//!
//! Parser-vs-Prism mapping: Parser's `class`/`sclass` body is nil exactly when
//! Prism's `ClassNode`/`SingletonClassNode` body is `None` (a `rescue` or
//! `ensure` clause, or `()`, gives a body in both). Parser's `parent_class` is
//! Prism's `superclass`. `Class.new` is a send/block, not a `class` node, so
//! upstream never reports it. Prism's comments are Parser's (`#` comments and
//! `=begin`/`=end` docs; `__END__` data is not a comment in either).

use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{ClassNode, Location, SingletonClassNode, Visit};

pub const COP_NAME: &str = "Lint/EmptyClass";

const CLASS_MSG: &str = "Empty class detected.";
const METACLASS_MSG: &str = "Empty metaclass detected.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&EmptyClass),
    notes: "0 diffs: spec corpus (AllowComments false/true), corpus default/* + src/* \
            (own config), src/* with AllowComments: true, difftest repos and rubocop spec suite, \
            scratch cases (AllowComments true/false/~/\"false\", CRLF, `=begin`, `__END__`)",
};

pub struct EmptyClass;

pub struct Cfg {
    allow_comments: bool,
}

impl super::NativeCop for EmptyClass {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            allow_comments: cop_config.get("AllowComments").is_some_and(Value::truthy),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.source.raw, file.parse, self.allow_comments)
    }
}

fn check(src: &[u8], parse: &ruby_prism::ParseResult<'_>, allow_comments: bool) -> Vec<Offense> {
    let line_starts: Vec<usize> = std::iter::once(0)
        .chain(
            src.iter()
                .enumerate()
                .filter(|&(_, &b)| b == b'\n')
                .map(|(i, _)| i + 1),
        )
        .collect();
    let mut w = Walker {
        line_starts,
        comment_lines: vec![],
        allow_comments,
        out: vec![],
    };
    if allow_comments {
        let mut lines: Vec<usize> = parse
            .comments()
            .map(|c| w.line(c.location().start() as usize))
            .collect();
        lines.sort_unstable();
        w.comment_lines = lines;
    }
    w.visit(&parse.node());
    w.out
}

struct Walker {
    /// Byte offset of each line's start.
    line_starts: Vec<usize>,
    /// 0-based first line of every comment, sorted (`comment_index`).
    comment_lines: Vec<usize>,
    allow_comments: bool,
    out: Vec<Offense>,
}

impl Walker {
    fn line(&self, byte: usize) -> usize {
        self.line_starts.partition_point(|&s| s <= byte) - 1
    }

    /// `cop_config['AllowComments'] && processed_source.contains_comment?(node.source_range)`.
    fn allowed_comment(&self, loc: &Location<'_>) -> bool {
        if !self.allow_comments {
            return false;
        }
        let first = self.line(loc.start() as usize);
        let last = self.line(loc.end() as usize);
        let i = self.comment_lines.partition_point(|&l| l < first);
        self.comment_lines.get(i).is_some_and(|&l| l <= last)
    }

    fn add(&mut self, loc: &Location<'_>, msg: &str) {
        self.out.push(offense(
            COP_NAME,
            Severity::Warning,
            msg.to_string(),
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        let loc = node.location();
        if node.body().is_none() && node.superclass().is_none() && !self.allowed_comment(&loc) {
            self.add(&loc, CLASS_MSG);
        }
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        let loc = node.location();
        if node.body().is_none() && !self.allowed_comment(&loc) {
            self.add(&loc, METACLASS_MSG);
        }
        ruby_prism::visit_singleton_class_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(code: &str, allow: bool) -> Vec<(usize, usize, String)> {
        let parse = ruby_prism::parse(code.as_bytes());
        let mut v: Vec<_> = check(code.as_bytes(), &parse, allow)
            .into_iter()
            .map(|o| (o.begin, o.end, o.message))
            .collect();
        v.sort();
        v
    }

    #[test]
    fn empty_class() {
        assert_eq!(
            run("class Foo\nend\n", false),
            vec![(0, 13, CLASS_MSG.to_string())]
        );
        assert!(run("class Foo < Bar\nend\n", false).is_empty());
        assert!(run("class Foo\n  x\nend\n", false).is_empty());
        assert!(run("class Foo\nrescue\nend\n", false).is_empty());
        assert!(run("class Foo\nensure\nend\n", false).is_empty());
        assert!(run("class Foo\n  ()\nend\n", false).is_empty());
        assert!(run("class Foo < nil\nend\n", false).is_empty());
        assert_eq!(run("class Foo;;end\n", false).len(), 1);
        assert_eq!(run("class A\n  class B; end\nend\n", false).len(), 1);
    }

    #[test]
    fn metaclass() {
        assert_eq!(
            run("class << self\nend\n", false),
            vec![(0, 17, METACLASS_MSG.to_string())]
        );
        assert!(run("class << self\n  x\nend\n", false).is_empty());
    }

    #[test]
    fn class_new_is_ignored() {
        assert!(run("Class.new\nClass.new(Foo) do\nend\nClass.new {}\n", false).is_empty());
    }

    #[test]
    fn allow_comments() {
        let code = "class Foo\n  # c\nend\nclass << self\n  # c\nend\n";
        assert_eq!(run(code, false).len(), 2);
        assert!(run(code, true).is_empty());
        // Line based: a comment after `end` counts.
        assert!(run("class Foo; end # c\n", true).is_empty());
        assert_eq!(run("class Foo\nend\n# c\n", true).len(), 1);
        // A comment before `class` on its line, and an `=begin` doc inside.
        assert!(run("x = 1 # c\n", true).is_empty());
        assert!(run("class Foo\n=begin\nc\n=end\nend\n", true).is_empty());
        // `=begin` before the class counts only by its first line.
        assert_eq!(run("=begin\nc\n=end\nclass Foo\nend\n", true).len(), 1);
    }
}
