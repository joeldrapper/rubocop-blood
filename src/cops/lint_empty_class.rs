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

use super::nodes::{Kind, NodeIndex};
use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{ClassNode, Location, SingletonClassNode};

pub const COP_NAME: &str = "Lint/EmptyClass";

const CLASS_MSG: &str = "Empty class detected.";
const METACLASS_MSG: &str = "Empty metaclass detected.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyClass),
    notes: "0 diffs, native-confirmed (RUBOCOP_NATIVE_WORKER=/nonexistent.rb) for default and \
            AllowComments false/true/~/\"false\": spec corpus (g01 default, g02 AllowComments \
            true); corpus src/* + default/* (own config); src/* with AllowComments true; default/* \
            with each AllowComments value; difftest rails/mastodon/discourse src+default and \
            rubocop spec suite (default and AllowComments true); edge files (CRLF, BOM, \
            iso-8859-1 magic encoding, `=begin`, `__END__`, heredocs, one-line classes) for each \
            AllowComments value at TargetRubyVersion 2.7, 3.4 and 3.4 + parser_prism. No autocorrect.",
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
        check(
            &file.source.raw,
            file.parse,
            file.nodes(),
            self.allow_comments,
        )
    }
}

fn check(
    src: &[u8],
    parse: &ruby_prism::ParseResult<'_>,
    nodes: &NodeIndex<'_>,
    allow_comments: bool,
) -> Vec<Offense> {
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
    for id in nodes.ids_of_any(&[Kind::ClassNode, Kind::SingletonClassNode]) {
        let node = nodes.node(id);
        if let Some(node) = node.as_class_node() {
            w.on_class(&node);
        } else if let Some(node) = node.as_singleton_class_node() {
            w.on_sclass(&node);
        }
    }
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

impl Walker {
    fn on_class(&mut self, node: &ClassNode<'_>) {
        let loc = node.location();
        if node.body().is_none() && node.superclass().is_none() && !self.allowed_comment(&loc) {
            self.add(&loc, CLASS_MSG);
        }
    }

    fn on_sclass(&mut self, node: &SingletonClassNode<'_>) {
        let loc = node.location();
        if node.body().is_none() && !self.allowed_comment(&loc) {
            self.add(&loc, METACLASS_MSG);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(code: &str, allow: bool) -> Vec<(usize, usize, String)> {
        let parse = ruby_prism::parse(code.as_bytes());
        let mut v: Vec<_> = check(
            code.as_bytes(),
            &parse,
            &NodeIndex::build(&parse.node()),
            allow,
        )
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

    /// `configure` must succeed natively (no bridge) under the default config
    /// and every verified `AllowComments` value, with upstream's truthiness.
    #[test]
    fn configures_natively() {
        use crate::config::{ConfigOptions, ConfigStore};
        use crate::cops::{FileContext, NativeCop};
        use crate::source::SourceFile;

        let variants = [
            ("", 2),
            ("Lint/EmptyClass: {AllowComments: false}\n", 2),
            ("Lint/EmptyClass: {AllowComments: ~}\n", 2),
            ("Lint/EmptyClass: {AllowComments: true}\n", 1),
            ("Lint/EmptyClass: {AllowComments: 'false'}\n", 1),
        ];
        for (i, (extra, expected)) in variants.iter().enumerate() {
            let dir = std::env::temp_dir().join(format!(
                "rubocop-native-empty-class-{}-{i}",
                std::process::id()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            let yml = format!("AllCops: {{NewCops: disable}}\n{extra}");
            std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
            let mut opts = ConfigOptions::new(dir.clone());
            opts.home = None;
            opts.xdg_config_home = None;
            let store = ConfigStore::new(opts).unwrap();
            let config = store.for_dir(&dir).unwrap();
            let cop = EmptyClass
                .configure(&config.for_badge_owned(COP_NAME), &config)
                .unwrap_or_else(|e| panic!("variant {i} bridged: {e}"));
            let src = "class Foo\nend\nclass << self\n  # c\nend\n";
            let path = dir.join("t.rb");
            let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
            let parse = ruby_prism::parse(&source.raw);
            let file = FileContext::new(&path, &source, &parse, &config);
            let offenses = cop.investigate(&file);
            let _ = std::fs::remove_dir_all(&dir);
            assert_eq!(offenses.len(), *expected, "variant {i}");
        }
    }
}
