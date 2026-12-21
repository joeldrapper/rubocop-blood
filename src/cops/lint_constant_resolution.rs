//! `Lint/ConstantResolution`, matched on Prism's AST.
//!
//! Upstream flags every `(const nil? #const_name?)`: a constant without a
//! namespace, so only a `ConstantReadNode` (in `A::B` only `A`; `::A` is a
//! `cbase` namespace; assignments and targets are `casgn`), unless its
//! Parser parent has a `defined_module`. That parent is
//!
//! * a `class` or `module`: the const is its identifier, a `class`'s
//!   superclass, or its whole body (a body of one statement, not wrapped in
//!   `rescue`/`ensure`);
//! * a `casgn` whose value is `(send global Class/Module :new ...)` or a
//!   `block` (not `numblock`/`itblock`) around one: the const is the
//!   namespace of `A::B = Class.new`.
//!
//! Below Ruby 3.3 upstream parses with the Parser gem, whose lexer takes
//! only `[A-Z]` as the start of a constant: a name Prism reads as a
//! constant because it starts with a non-ASCII capital (`Ét`) is a method
//! call there, never a `const`.
//!
//! `Only` and `Ignore` are compared with `Array#include?` on the name as a
//! string; a non-array value goes to the bridge, as does
//! `AllCops: UseProjectIndex` (upstream's index-backed path).

use super::nodes::{Kind, NodeIndex};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ClassNode, ConstantPathWriteNode, ConstantReadNode, ModuleNode, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/ConstantResolution";

const MSG: &str = "Fully qualify this constant to avoid possibly ambiguous resolution.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ConstantResolution),
    notes: "zero diffs: spec corpus, 5 repos src/default, rubocop spec suite; 12 Only/Ignore variants (empty, single, several, overlapping, non-string and non-ASCII entries) at Ruby 2.7 and 3.4 on edge cases (`::Const`, `A::B`, casgn/masgn/op-asgn, class/module names, superclasses and one-statement bodies, `Class.new`/`Module.new` with block/numblock/itblock, `&.`, shorthand pairs, patterns, heredocs, CRLF, ISO-8859-1, Shift_JIS, binary, non-ASCII constants); enabling via config matches --only; no autocorrect upstream; non-array Only/Ignore and UseProjectIndex go to the bridge",
};

pub struct ConstantResolution;

struct Cfg {
    only: Vec<String>,
    /// `Only.empty?` on the original array: `Only: [1]` keeps no string
    /// names but still matches nothing upstream.
    only_empty: bool,
    ignore: Vec<String>,
    /// Target Ruby 2.7+: `_1` blocks are `numblock`s.
    numblock: bool,
    /// Target Ruby 3.4+: `it` blocks are `itblock`s.
    itblock: bool,
    /// `parser_whitequark`: a non-ASCII initial makes an identifier.
    ascii_constants: bool,
}

/// The string elements of an array option (`Array#include?` with a
/// string never matches anything else); `None` for any other value.
fn names(v: Option<&Value>) -> Option<Vec<String>> {
    match v? {
        Value::Array(items) => Some(
            items
                .iter()
                .filter_map(|v| match v {
                    Value::Str(s) => Some(s.clone()),
                    _ => None,
                })
                .collect(),
        ),
        _ => None,
    }
}

impl super::NativeCop for ConstantResolution {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // Upstream's index-backed path: leave it to the bridge.
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        let only = names(cop_config.get("Only")).ok_or("Only is not an array")?;
        let only_empty = matches!(cop_config.get("Only"), Some(Value::Array(a)) if a.is_empty());
        let ignore = names(cop_config.get("Ignore")).ok_or("Ignore is not an array")?;
        let ascii_constants = match config.parser_engine().as_str() {
            "parser_whitequark" => true,
            "parser_prism" => false,
            other => return Err(format!("unsupported ParserEngine {other}")),
        };
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            only,
            only_empty,
            ignore,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
            ascii_constants,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self)
    }
}

fn check(source: &SourceFile, nodes: &NodeIndex<'_>, cfg: &Cfg) -> Vec<Offense> {
    let mut w = Walker {
        cfg,
        source,
        skip: HashSet::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        Kind::ClassNode,
        Kind::ModuleNode,
        Kind::ConstantPathWriteNode,
        Kind::ConstantReadNode,
    ]) {
        let node = nodes.node(id);
        if let Some(node) = node.as_class_node() {
            w.on_class(&node);
        } else if let Some(node) = node.as_module_node() {
            w.on_module(&node);
        } else if let Some(node) = node.as_constant_path_write_node() {
            w.on_casgn(&node);
        } else if let Some(node) = node.as_constant_read_node() {
            w.on_const(&node);
        }
    }
    w.offenses
}

struct Walker<'a> {
    cfg: &'a Cfg,
    source: &'a SourceFile,
    /// Start offsets of constant reads whose parent has a `defined_module`.
    skip: HashSet<usize>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn skip_if_const(&mut self, node: Option<Node<'_>>) {
        if let Some(c) = node.and_then(|n| n.as_constant_read_node()) {
            self.skip.insert(c.location().start() as usize);
        }
    }

    /// A `class`/`module` body that is one Parser node: a single statement.
    fn skip_body(&mut self, body: Option<Node<'_>>) {
        if let Some(s) = body.and_then(|b| b.as_statements_node()) {
            let body = s.body();
            if body.len() == 1 {
                self.skip_if_const(body.iter().next());
            }
        }
    }

    /// `(send #global_const?({:Class :Module}) :new ...)`, or a `block`
    /// around one.
    fn class_or_module_new(&self, value: &Node<'_>) -> bool {
        let Some(call) = value.as_call_node() else {
            return false;
        };
        if call.is_safe_navigation() || call.name().as_slice() != b"new" {
            return false;
        }
        if !call
            .receiver()
            .is_some_and(|r| super::util::is_global_const(&r, &[b"Class", b"Module"]))
        {
            return false;
        }
        match super::util::literal_block(&call) {
            None => true,
            Some(b) => match super::util::block_kind(&b) {
                super::util::BlockKind::Block => true,
                super::util::BlockKind::Numblock => !self.cfg.numblock,
                super::util::BlockKind::Itblock => !self.cfg.itblock,
            },
        }
    }

    /// `const_name?`: `(Only.empty? || Only.include?(name)) && !Ignore.include?(name)`.
    fn const_name(&self, name: &str) -> bool {
        (self.cfg.only_empty || self.cfg.only.iter().any(|n| n == name))
            && !self.cfg.ignore.iter().any(|n| n == name)
    }
}

impl Walker<'_> {
    fn on_class(&mut self, node: &ClassNode<'_>) {
        self.skip_if_const(Some(node.constant_path()));
        self.skip_if_const(node.superclass());
        self.skip_body(node.body());
    }

    fn on_module(&mut self, node: &ModuleNode<'_>) {
        self.skip_if_const(Some(node.constant_path()));
        self.skip_body(node.body());
    }

    fn on_casgn(&mut self, node: &ConstantPathWriteNode<'_>) {
        if self.class_or_module_new(&node.value()) {
            self.skip_if_const(node.target().parent());
        }
    }

    fn on_const(&mut self, node: &ConstantReadNode<'_>) {
        let loc = node.location();
        let (begin, mut end) = (loc.start() as usize, loc.end() as usize);
        // The value of a `{Foo:}` / `call(Foo:)` shorthand pair: Prism's
        // implicit `ConstantReadNode` includes the label's colon, Parser's
        // `const` does not.
        if end > begin && self.source.raw[end - 1] == b':' {
            end -= 1;
        }
        if self.skip.contains(&begin)
            || (self.cfg.ascii_constants && self.source.raw[begin] >= 0x80)
        {
            return;
        }
        if !(self.cfg.only_empty && self.cfg.ignore.is_empty())
            && !self.const_name(&self.source.text(begin, end))
        {
            return;
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            None,
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, only: &[&str], ignore: &[&str], ruby: f64) -> Vec<String> {
        run_engine(src, only, ignore, ruby, ruby < 3.3)
    }

    fn run_engine(
        src: &str,
        only: &[&str],
        ignore: &[&str],
        ruby: f64,
        ascii_constants: bool,
    ) -> Vec<String> {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let cfg = Cfg {
            only: only.iter().map(|s| s.to_string()).collect(),
            only_empty: only.is_empty(),
            ignore: ignore.iter().map(|s| s.to_string()).collect(),
            numblock: ruby >= 2.7,
            itblock: ruby >= 3.4,
            ascii_constants,
        };
        let mut offs = check(&source, &NodeIndex::build(&parse.node()), &cfg);
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| format!("{}@{}", &src[o.begin..o.end], o.begin))
            .collect()
    }

    const NONE: [&str; 0] = [];

    #[test]
    fn unqualified_only() {
        assert_eq!(
            run("Foo::Bar::Baz\n::Qux::Q\nx::Y\n", &[], &[], 3.4),
            ["Foo@0"]
        );
        assert_eq!(
            run("defined?(Z)\nA = B\nC::D = 1\n", &[], &[], 3.4),
            ["Z@9", "B@16", "C@18"]
        );
        assert_eq!(
            run("A, B::C = 1, 2\nx = __ENCODING__\n", &[], &[], 3.4),
            ["B@3"]
        );
    }

    #[test]
    fn shorthand_pair_values_drop_the_colon() {
        let src = "x = {Foo:}\ncall(Bar:)\ny = {Baz: 1}\n";
        assert_eq!(run(src, &[], &[], 3.4), ["Foo@5", "Bar@16"]);
        assert_eq!(run(src, &[], &["Foo"], 3.4), ["Bar@16"]);
        assert_eq!(run(src, &["Foo"], &[], 3.4), ["Foo@5"]);
    }

    #[test]
    fn class_and_module_parents() {
        let src = "class A < B\n  C\nend\nclass D::E < F::G\n  H\n  I\nend\n\
                   module M; N; end\nclass << S; T; end\nclass J; K; rescue; end\n";
        assert_eq!(
            run(src, &[], &[], 3.4),
            ["D@26", "F@33", "H@40", "I@44", "S@76", "T@79", "K@95"]
        );
    }

    #[test]
    fn casgn_with_class_new() {
        assert_eq!(run("A::B = Class.new\n", &[], &[], 3.4), ["Class@7"]);
        assert_eq!(run("A::B = ::Module.new do\nend\n", &[], &[], 3.4), NONE);
        assert_eq!(run("A::B = Class::new(&b)\n", &[], &[], 3.4), ["Class@7"]);
        assert_eq!(
            run("A::B = Class&.new\n", &[], &[], 3.4),
            ["A@0", "Class@7"]
        );
        assert_eq!(
            run("A::B ||= Class.new\n", &[], &[], 3.4),
            ["A@0", "Class@9"]
        );
        assert_eq!(
            run("A::B = Class.new { _1 }\n", &[], &[], 3.4),
            ["A@0", "Class@7"]
        );
        assert_eq!(run("A::B = Class.new { _1 }\n", &[], &[], 2.6), ["Class@7"]);
        assert_eq!(run("A::B = Class.new { it }\n", &[], &[], 3.3), ["Class@7"]);
        assert_eq!(
            run("A::B = Class.new { it }\n", &[], &[], 3.4),
            ["A@0", "Class@7"]
        );
    }

    #[test]
    fn non_ascii_constants_by_engine() {
        let src = "\u{c9}t::X\nFoo\n";
        assert_eq!(run(src, &[], &[], 3.4), ["\u{c9}t@0", "Foo@7"]);
        assert_eq!(run(src, &[], &[], 2.7), ["Foo@7"]);
        assert_eq!(run(src, &["\u{c9}t"], &[], 3.4), ["\u{c9}t@0"]);
    }

    #[test]
    fn only_and_ignore() {
        let src = "Foo\nBar\nFoo::Bar\n";
        assert_eq!(run(src, &["Bar"], &[], 3.4), ["Bar@4"]);
        assert_eq!(run(src, &[], &["Foo"], 3.4), ["Bar@4"]);
        assert_eq!(run(src, &["Foo"], &["Foo"], 3.4), NONE);
    }

    #[test]
    fn only_without_string_names_matches_nothing() {
        // `Only: [1]`: no string names survive, but `Only.empty?` is false.
        let src = "Foo\n";
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let cfg = Cfg {
            only: vec![],
            only_empty: false,
            ignore: vec![],
            numblock: true,
            itblock: true,
            ascii_constants: false,
        };
        assert!(check(&source, &NodeIndex::build(&parse.node()), &cfg).is_empty());
    }
}
