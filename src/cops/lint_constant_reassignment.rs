//! `Lint/ConstantReassignment`, matched on Prism's AST.
//!
//! Upstream keeps a per-file table of constant definitions keyed by fully
//! qualified name (`"::A::B::X"`): an unconditional `class`/`module` adds its
//! name (`||=`), a "simple" `casgn` with a fixed path reports a name already
//! in the table and otherwise adds it, and `remove_const` (`self` or no
//! receiver, one `sym`/`str` argument) inside a class or module deletes one.
//! The callbacks run in Parser's pre-order, which is Prism's visit order.
//!
//! Parser shapes over Prism:
//!
//! * `casgn`: `ConstantWriteNode`, `ConstantPathWriteNode` (its `target` is
//!   part of the `casgn`, not a `const`), `ConstantTargetNode` and
//!   `ConstantPathTargetNode` (`mlhs` elements). The operator/`||=`/`&&=`
//!   writes put the `casgn` under an `op_asgn`/`or_asgn`/`and_asgn`, so it is
//!   never simple.
//! * Simple assignment (`simple_assignment?`): every ancestor up to the
//!   nearest `class`/`module` is a `begin` (`ParenthesesNode`,
//!   `EmbeddedStatementsNode`; `StatementsNode` is a `begin` or nothing), a
//!   literal (`ArrayNode`, `HashNode`/`KeywordHashNode`, `RangeNode` and the
//!   interpolated string/symbol/xstring/regexp nodes), a `casgn`, `masgn`
//!   (`MultiWriteNode`), `mlhs` (`MultiTargetNode`) or a `send` of `freeze`
//!   (a non-safe-navigation `CallNode` without a literal block, which would
//!   be a Parser `block` around it). Prism-only wrappers (`ArgumentsNode`,
//!   `ElseNode`, `ShareableConstantNode`) are skipped; every other node
//!   (`BeginNode` is a `kwbegin`, `rescue` or `ensure`; `SingletonClassNode`
//!   an `sclass`; `AssocNode` a `pair`; `SplatNode` a `splat`) is not allowed.
//! * Unconditional definition (`unconditional_definition?`): every ancestor
//!   up to the root is a `begin`, `class` or `module`.
//! * Namespaces: each enclosing `class`/`module` contributes the `const`
//!   segments of its identifier's path and its short name; an absolute
//!   identifier (`::A`) drops the enclosing ones. `self`, `::` and other
//!   path segments contribute nothing.
//!
//! The project index (`AllCops: UseProjectIndex`) goes to the bridge.

use super::nodes::{Id, Kind as NodeKind, NodeIndex};
use super::util::{offense, parser_sexp};
use crate::config::Value;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/ConstantReassignment";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ConstantReassignment),
    notes: "Parser ancestors rebuilt over Prism (simple assignment, unconditional class/module, namespaces, remove_const); UseProjectIndex goes to the bridge. 0 diffs: spec corpus (27), 5 repos own+default (14; src/rubocop-rspec sets UseProjectIndex, so bridged, and also run natively with it off), default repos at Ruby 3.4 and 3.3 parser_prism, ~440 edge files (contexts, op-assign, masgn/splat, ::Const and nested/compact/absolute namespaces, self::, dynamic paths, remove_const sym/str/dstr/heredoc/self/csend/block-pass/blocks, CRLF, BOM, EUC-JP/Shift_JIS/Latin-1) at default 2.7, 2.7, 3.4, 3.4 and 3.3 parser_prism, plus UseProjectIndex bridged; native-confirmed with RUBOCOP_NATIVE_WORKER=/nonexistent.rb",
};

pub struct ConstantReassignment;

impl super::NativeCop for ConstantReassignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        Ok(Box::new(Configured))
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes())
    }
}

/// The callbacks in walk order. The old walk's `simple`/`uncond` came from
/// the enter hooks of the nodes ruby-prism's visitor enters (a node's own
/// transition never matters to its own check), and its namespaces from every
/// enclosing `class`/`module` (`visit_class_node`/`visit_module_node` wrapped
/// the whole node, identifier and superclass included).
fn check(source: &SourceFile, nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut w = Walker {
        source,
        simple: true,
        uncond: true,
        namespaces: vec![],
        definitions: HashSet::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        NodeKind::ClassNode,
        NodeKind::ModuleNode,
        NodeKind::ConstantWriteNode,
        NodeKind::ConstantPathWriteNode,
        NodeKind::ConstantTargetNode,
        NodeKind::ConstantPathTargetNode,
        NodeKind::CallNode,
    ]) {
        let node = nodes.node(id);
        match nodes.kind(id) {
            NodeKind::CallNode => {
                let call = node.as_call_node().expect("a CallNode");
                if call.name().as_slice() == b"remove_const" {
                    w.set_namespaces(nodes, id);
                    w.on_remove_const(&call);
                }
            }
            NodeKind::ClassNode | NodeKind::ModuleNode => {
                w.uncond = nodes.ancestors(id).filter(|&a| nodes.entered(a)).all(|a| {
                    matches!(
                        kind(nodes.node(a)),
                        Kind::Transparent | Kind::Begin | Kind::Scope
                    )
                });
                w.set_namespaces(nodes, id);
                let identifier = match node.as_class_node() {
                    Some(c) => c.constant_path(),
                    None => node.as_module_node().expect("a ModuleNode").constant_path(),
                };
                w.scope(&identifier);
            }
            _ => {
                w.simple = nodes
                    .ancestors(id)
                    .filter(|&a| nodes.entered(a))
                    .find_map(|a| match kind(nodes.node(a)) {
                        Kind::Scope => Some(true),
                        Kind::Other => Some(false),
                        _ => None,
                    })
                    .unwrap_or(true);
                if !w.simple {
                    continue;
                }
                w.set_namespaces(nodes, id);
                let loc = node.location();
                let (begin, end) = (loc.start() as usize, loc.end() as usize);
                if let Some(n) = node.as_constant_write_node() {
                    w.on_casgn(None, n.name().as_slice(), begin, end);
                } else if let Some(n) = node.as_constant_path_write_node() {
                    let target = n.target();
                    w.on_casgn(
                        Some(target.parent()),
                        target.name().map(|n| n.as_slice()).unwrap_or_default(),
                        begin,
                        end,
                    );
                } else if let Some(n) = node.as_constant_target_node() {
                    w.on_casgn(None, n.name().as_slice(), begin, end);
                } else {
                    let n = node
                        .as_constant_path_target_node()
                        .expect("a ConstantPathTargetNode");
                    w.on_casgn(
                        Some(n.parent()),
                        n.name().map(|n| n.as_slice()).unwrap_or_default(),
                        begin,
                        end,
                    );
                }
            }
        }
    }
    w.offenses
}

/// One segment of a Parser `const`'s path (`ConstantNode#each_path`).
enum Seg {
    Cbase,
    SelfNode,
    Const(String),
    /// Anything else ends the path (and makes it not fixed).
    Other,
}

struct Walker<'a> {
    source: &'a SourceFile,
    /// Every ancestor up to the nearest `class`/`module` is allowed by
    /// `simple_assignment?`.
    simple: bool,
    /// Every ancestor is a `begin`, `class` or `module`.
    uncond: bool,
    /// `ancestor_namespaces` of the current node.
    namespaces: Vec<String>,
    definitions: HashSet<String>,
    offenses: Vec<Offense>,
}

/// What a Prism node is as a Parser ancestor.
enum Kind {
    /// No Parser node (or one that changes nothing here).
    Transparent,
    /// `begin`: allowed by both predicates.
    Begin,
    /// `class`/`module`.
    Scope,
    /// Literal, `casgn`, `masgn`, `mlhs`, `send :freeze`: simple only.
    SimpleOnly,
    Other,
}

fn kind(node: &Node<'_>) -> Kind {
    match node {
        Node::ProgramNode { .. }
        | Node::StatementsNode { .. }
        | Node::ArgumentsNode { .. }
        | Node::ElseNode { .. }
        | Node::ShareableConstantNode { .. } => Kind::Transparent,
        Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. } => Kind::Begin,
        Node::ClassNode { .. } | Node::ModuleNode { .. } => Kind::Scope,
        Node::ArrayNode { .. }
        | Node::HashNode { .. }
        | Node::KeywordHashNode { .. }
        | Node::RangeNode { .. }
        | Node::InterpolatedStringNode { .. }
        | Node::InterpolatedSymbolNode { .. }
        | Node::InterpolatedXStringNode { .. }
        | Node::InterpolatedRegularExpressionNode { .. }
        | Node::ConstantWriteNode { .. }
        | Node::ConstantPathWriteNode { .. }
        | Node::ConstantPathTargetNode { .. }
        | Node::MultiWriteNode { .. }
        | Node::MultiTargetNode { .. } => Kind::SimpleOnly,
        Node::CallNode { .. } => {
            let call = node.as_call_node().expect("call");
            if call.name().as_slice() == b"freeze"
                && !call.is_safe_navigation()
                && call.block().is_none_or(|b| b.as_block_node().is_none())
            {
                Kind::SimpleOnly
            } else {
                Kind::Other
            }
        }
        _ => Kind::Other,
    }
}

/// `each_path` of a `const`/`casgn` whose namespace is `ns`, outermost first.
fn segs(ns: &Node<'_>, source: &SourceFile, out: &mut Vec<Seg>) {
    if let Some(c) = ns.as_constant_read_node() {
        out.push(Seg::Const(name(source, c.name().as_slice())));
    } else if let Some(c) = ns.as_constant_path_node() {
        match c.parent() {
            None => out.push(Seg::Cbase),
            Some(p) => segs(&p, source, out),
        }
        out.push(Seg::Const(name(
            source,
            c.name().map(|n| n.as_slice()).unwrap_or_default(),
        )));
    } else if ns.as_self_node().is_some() {
        out.push(Seg::SelfNode);
    } else {
        out.push(Seg::Other);
    }
}

/// The path of a constant whose namespace is `parent` (`None`: no namespace,
/// `Some(None)`: `::`).
fn path(parent: Option<Option<Node<'_>>>, source: &SourceFile) -> Vec<Seg> {
    let mut out = vec![];
    match parent {
        None => {}
        Some(None) => out.push(Seg::Cbase),
        Some(Some(p)) => segs(&p, source, &mut out),
    }
    out
}

fn const_names(path: &[Seg]) -> impl Iterator<Item = &str> {
    path.iter().filter_map(|s| match s {
        Seg::Const(n) => Some(n.as_str()),
        _ => None,
    })
}

fn name(source: &SourceFile, bytes: &[u8]) -> String {
    source.decode_bytes(bytes).into_owned()
}

fn qualified(namespaces: &[String], constant: &str) -> String {
    let mut s = String::new();
    for n in namespaces {
        s.push_str("::");
        s.push_str(n);
    }
    s.push_str("::");
    s.push_str(constant);
    s
}

/// `append_namespaces` for a `class`/`module` identifier.
fn append_namespaces(
    namespaces: &mut Vec<String>,
    identifier: &Node<'_>,
    source: &SourceFile,
) -> bool {
    let (parent, short) = if let Some(c) = identifier.as_constant_read_node() {
        (None, name(source, c.name().as_slice()))
    } else if let Some(c) = identifier.as_constant_path_node() {
        (
            Some(c.parent()),
            name(source, c.name().map(|n| n.as_slice()).unwrap_or_default()),
        )
    } else {
        // Not a constant (only in code Prism rejects).
        return false;
    };
    let path = path(parent, source);
    if matches!(path.first(), Some(Seg::Cbase)) {
        namespaces.clear();
    }
    namespaces.extend(const_names(&path).map(str::to_string));
    namespaces.push(short);
    true
}

impl Walker<'_> {
    /// `on_casgn` for a `casgn` at `begin..end` with namespace `parent`.
    fn on_casgn(
        &mut self,
        parent: Option<Option<Node<'_>>>,
        short: &[u8],
        begin: usize,
        end: usize,
    ) {
        if !self.simple {
            return;
        }
        let ns_range = match &parent {
            Some(Some(p)) => Some((p.location().start() as usize, p.location().end() as usize)),
            _ => None,
        };
        let path = path(parent, self.source);
        if path.iter().any(|s| matches!(s, Seg::Other)) {
            return;
        }
        let short = name(self.source, short);
        let key = if matches!(path.first(), Some(Seg::Cbase)) {
            // `"#{namespace}::#{name}"` with the namespace's source when it is
            // a `const`, nothing when it is the `cbase`.
            let ns = if path.len() > 1 {
                let (b, e) = ns_range.expect("namespace");
                self.source.text(b, e).into_owned()
            } else {
                String::new()
            };
            format!("{ns}::{short}")
        } else {
            let mut all = self.namespaces.clone();
            all.extend(const_names(&path).map(str::to_string));
            qualified(&all, &short)
        };
        if self.definitions.contains(&key) {
            let mut display: Vec<&str> = const_names(&path).collect();
            display.push(&short);
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                format!(
                    "Constant `{}` is already assigned in this namespace.",
                    display.join("::")
                ),
                begin,
                end,
                None,
            ));
            return;
        }
        self.definitions.insert(key);
    }

    /// `ancestor_namespaces` of node `id`: those of its enclosing
    /// `class`/`module` nodes, outermost first.
    fn set_namespaces(&mut self, nodes: &NodeIndex<'_>, id: Id) {
        self.namespaces.clear();
        let scopes: Vec<Id> = nodes
            .ancestors(id)
            .filter(|&a| matches!(nodes.kind(a), NodeKind::ClassNode | NodeKind::ModuleNode))
            .collect();
        for &a in scopes.iter().rev() {
            let node = nodes.node(a);
            let identifier = match node.as_class_node() {
                Some(c) => c.constant_path(),
                None => node.as_module_node().expect("a ModuleNode").constant_path(),
            };
            append_namespaces(&mut self.namespaces, &identifier, self.source);
        }
    }

    /// `on_class`/`on_module`.
    fn scope(&mut self, identifier: &Node<'_>) {
        if append_namespaces(&mut self.namespaces, identifier, self.source)
            && self.uncond
            && let Some((constant, outer)) = self.namespaces.split_last()
        {
            let key = qualified(outer, constant);
            self.definitions.insert(key);
        }
    }

    /// `on_send` for `remove_const`.
    fn on_remove_const(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"remove_const"
            || call.is_safe_navigation()
            || call.receiver().is_some_and(|r| r.as_self_node().is_none())
            || call
                .block()
                .is_some_and(|b| b.as_block_argument_node().is_some())
            || self.namespaces.is_empty()
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args: Vec<Node<'_>> = args.arguments().iter().collect();
        let [arg] = args.as_slice() else {
            return;
        };
        let value = if let Some(s) = arg.as_symbol_node() {
            s.unescaped().to_vec()
        } else if let Some(s) = arg.as_string_node() {
            // A string literal spanning lines is a `dstr` in Parser.
            if !parser_sexp(&self.source.raw, arg).starts_with(b"(str") {
                return;
            }
            s.unescaped().to_vec()
        } else {
            return;
        };
        let constant = name(self.source, &value);
        let key = qualified(&self.namespaces, &constant);
        self.definitions.remove(&key);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut v: Vec<_> = check(&source, &NodeIndex::build(&result.node()))
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect();
        v.sort();
        v
    }

    /// `configure` must succeed natively (no bridge) under the default config
    /// and the Ruby versions/parser engines that were verified, and still find
    /// a reassignment; `AllCops: UseProjectIndex` goes to the bridge.
    #[test]
    fn configures_natively() {
        use crate::config::{ConfigOptions, ConfigStore};
        use crate::cops::{FileContext, NativeCop};
        let variants = [
            ("", true),
            ("AllCops: {TargetRubyVersion: 2.7}\n", true),
            ("AllCops: {TargetRubyVersion: 3.4}\n", true),
            (
                "AllCops: {TargetRubyVersion: 3.3, ParserEngine: parser_prism}\n",
                true,
            ),
            ("AllCops: {UseProjectIndex: false}\n", true),
            ("AllCops: {UseProjectIndex: true}\n", false),
        ];
        for (i, (extra, native)) in variants.iter().enumerate() {
            let dir = std::env::temp_dir().join(format!(
                "rubocop-native-constant-reassignment-{}-{i}",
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
            let cop_config = config.for_badge_owned(COP_NAME);
            let result = ConstantReassignment.configure(&cop_config, &config);
            if !native {
                assert!(result.is_err(), "variant {i} should bridge");
                let _ = std::fs::remove_dir_all(&dir);
                continue;
            }
            let cop = result.unwrap_or_else(|e| panic!("variant {i} bridged: {e}"));
            let path = dir.join("t.rb");
            let source = SourceFile::from_bytes(path.clone(), b"X = 1\nX = 2\n".to_vec());
            let parse = ruby_prism::parse(&source.raw);
            let file = FileContext::new(&path, &source, &parse, &config);
            let messages: Vec<String> = cop
                .investigate(&file)
                .into_iter()
                .map(|o| o.message)
                .collect();
            assert_eq!(
                messages,
                ["Constant `X` is already assigned in this namespace."],
                "variant {i}"
            );
            let _ = std::fs::remove_dir_all(&dir);
        }
    }

    fn ranges(src: &str) -> Vec<String> {
        run(src).into_iter().map(|(r, _)| r).collect()
    }

    #[test]
    fn basic() {
        assert_eq!(
            run("X = :foo\nX = :bar\n"),
            vec![(
                "X = :bar".into(),
                "Constant `X` is already assigned in this namespace.".into()
            )]
        );
        assert_eq!(ranges("class A\n  X = 1\n  X = 2\nend\n"), vec!["X = 2"]);
        assert_eq!(ranges("module M; end\nM = 1\n"), vec!["M = 1"]);
        assert_eq!(
            ranges("class E < S; end\nE = Class.new\n"),
            vec!["E = Class.new"]
        );
        assert!(ranges("X = 1\nclass A\n  X = 2\nend\n").is_empty());
        assert!(ranges("X = 1\nX ||= 2\n").is_empty());
        assert!(ranges("X = 1\nX += 2\nX = 3\n").len() == 1);
        assert!(ranges("X = 1\nX = 2 unless defined?(X)\n").is_empty());
    }

    #[test]
    fn multiple_assignment() {
        assert_eq!(ranges("A, B = 1, 2\nA = 3\n"), vec!["A = 3"]);
        assert_eq!(ranges("A = 3\nA, B = 1, 2\n"), vec!["A"]);
        assert_eq!(ranges("A, A = 1, 2\n"), vec!["A"]);
        assert_eq!(ranges("(A, B), c = 1\nB = 2\n"), vec!["B = 2"]);
        assert!(ranges("A = 1\n*A, b = 1\n").is_empty());
        assert!(ranges("A = 1\na, A = 1 rescue nil\n").len() == 1);
        assert_eq!(ranges("X::A, b = 1\nX::A = 2\n"), vec!["X::A = 2"]);
    }

    #[test]
    fn contexts() {
        assert_eq!(
            ranges("A = 1\nA = [B = 1].freeze\nB = 2\n"),
            vec!["A = [B = 1].freeze", "B = 2"]
        );
        assert_eq!(ranges("B = 1\nA = (B = 2).freeze\n"), vec!["B = 2"]);
        assert!(ranges("B = 1\nA = (B = 2)&.freeze\n").is_empty());
        assert!(ranges("B = 1\nA = (B = 2).freeze { }\n").is_empty());
        assert!(ranges("B = 1\nA = { a: B = 2 }\n").is_empty());
        assert_eq!(ranges("B = 1\nx = \"#{B = 2}\"\n"), Vec::<String>::new());
        assert_eq!(ranges("B = 1\n\"#{B = 2}\"\n"), vec!["B = 2"]);
        assert!(ranges("B = 1\nbegin\n  B = 2\nend\n").is_empty());
        assert!(ranges("B = 1\nfoo do\n  B = 2\nend\n").is_empty());
        assert!(ranges("class A\n  B = 1\n  B = 2\nrescue\nend\n").is_empty());
        assert!(ranges("class << self\n  B = 1\n  B = 2\nend\n").is_empty());
        assert_eq!(
            ranges("if x\n  class A\n    B = 1\n    B = 2\n  end\nend\n"),
            vec!["B = 2"]
        );
        assert_eq!(
            ranges("# shareable_constant_value: literal\nB = [1]\nB = [2]\n"),
            vec!["B = [2]"]
        );
    }

    #[test]
    fn definitions() {
        assert!(ranges("if x\n  class A; end\nend\nA = 1\n").is_empty());
        assert_eq!(ranges("(class A; end)\nA = 1\n"), vec!["A = 1"]);
        assert_eq!(
            ranges("module M\n  class A::B; end\n  A::B = 1\nend\n"),
            vec!["A::B = 1"]
        );
        assert_eq!(
            ranges("module M\n  class ::A; end\nend\n::A = 1\nA = 2\n"),
            vec!["::A = 1", "A = 2"]
        );
        assert_eq!(
            ranges("module M\n  class self::A; end\n  A = 1\nend\n"),
            vec!["A = 1"]
        );
        assert!(ranges("class << self\n  class A; end\nend\nA = 1\n").is_empty());
    }

    #[test]
    fn namespaces() {
        assert_eq!(
            run("module A\n  X = 1\nend\nA::X = 2\n::A::X = 3\n"),
            vec![
                (
                    "::A::X = 3".into(),
                    "Constant `A::X` is already assigned in this namespace.".into()
                ),
                (
                    "A::X = 2".into(),
                    "Constant `A::X` is already assigned in this namespace.".into()
                ),
            ]
        );
        assert_eq!(
            ranges("class A\n  self::X = 1\n  X = 2\nend\n"),
            vec!["X = 2"]
        );
        assert_eq!(
            ranges("module A::B\n  X = 1\nend\nmodule A\n  module B\n    X = 2\n  end\nend\n"),
            vec!["X = 2"]
        );
        assert_eq!(
            ranges("module A\n  module ::B\n    X = 1\n  end\nend\nB::X = 2\n"),
            vec!["B::X = 2"]
        );
        assert!(ranges("foo::X = 1\nfoo::X = 2\n").is_empty());
        assert_eq!(ranges("::X = 1\nX = 2\n"), vec!["X = 2"]);
        // An absolute casgn's key uses the namespace's source text.
        assert!(ranges("::A:: B::X = 1\n::A::B::X = 2\n").is_empty());
    }

    #[test]
    fn remove_const() {
        let base = "class A\n  X = 1\n  %s\n  X = 2\nend\n";
        let r = |s: &str| ranges(&base.replace("%s", s));
        assert!(r("remove_const :X").is_empty());
        assert!(r("remove_const 'X'").is_empty());
        assert!(r("self.remove_const(:X)").is_empty());
        assert!(r("def self.reset\n    remove_const(:X)\n  end").is_empty());
        assert_eq!(r("Object.remove_const(:X)"), vec!["X = 2"]);
        assert_eq!(r("self&.remove_const(:X)"), vec!["X = 2"]);
        assert_eq!(r("remove_const(:X, &b)"), vec!["X = 2"]);
        assert_eq!(r("remove_const(\"#{x}\")"), vec!["X = 2"]);
        assert_eq!(r("remove_const(\"X\n\")"), vec!["X = 2"]);
        assert!(r("remove_const(:X) { }").is_empty());
        // Top level: no namespaces, nothing removed.
        assert_eq!(ranges("X = 1\nremove_const :X\nX = 2\n"), vec!["X = 2"]);
        // A string naming a path.
        assert!(
            ranges("module M\n  A::B = 1\n  remove_const 'A::B'\n  A::B = 2\nend\n").is_empty()
        );
    }
}
