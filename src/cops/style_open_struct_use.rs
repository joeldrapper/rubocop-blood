//! `Style/OpenStructUse`, matched on Prism's AST.
//!
//! Upstream (`on_const`) flags every Parser `const` node matching
//! `(const {nil? (cbase)} :OpenStruct)`, unless the node is the first child
//! of a `class` or `module` node (the name of a hand-rolled class). No
//! autocorrect.
//!
//! Parser `const` nodes are Prism `ConstantReadNode`s and `ConstantPathNode`s
//! (a parentless one is `::OpenStruct`). Two Prism shapes are not Parser
//! `const`s and are skipped:
//!
//! - the name of a class or module (`class OpenStruct`, `module
//!   ::OpenStruct`), which upstream excludes explicitly; a superclass or a
//!   body is not the first child, so `class A < OpenStruct` is flagged;
//! - the target of `::OpenStruct = v` (and `+=`, `||=`, `&&=`), a
//!   `ConstantPathNode` in Prism but `(casgn (cbase) :OpenStruct)` in Parser.
//!   Plain constant writes and multiple-assignment targets have their own
//!   Prism node types, so they never reach the const callbacks.
//!
//! Scopes are still Parser `const`s: `OpenStruct::Foo` and
//! `class OpenStruct::Foo` flag the inner `OpenStruct`.

use crate::offense::{Offense, Severity};
use ruby_prism::{
    ClassNode, ConstantPathAndWriteNode, ConstantPathNode, ConstantPathOperatorWriteNode,
    ConstantPathOrWriteNode, ConstantPathWriteNode, ConstantReadNode, Location, ModuleNode, Node,
    Visit,
};

pub const COP_NAME: &str = "Style/OpenStructUse";

const MSG: &str =
    "Avoid using `OpenStruct`; use `Struct`, `Hash`, a class or test doubles instead.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OpenStructUse),
    notes: "0 diffs: spec corpus, src+default repos, repo and spec-suite difftests; no options, no autocorrect",
};

pub struct OpenStructUse;

struct Configured;

impl super::NativeCop for OpenStructUse {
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
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node())
    }
}

pub fn check(root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        offenses: vec![],
        skip: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
    /// Ranges of Prism constant nodes that are not Parser `const`s to
    /// flag: class/module names and `::Name` write targets.
    skip: Vec<(usize, usize)>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl Checker {
    fn on_const(&mut self, node: &Node<'_>) {
        if !super::util::is_global_const(node, &[b"OpenStruct"]) {
            return;
        }
        let mut r = range(&node.location());
        // A shorthand hash value (`{OpenStruct:}`) is a ConstantReadNode
        // whose location includes the label's colon; Parser's `const` doesn't.
        if node.location().as_slice().ends_with(b":") {
            r.1 -= 1;
        }
        if let Some(i) = self.skip.iter().position(|s| *s == r) {
            self.skip.swap_remove(i);
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: r.0,
            end: r.1,
            correctable: false,
            ..Default::default()
        });
    }

    fn skip_node(&mut self, node: &Node<'_>) {
        if super::util::is_global_const(node, &[b"OpenStruct"]) {
            self.skip.push(range(&node.location()));
        }
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_constant_read_node(&mut self, node: &ConstantReadNode<'pr>) {
        self.on_const(&node.as_node());
        ruby_prism::visit_constant_read_node(self, node);
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        self.on_const(&node.as_node());
        ruby_prism::visit_constant_path_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        self.skip_node(&node.constant_path());
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.skip_node(&node.constant_path());
        ruby_prism::visit_module_node(self, node);
    }

    fn visit_constant_path_write_node(&mut self, node: &ConstantPathWriteNode<'pr>) {
        self.skip_node(&node.target().as_node());
        ruby_prism::visit_constant_path_write_node(self, node);
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        self.skip_node(&node.target().as_node());
        ruby_prism::visit_constant_path_operator_write_node(self, node);
    }

    fn visit_constant_path_or_write_node(&mut self, node: &ConstantPathOrWriteNode<'pr>) {
        self.skip_node(&node.target().as_node());
        ruby_prism::visit_constant_path_or_write_node(self, node);
    }

    fn visit_constant_path_and_write_node(&mut self, node: &ConstantPathAndWriteNode<'pr>) {
        self.skip_node(&node.target().as_node());
        ruby_prism::visit_constant_path_and_write_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(src: &str) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut o: Vec<_> = check(&result.node())
            .into_iter()
            .map(|o| (o.begin, src[o.begin..o.end].to_string()))
            .collect();
        o.sort();
        o.into_iter().map(|(_, s)| s).collect()
    }

    #[test]
    fn flags_uses() {
        assert_eq!(found("OpenStruct"), vec!["OpenStruct"]);
        assert_eq!(found("a = ::OpenStruct.new(a: 1)"), vec!["::OpenStruct"]);
        assert_eq!(found("class A < OpenStruct; end"), vec!["OpenStruct"]);
        assert_eq!(found("X = Class.new(::OpenStruct)"), vec!["::OpenStruct"]);
        assert_eq!(found("OpenStruct::Foo"), vec!["OpenStruct"]);
        assert_eq!(found("class OpenStruct::Foo; end"), vec!["OpenStruct"]);
        assert_eq!(found("::OpenStruct::X = 1"), vec!["::OpenStruct"]);
        assert_eq!(found("OpenStruct::X, a = 1"), vec!["OpenStruct"]);
        assert_eq!(found("class << OpenStruct; end"), vec!["OpenStruct"]);
        assert_eq!(
            found("class OpenStruct < OpenStruct; OpenStruct; end"),
            vec!["OpenStruct", "OpenStruct"]
        );
    }

    #[test]
    fn skips_non_uses() {
        assert!(found("class A < SomeNamespace::OpenStruct; end").is_empty());
        assert!(found("module N; class OpenStruct; end; end").is_empty());
        assert!(found("module ::OpenStruct; end").is_empty());
        assert!(found("OpenStruct = 1; ::OpenStruct = 1; ::OpenStruct ||= 1").is_empty());
        assert!(found("::OpenStruct += 1; ::OpenStruct &&= 1").is_empty());
        assert!(found("OpenStruct, ::OpenStruct = 1, 2").is_empty());
        assert!(found("foo::OpenStruct; Foo::OpenStruct").is_empty());
    }
}
