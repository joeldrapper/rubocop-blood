//! `Gemspec/RubyVersionGlobalsUsage`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports, in `on_const`, every Parser `const`
//! node that is `ruby_version?`:
//!
//! ```text
//! { (const {cbase nil?} :RUBY_VERSION)
//!   (const (const {cbase nil?} :Ruby) :VERSION) }
//! ```
//!
//! with `Do not use `<node.source>` in gemspec file.` on the whole node, not
//! correctable, at the department's `convention` severity (the `warning` in
//! `default.yml` is a `Severity` override the runner applies).
//!
//! The other half of its condition, `gem_specification(processed_source.ast)`
//! from `GemspecHelp` (see
//! [`super::gemspec_attribute_assignment::gemspec_help`]), is a
//! `def_node_search` called without a block: it returns an enumerator, which
//! is always truthy. So the cop reports these constants anywhere in a
//! gemspec file, whether or not it has a `Gem::Specification.new` block, and
//! nothing from the mixin is needed here.
//!
//! # Parser `const` over Prism
//!
//! * `RUBY_VERSION` is a `ConstantReadNode`; `::RUBY_VERSION`, `Ruby::VERSION`
//!   and `::Ruby::VERSION` are `ConstantPathNode`s (a missing parent is
//!   `cbase`; `Ruby` is a `ConstantReadNode` or a parentless
//!   `ConstantPathNode`). Any other scope (`Foo::RUBY_VERSION`,
//!   `foo::RUBY_VERSION`, `Foo::Ruby::VERSION`) does not match. These nodes
//!   are `const`s wherever they appear: class/module names, `class <<`,
//!   `def X.m`, `rescue` lists, patterns.
//! * Constant assignment targets are Parser `casgn`s, not `const`s: a
//!   `ConstantWriteNode`/`ConstantTargetNode`/`Constant*WriteNode` has no
//!   constant child, and the `ConstantPathNode` target of a
//!   `ConstantPath*WriteNode` is the `casgn` itself, so only its parent (the
//!   `casgn`'s scope, a `const` when it is one) is visited.
//!   `ConstantPathTargetNode` (multiple assignment, `rescue =>`, `for`) is
//!   its own node type and the default visitor already visits just its
//!   parent.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    ConstantPathAndWriteNode, ConstantPathNode, ConstantPathOperatorWriteNode,
    ConstantPathOrWriteNode, ConstantPathWriteNode, ConstantReadNode, Node, Visit,
};

pub const COP_NAME: &str = "Gemspec/RubyVersionGlobalsUsage";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RubyVersionGlobalsUsage),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest --only; fixtures (rubocop 1.92.3 emacs/copdiff) for RUBY_VERSION/::RUBY_VERSION/Ruby::VERSION/::Ruby::VERSION, scoped non-matches (Foo::, foo::, Foo::Ruby::), nested Ruby::VERSION::X, dstr/heredoc/xstr/%W/regexp/dsym interpolation, class/module/def-self/class << names, casgn targets (=, ||=, +=, &&=, masgn, rescue =>, for), rescue lists, patterns, defined?, csend args, _1/it blocks at TargetRubyVersion 2.6/3.4, disable directive, ISO-8859-1 magic encoding, CRLF + invalid UTF-8, Gemfile/.rb excluded, Include override, Severity override, Enabled false; not correctable; `gem_specification` without a block is always truthy upstream",
};

pub struct RubyVersionGlobalsUsage;

struct Cfg;

impl super::NativeCop for RubyVersionGlobalsUsage {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut finder = Finder {
            file,
            offenses: Vec::new(),
        };
        finder.visit(&file.parse.node());
        finder.offenses
    }
}

struct Finder<'f, 'a> {
    file: &'f super::FileContext<'a>,
    offenses: Vec<Offense>,
}

impl Finder<'_, '_> {
    fn add(&mut self, begin: usize, end: usize) {
        let message = format!(
            "Do not use `{}` in gemspec file.",
            self.file.source.text(begin, end)
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            None,
        ));
    }

    /// `(const {cbase nil?} name)` for a Prism node.
    fn top_level_const(node: &Node<'_>, name: &[u8]) -> bool {
        if let Some(c) = node.as_constant_read_node() {
            return c.name().as_slice() == name;
        }
        if let Some(p) = node.as_constant_path_node() {
            return p.parent().is_none() && p.name().is_some_and(|n| n.as_slice() == name);
        }
        false
    }

    /// `ruby_version?` for a `ConstantPathNode` that is a Parser `const`.
    fn ruby_version_path(node: &ConstantPathNode<'_>) -> bool {
        let Some(name) = node.name() else {
            return false;
        };
        match node.parent() {
            None => name.as_slice() == b"RUBY_VERSION",
            Some(parent) => {
                name.as_slice() == b"VERSION" && Self::top_level_const(&parent, b"Ruby")
            }
        }
    }

    /// The `casgn` target of a `ConstantPath*WriteNode`: only its scope is a
    /// Parser child.
    fn visit_casgn_target(&mut self, target: &ConstantPathNode<'_>) {
        if let Some(parent) = target.parent() {
            self.visit(&parent);
        }
    }
}

impl<'pr> Visit<'pr> for Finder<'_, '_> {
    fn visit_constant_read_node(&mut self, node: &ConstantReadNode<'pr>) {
        if node.name().as_slice() == b"RUBY_VERSION" {
            let loc = node.location();
            self.add(loc.start() as usize, loc.end() as usize);
        }
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        if Self::ruby_version_path(node) {
            let loc = node.location();
            self.add(loc.start() as usize, loc.end() as usize);
        }
        ruby_prism::visit_constant_path_node(self, node);
    }

    fn visit_constant_path_write_node(&mut self, node: &ConstantPathWriteNode<'pr>) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_or_write_node(&mut self, node: &ConstantPathOrWriteNode<'pr>) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_and_write_node(&mut self, node: &ConstantPathAndWriteNode<'pr>) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }
}
