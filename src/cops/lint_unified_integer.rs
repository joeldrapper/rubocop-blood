//! `Lint/UnifiedInteger`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `const` node matching
//! `(:const {nil? (:cbase)} ${:Fixnum :Bignum})` over the whole node, with
//! the message naming the constant, and replaces `node.loc.name` with
//! `Integer` unless `target_ruby_version <= 2.3` (the corrector block then
//! does nothing, so the offense is not correctable). Parser-vs-Prism mapping:
//!
//! * `(const nil :Fixnum)` = a Prism ConstantReadNode: wherever Prism puts
//!   one (a call receiver or argument, a `class`/`module` name, a `defs`
//!   receiver, a pattern, a `rescue` list, a constant path's parent, the
//!   value of a `{Fixnum:}` shorthand pair), Parser has a `const`. In a
//!   shorthand pair Prism's ConstantReadNode spans `Fixnum:`; Parser's
//!   `const` and its `loc.name` span `Fixnum` (so the correction renames the
//!   key too: `{Integer:}`, as upstream does).
//! * `(const (cbase) :Fixnum)` = a Prism ConstantPathNode without a parent.
//!   `loc.name` is Prism's `name_loc`.
//! * Constant assignments are Parser `casgn`, not `const`: Prism's
//!   ConstantWriteNode, ConstantTargetNode and the `Constant*WriteNode`s
//!   hold no ConstantReadNode. The `ConstantPath*WriteNode`s, though, hold
//!   their target as a ConstantPathNode (`::Fixnum = 1`, `::Fixnum ||= 1`),
//!   which is not a `const`: only its parent (a `const` scope of the
//!   `casgn`) is visited. ConstantPathTargetNode (multiple assignment,
//!   `rescue => ::Fixnum`, `for ::Fixnum in`) is its own type and is
//!   likewise only entered for its parent.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    ConstantPathAndWriteNode, ConstantPathNode, ConstantPathOperatorWriteNode,
    ConstantPathOrWriteNode, ConstantPathWriteNode, ConstantReadNode, ImplicitNode, Location,
    Visit,
};

pub const COP_NAME: &str = "Lint/UnifiedInteger";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnifiedInteger),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), -a/-A on rails/mastodon/discourse and the rubocop spec corpus, TargetRubyVersion 2.3 (uncorrectable) vs 3.4, `{Fixnum:}` shorthand and `::Fixnum = 1`-style casgn targets. No options.",
};

pub struct UnifiedInteger;

pub struct Cfg {
    /// `target_ruby_version > 2.3`: the corrector replaces the name.
    correct: bool,
}

impl super::NativeCop for UnifiedInteger {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            correct: config.target_ruby_version() > 2.3,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            correct: self.correct,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    correct: bool,
    offenses: Vec<Offense>,
}

impl Walker {
    /// `on_const` for a `const` spanning `node` whose name is at `name`.
    fn on_const(&mut self, const_name: &[u8], node: (usize, usize), name: (usize, usize)) {
        let klass = match const_name {
            b"Fixnum" => "Fixnum",
            b"Bignum" => "Bignum",
            _ => return,
        };
        let (begin, end) = node;
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let edits = self.correct.then(|| {
            vec![Edit {
                begin: name.0,
                end: name.1,
                replacement: b"Integer".to_vec(),
                replacement_json: None,
            }]
        });
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("Use `Integer` instead of `{klass}`."),
            begin,
            end,
            edits,
        ));
    }

    /// A `casgn` target held as a ConstantPathNode: only its scope is a
    /// `const`.
    fn visit_casgn_target(&mut self, target: &ConstantPathNode<'_>) {
        if let Some(parent) = target.parent() {
            self.visit(&parent);
        }
    }
}

fn span(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_constant_read_node(&mut self, node: &ConstantReadNode<'pr>) {
        let loc = span(&node.location());
        self.on_const(node.name().as_slice(), loc, loc);
    }

    /// The value of a `{Fixnum:}` shorthand pair: Parser's `const` (and its
    /// `loc.name`) is the label without its colon, where Prism's
    /// ConstantReadNode includes it.
    fn visit_implicit_node(&mut self, node: &ImplicitNode<'pr>) {
        match node.value().as_constant_read_node() {
            Some(c) => {
                let (begin, end) = span(&c.location());
                let loc = (begin, end - 1);
                self.on_const(c.name().as_slice(), loc, loc);
            }
            None => ruby_prism::visit_implicit_node(self, node),
        }
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        if node.parent().is_none() {
            self.on_const(
                node.name().map_or(&[][..], |n| n.as_slice()),
                span(&node.location()),
                span(&node.name_loc()),
            );
        }
        ruby_prism::visit_constant_path_node(self, node);
    }

    fn visit_constant_path_write_node(&mut self, node: &ConstantPathWriteNode<'pr>) {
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

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }
}
