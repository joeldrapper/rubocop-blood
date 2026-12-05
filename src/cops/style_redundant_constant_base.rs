//! `Style/RedundantConstantBase`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every `cbase` (the leading `::` of a
//! constant) that has no `class`/`module` ancestor, not counting a class
//! whose superclass expression contains the `cbase`. The correction removes
//! the `::`. Nothing is reported when `Lint/ConstantResolution`'s resolved
//! `Enabled` (`Config#for_cop`) is truthy (`pending` included).
//! Parser-vs-Prism mapping:
//!
//! * A Parser `cbase` is the `::` (`delimiter_loc`) of a Prism
//!   `ConstantPathNode` or `ConstantPathTargetNode` without a parent (the
//!   targets of `::A ||= 1` and friends are `ConstantPathNode`s).
//! * A class's name (`class ::Foo`) and body count as inside the class, its
//!   superclass does not; a module counts everywhere, a `class << x` never.
//! * The project index (`AllCops/UseProjectIndex`) needs the `rubydex` gem,
//!   which is not installed, so upstream's `project_index` is always `nil`
//!   and `provably_unshadowed?` always false.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Visit};

pub const COP_NAME: &str = "Style/RedundantConstantBase";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantConstantBase),
    notes: "0 diffs: copdiff (spec+default+src, 1146 offenses), difftest repos+specs, -a/-A on repos and minicorpus; scratch configs: Enabled: true without --only, TargetRubyVersion 2.7/3.3/3.4, parser_prism vs parser_whitequark, Lint/ConstantResolution true/pending/false, UseProjectIndex (no rubydex: no-op), AutoCorrect: false; edge file with heredoc, CRLF, multibyte, &., numblock/itblock, pattern pins, casgn/masgn/for/rescue targets, superclass and sclass nesting.",
};

const MSG: &str = "Remove redundant `::`.";

pub struct RedundantConstantBase;

impl super::NativeCop for RedundantConstantBase {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let disabled = config
            .for_cop_owned("Lint/ConstantResolution")
            .enabled()
            .truthy();
        Ok(Box::new(Cfg { disabled }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Cfg {
    disabled: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.disabled {
            return vec![];
        }
        let mut w = Walker {
            nesting: 0,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    /// `class`/`module` ancestors that count for `module_nesting_ancestors_of`.
    nesting: usize,
    offenses: Vec<Offense>,
}

impl Walker {
    fn cbase(&mut self, delimiter: Location<'_>) {
        if self.nesting > 0 {
            return;
        }
        let (b, e) = (delimiter.start() as usize, delimiter.end() as usize);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            b,
            e,
            Some(vec![Edit {
                begin: b,
                end: e,
                replacement: vec![],
                replacement_json: None,
            }]),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_constant_path_node(&mut self, node: &ruby_prism::ConstantPathNode<'pr>) {
        if node.parent().is_none() {
            self.cbase(node.delimiter_loc());
        }
        ruby_prism::visit_constant_path_node(self, node);
    }

    fn visit_constant_path_target_node(&mut self, node: &ruby_prism::ConstantPathTargetNode<'pr>) {
        if node.parent().is_none() {
            self.cbase(node.delimiter_loc());
        }
        ruby_prism::visit_constant_path_target_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.nesting += 1;
        self.visit(&node.constant_path());
        self.nesting -= 1;
        if let Some(s) = node.superclass() {
            self.visit(&s);
        }
        self.nesting += 1;
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.nesting -= 1;
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.nesting += 1;
        ruby_prism::visit_module_node(self, node);
        self.nesting -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offsets(src: &str) -> Vec<(usize, usize)> {
        let parse = ruby_prism::parse(src.as_bytes());
        let mut w = Walker {
            nesting: 0,
            offenses: vec![],
        };
        w.visit(&parse.node());
        w.offenses.iter().map(|o| (o.begin, o.end)).collect()
    }

    #[test]
    fn top_level_and_superclass() {
        assert_eq!(offsets("::Bar::Baz"), vec![(0, 2)]);
        assert_eq!(offsets("class Foo < ::Bar\n  ::A\nend"), vec![(12, 14)]);
        assert!(offsets("class ::Foo; end").is_empty());
        assert!(offsets("module M; class Foo < ::Bar; end; end").is_empty());
        assert_eq!(offsets("class << self\n  ::Bar\nend"), vec![(16, 18)]);
        assert_eq!(offsets("::A, b = 1"), vec![(0, 2)]);
    }
}
