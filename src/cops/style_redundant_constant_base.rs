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

use super::nodes::{Id, Kind, NodeIndex};
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::Location;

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
        scan(file.nodes())
    }
}

/// Every offense of the file, in walk order.
fn scan(nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut offenses = vec![];
    for id in nodes.ids_of_any(&[Kind::ConstantPathNode, Kind::ConstantPathTargetNode]) {
        let node = nodes.node(id);
        let delimiter = if let Some(n) = node.as_constant_path_node() {
            if n.parent().is_some() {
                continue;
            }
            n.delimiter_loc()
        } else {
            let n = node
                .as_constant_path_target_node()
                .expect("a ConstantPathTargetNode");
            if n.parent().is_some() {
                continue;
            }
            n.delimiter_loc()
        };
        if !nested(nodes, id) {
            offenses.push(cbase(delimiter));
        }
    }
    offenses
}

/// Whether `id` has a `class`/`module` ancestor that counts for
/// `module_nesting_ancestors_of`: any module, or a class unless `id` is in
/// its superclass.
fn nested(nodes: &NodeIndex<'_>, id: Id) -> bool {
    let mut child = id;
    for a in nodes.ancestors(id) {
        let n = nodes.node(a);
        if n.as_module_node().is_some() {
            return true;
        }
        if let Some(c) = n.as_class_node() {
            // A class's children (name, superclass, body) don't overlap.
            let l = nodes.node(child).location();
            let in_superclass = c.superclass().is_some_and(|s| {
                s.location().start() == l.start() && s.location().end() == l.end()
            });
            if !in_superclass {
                return true;
            }
        }
        child = a;
    }
    false
}

fn cbase(delimiter: Location<'_>) -> Offense {
    let (b, e) = (delimiter.start() as usize, delimiter.end() as usize);
    offense(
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
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offsets(src: &str) -> Vec<(usize, usize)> {
        let parse = ruby_prism::parse(src.as_bytes());
        let nodes = NodeIndex::build(&parse.node());
        scan(&nodes).iter().map(|o| (o.begin, o.end)).collect()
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
