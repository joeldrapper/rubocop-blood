//! `Style/Attr`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags the selector of a receiverless `attr`
//! `send` with arguments (`command?(:attr) && arguments?`) unless
//! `allowed_context?`: the nearest ancestor of Parser type `class` or
//! `block` exists and is either a block that is not
//! `(block (send _ {:class_eval :module_eval}) ...)` or a node with a `def`
//! descendant named `attr` (`define_attr_method?`). With no such ancestor
//! (top level, `module`, `class << self`, `def` outside a class) it is
//! flagged.
//!
//! Parser-vs-Prism mapping:
//!
//! * `send` is a `CallNode` without receiver (no `&.`, which needs one);
//!   Parser's arguments are Prism's `arguments` plus a `&blk`
//!   (`BlockArgumentNode`), which is Parser's last argument.
//! * Parser's `class` is `ClassNode`; `module`/`sclass` (`ModuleNode`,
//!   `SingletonClassNode`) are neither type and are looked through.
//! * Parser's `block` wraps its send: `(block (send ...) args body)`, so a
//!   block is an ancestor of the call's receiver and arguments, and of the
//!   `attr` call carrying it (`attr :a do end` is allowed). Prism nests a
//!   `BlockNode` in the `CallNode`/`SuperNode`/`ForwardingSuperNode`, so the
//!   block's frame opens at that node. A `LambdaNode` is `(block (lambda)
//!   ...)`. Blocks with numbered or `it` parameters are `numblock`/`itblock`
//!   (from Ruby 2.7/3.4 on) and are looked through; below those versions
//!   they are plain blocks.
//! * `class_eval?`: the block's call is a `CallNode` without `&.` named
//!   `class_eval`/`module_eval` with no arguments (the pattern has no `...`
//!   after the method name), any receiver.
//! * `define_attr_method?` walks the whole class/block node (Parser's
//!   `each_descendant`, which for a block includes its send) for a
//!   `DefNode` without receiver (`def`, not `defs`) named `attr`.
//!
//! The correction replaces the selector with the replacement method (from
//! the *last* argument) and, when the *second* argument is `true`/`false`,
//! removes from the end of the first argument to the end of the second, as
//! upstream does (so `attr :a, :b, true` becomes `attr_accessor :a, :b,
//! true`).

use super::nodes::{Id, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/Attr";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Attr),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            edge cases at Ruby 2.7 and 3.4 (numblock/itblock), autocorrect -a/-A \
            on rails/mastodon/discourse and the spec corpus; no options",
};

pub struct Attr;

/// Which Prism blocks are Parser `numblock`/`itblock` for the target Ruby.
pub struct Config {
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for Attr {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters.
        let target = config.target_ruby_version();
        Ok(Box::new(Config {
            numblock: target >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.nodes(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(nodes: &NodeIndex<'_>, cfg: &Config) -> Vec<Offense> {
    let mut v = Checker {
        cfg,
        nodes,
        defines_attr: HashMap::new(),
        offenses: vec![],
    };
    for (id, call) in nodes.calls() {
        v.check_call(id, &call);
    }
    v.offenses
}

struct Checker<'a, 'pr> {
    cfg: &'a Config,
    nodes: &'a NodeIndex<'pr>,
    /// Cached `define_attr_method?`, by the id of the frame's scope.
    defines_attr: HashMap<Id, bool>,
    offenses: Vec<Offense>,
}

/// Whether the node at `id` holds `(def :attr ...)`.
fn find_attr_def(nodes: &NodeIndex<'_>, id: Id) -> bool {
    nodes.subtree(id).any(|d| {
        nodes
            .node(d)
            .as_def_node()
            .is_some_and(|def| def.receiver().is_none() && def.name().as_slice() == b"attr")
    })
}

fn is_boolean(node: &Node<'_>) -> bool {
    node.as_true_node().is_some() || node.as_false_node().is_some()
}

impl<'a, 'pr> Checker<'a, 'pr> {
    /// Whether a Prism block with these parameters is a Parser `block`.
    fn plain_block(&self, params: Option<Node<'pr>>) -> bool {
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() => !self.cfg.numblock,
            Some(p) if p.as_it_parameters_node().is_some() => !self.cfg.itblock,
            _ => true,
        }
    }

    /// Whether a Prism block is a Parser `block`.
    fn is_block(&self, block: Option<BlockNode<'_>>) -> bool {
        block.is_some_and(|b| self.plain_block(b.parameters()))
    }

    /// The innermost Parser `class` or `block` at or around node `id`: the
    /// id of the node `define_attr_method?` searches, `None` for a block
    /// that is not `class_eval?` (always allowed). A call's own block counts:
    /// its frame covers the whole call.
    fn frame(&self, id: Id) -> Option<Option<Id>> {
        let nodes = self.nodes;
        std::iter::once(id)
            .chain(nodes.ancestors(id))
            .find_map(|a| {
                let node = nodes.node(a);
                if let Some(call) = node.as_call_node() {
                    self.is_block(call.block().and_then(|b| b.as_block_node()))
                        .then(|| class_eval(&call).then_some(a))
                } else if let Some(sup) = node.as_super_node() {
                    self.is_block(sup.block().and_then(|b| b.as_block_node()))
                        .then_some(None)
                } else if let Some(sup) = node.as_forwarding_super_node() {
                    self.is_block(sup.block()).then_some(None)
                } else if let Some(lambda) = node.as_lambda_node() {
                    self.plain_block(lambda.parameters()).then_some(None)
                } else if node.as_class_node().is_some() {
                    Some(Some(a))
                } else {
                    None
                }
            })
    }

    /// `allowed_context?`
    fn allowed_context(&mut self, id: Id) -> bool {
        let Some(frame) = self.frame(id) else {
            return false;
        };
        let Some(scope) = frame else {
            return true;
        };
        let nodes = self.nodes;
        *self
            .defines_attr
            .entry(scope)
            .or_insert_with(|| find_attr_def(nodes, scope))
    }

    fn check_call(&mut self, id: Id, call: &CallNode<'pr>) {
        if call.receiver().is_some() || call.name().as_slice() != b"attr" {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        let mut args: Vec<Node<'pr>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            args.push(b);
        }
        if args.is_empty() || self.allowed_context(id) {
            return;
        }
        let replacement: &str = match args.last() {
            Some(n) if n.as_true_node().is_some() => "attr_accessor",
            _ => "attr_reader",
        };
        let (begin, end) = (selector.start() as usize, selector.end() as usize);
        let mut edits = vec![Edit {
            begin,
            end,
            replacement: replacement.as_bytes().to_vec(),
            replacement_json: None,
        }];
        if let Some(setter) = args.get(1).filter(|s| is_boolean(s)) {
            edits.push(Edit {
                begin: args[0].location().end() as usize,
                end: setter.location().end() as usize,
                replacement: vec![],
                replacement_json: None,
            });
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            format!("Do not use `attr`. Use `{replacement}` instead."),
            begin,
            end,
            Some(edits),
        ));
    }
}

/// `(block (send _ {:class_eval :module_eval}) ...)` on the block's call.
fn class_eval(call: &CallNode<'_>) -> bool {
    matches!(call.name().as_slice(), b"class_eval" | b"module_eval")
        && !call.is_safe_navigation()
        && call.arguments().is_none()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let cfg = Config {
            numblock: true,
            itblock: true,
        };
        let mut offs: Vec<(usize, String)> = check(&NodeIndex::build(&result.node()), &cfg)
            .into_iter()
            .map(|o| (o.begin, o.message))
            .collect();
        offs.sort();
        offs
    }

    const READER: &str = "Do not use `attr`. Use `attr_reader` instead.";
    const ACCESSOR: &str = "Do not use `attr`. Use `attr_accessor` instead.";

    #[test]
    fn flags_attr() {
        assert_eq!(run("attr :a"), vec![(0, READER.into())]);
        assert_eq!(run("attr :a, true"), vec![(0, ACCESSOR.into())]);
        assert_eq!(run("attr :a, false"), vec![(0, READER.into())]);
        assert_eq!(run("class A\n  attr :a\nend"), vec![(10, READER.into())]);
        assert_eq!(run("module A\n  attr :a\nend"), vec![(11, READER.into())]);
        assert_eq!(
            run("A.class_eval do\n  attr :a\nend"),
            vec![(18, READER.into())]
        );
        assert_eq!(run("A.module_eval { attr :a }"), vec![(16, READER.into())]);
        assert_eq!(run("class A\n  foo { _1; attr :a }\nend").len(), 1);
        assert_eq!(run("attr(&b)").len(), 1);
    }

    #[test]
    fn skips_allowed() {
        assert!(run("func(attr)").is_empty());
        assert!(run("x.attr arg").is_empty());
        assert!(run("attr()").is_empty());
        assert!(run("foo do\n  attr :a\nend").is_empty());
        assert!(run("-> { attr :a }").is_empty());
        assert!(run("attr :a do end").is_empty());
        assert!(run("A.class_eval(x) { attr :a }").is_empty());
        assert!(run("A&.class_eval { attr :a }").is_empty());
        assert!(run("class A\n  def attr(*); end\n  attr :a\nend").is_empty());
        assert!(run("A.class_eval { def attr; end; attr :a }").is_empty());
    }

    #[test]
    fn defs_attr_does_not_count() {
        assert_eq!(
            run("class A\n  def self.attr; end\n  attr :a\nend").len(),
            1
        );
    }
}
