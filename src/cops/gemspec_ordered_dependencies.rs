//! `Gemspec/OrderedDependencies`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) searches the whole AST (`def_node_search`,
//! Parser pre-order) for
//! `(send (lvar _) {:add_dependency :add_runtime_dependency
//! :add_development_dependency} (str _) ...)`. Each consecutive pair
//! (previous, current) of those, in search order, is an offense on
//! `current` when `current` starts on the line right after `previous` ends,
//! `current`'s canonical name sorts before `previous`'s, and both call the
//! same method (checked in that order). All of that but the matcher and
//! the same-method condition is the shared `OrderedGemNode` mixin ported in
//! [`super::bundler_ordered_gems::ordered_gem_node`] (declaration search,
//! `str` check, comment association, message, correction).
//!
//! Parser shapes over Prism:
//!
//! * `send`: a `CallNode` that is not safe navigation (`&.` is `csend`);
//!   with a literal block it is the `send` inside Parser's `block`;
//! * `(lvar _)`: a `LocalVariableReadNode` (including `_1`), or an
//!   `ItLocalVariableReadNode` when the target Ruby is 3.4 or later (Parser
//!   for older targets reads a bare `it` as `(send nil :it)`);
//! * `(str _)`: see [`ordered_gem_node::parser_str`].

use super::bundler_ordered_gems::ordered_gem_node;
use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Gemspec/OrderedDependencies";

const MSG: &str = "Dependencies should be sorted in an alphabetical order within their section of the gemspec. Dependency `%<previous>s` should appear before `%<current>s`.";

const METHODS: [&[u8]; 3] = [
    b"add_dependency",
    b"add_runtime_dependency",
    b"add_development_dependency",
];

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&OrderedDependencies),
    notes: "0 diffs: spec corpus, corpus (own/default config), -a/-A, extra fixtures (ConsiderPunctuation, it/_1/csend receivers); uses the OrderedGemNode mixin from bundler_ordered_gems",
};

pub struct OrderedDependencies;

struct Cfg {
    opts: ordered_gem_node::Options,
    ruby34: bool,
}

impl super::NativeCop for OrderedDependencies {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            opts: ordered_gem_node::Options::from_config(cop_config),
            ruby34: config.target_ruby_version() >= 3.4,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl Cfg {
    /// The matcher minus the `(str _)`, which
    /// [`ordered_gem_node::declarations`] checks.
    fn dependency_call(&self, call: &CallNode<'_>) -> bool {
        if call.is_safe_navigation() || !METHODS.contains(&call.name().as_slice()) {
            return false;
        }
        match call.receiver() {
            Some(Node::LocalVariableReadNode { .. }) => true,
            Some(Node::ItLocalVariableReadNode { .. }) => self.ruby34,
            _ => false,
        }
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let decls = ordered_gem_node::declarations(file, |c| self.dependency_call(c));
        ordered_gem_node::check(
            file,
            &decls,
            &self.opts,
            COP_NAME,
            |previous, current| {
                MSG.replace("%<previous>s", previous)
                    .replace("%<current>s", current)
            },
            |previous, current| previous.method == current.method,
        )
    }
}
