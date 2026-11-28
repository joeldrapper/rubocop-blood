//! `Security/YAMLLoad`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (no `csend` alias):
//!
//! ```text
//! (send (const {nil? cbase} :YAML) :load ...)
//! ```
//!
//! and reports the selector with `Prefer using `YAML.safe_load` over
//! `YAML.load`.`, correcting it by replacing the selector with `safe_load`
//! (`SafeAutoCorrect: false`). The class has `maximum_target_ruby_version
//! 3.0`, which the runner applies from `vendor/rubocop/registry.json`. There
//! is no other configuration.
//!
//! Parser shapes over Prism:
//!
//! * A Parser `send` named `load` with a `YAML` receiver is a
//!   non-safe-navigation `CallNode` (`.` or `::`), with any arguments
//!   (`...` matches none, a `&blk`, anything); a literal block does not
//!   matter (Parser's `block` wraps the `send`, and `on_send` still sees it).
//! * Op-assigns (`YAML.load += 1`, `||=`, `&&=`) are Parser `op_asgn`/
//!   `or_asgn`/`and_asgn` around an argument-less `send` `YAML.load`, which
//!   the commissioner visits, so they are reported too: Prism's
//!   `Call{Operator,Or,And}WriteNode` with read name `load`. A
//!   multiple-assignment target is a `load=` send and never matches.
//! * The receiver is a `ConstantReadNode` or a parentless `ConstantPathNode`
//!   (a parenthesized `(YAML)` is a `begin` and does not match).

use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, Location, Node, Visit,
};

pub const COP_NAME: &str = "Security/YAMLLoad";

const MSG: &str = "Prefer using `YAML.safe_load` over `YAML.load`.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&YamlLoad),
    notes: "0 diffs: spec corpus, corpus (own/default config), -a/-A (specs, corpus)",
};

pub struct YamlLoad;

struct Cfg;

impl super::NativeCop for YamlLoad {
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

impl Walker {
    /// Checks a Parser `send` with this receiver, name and selector.
    fn check(
        &mut self,
        safe_nav: bool,
        receiver: Option<Node<'_>>,
        name: &[u8],
        selector: Option<Location<'_>>,
    ) {
        if safe_nav || name != b"load" || !receiver.is_some_and(|r| is_global_const(&r, &[b"YAML"]))
        {
            return;
        }
        let Some(sel) = selector else { return };
        let (begin, end) = (sel.start() as usize, sel.end() as usize);
        let edit = Edit {
            begin,
            end,
            replacement: b"safe_load".to_vec(),
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(
            node.is_safe_navigation(),
            node.receiver(),
            node.name().as_slice(),
            node.message_loc(),
        );
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        self.check(
            node.is_safe_navigation(),
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        self.check(
            node.is_safe_navigation(),
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        self.check(
            node.is_safe_navigation(),
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
        ruby_prism::visit_call_and_write_node(self, node);
    }
}
