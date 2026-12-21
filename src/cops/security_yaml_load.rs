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

use super::nodes::Kind;
use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Security/YAMLLoad";

const MSG: &str = "Prefer using `YAML.safe_load` over `YAML.load`.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&YamlLoad),
    notes: "0 diffs: spec corpus, 10 corpus variants (difftest + copdiff), src corpus at \
            TargetRubyVersion 2.7, -a/-A (corpus, spec mini corpus), fixtures at TargetRubyVersion \
            2.0/2.2/2.5/2.6/2.7/3.0/3.1/3.2/3.3/3.4 and from .ruby-version (2.7, 3.1) and gemspec \
            required_ruby_version (2.5), each with -a/-A: cbase, Foo::YAML, csend, YAML::load, \
            no-args/parens, blocks (_1/it/&blk), op-assigns, setters/masgn, (YAML), multiline \
            receivers, heredoc/dstr/xstr interpolation, defined?, lambdas, disable/enable \
            directives (an enable directive reports at 3.1+ like upstream), CRLF, ISO-8859-1",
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
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            w.on_node(nodes.node(id));
        }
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

impl<'pr> Walker {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'pr>) {
        if let Some(node) = n.as_call_node() {
            let node = &node;
            self.check(
                node.is_safe_navigation(),
                node.receiver(),
                node.name().as_slice(),
                node.message_loc(),
            );
        } else if let Some(node) = n.as_call_operator_write_node() {
            let node = &node;
            self.check(
                node.is_safe_navigation(),
                node.receiver(),
                node.read_name().as_slice(),
                node.message_loc(),
            );
        } else if let Some(node) = n.as_call_or_write_node() {
            let node = &node;
            self.check(
                node.is_safe_navigation(),
                node.receiver(),
                node.read_name().as_slice(),
                node.message_loc(),
            );
        } else if let Some(node) = n.as_call_and_write_node() {
            let node = &node;
            self.check(
                node.is_safe_navigation(),
                node.receiver(),
                node.read_name().as_slice(),
                node.message_loc(),
            );
        }
    }
}
