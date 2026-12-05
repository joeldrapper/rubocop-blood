//! `Gemspec/AddRuntimeDependency`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) handles `on_send` only (no `csend` alias),
//! restricted to `add_runtime_dependency`: a send with a receiver and at
//! least one argument is reported at its selector with
//! ``Use `add_dependency` instead of `add_runtime_dependency`.``, and the
//! correction replaces the selector with `add_dependency`. There is no
//! configuration beyond `Include` (`**/*.gemspec`, handled by the runner).
//!
//! Parser shapes over Prism:
//!
//! * The Parser `send` is a non-safe-navigation `CallNode` named
//!   `add_runtime_dependency` (`.` or `::`, any receiver including `self`).
//!   A literal block does not matter: Parser's `block` wraps the `send`,
//!   which `on_send` still sees. Op-assigns (`x.add_runtime_dependency ||=
//!   y`) are argument-less sends in Parser and other node types in Prism;
//!   multiple-assignment targets are `=`-suffixed. Neither matches.
//! * Parser's arguments are Prism's plus a `&blk` block argument, so
//!   `spec.add_runtime_dependency(&b)` is reported.

use super::util::{has_parser_args, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Visit};

pub const COP_NAME: &str = "Gemspec/AddRuntimeDependency";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AddRuntimeDependency),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), -a/-A (corpus difftest + spec mini corpus), \
            fixtures (offenses and -a/-A): receiver forms (self, ::, cbase const, chained, nested), csend, \
            no receiver/no args, splat/kwsplat/&blk args, blocks, heredoc, xstr, op-assign/setter/masgn, \
            _1/it at TargetRubyVersion 2.6 and 3.4, disable directives, CRLF, ISO-8859-1 magic encoding, \
            Include override and non-gemspec files",
};

const MSG: &str = "Use `add_dependency` instead of `add_runtime_dependency`.";

pub struct AddRuntimeDependency;

struct Cfg;

impl super::NativeCop for AddRuntimeDependency {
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

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !node.is_safe_navigation()
            && node.name().as_slice() == b"add_runtime_dependency"
            && node.receiver().is_some()
            && has_parser_args(node)
            && let Some(sel) = node.message_loc()
        {
            let (begin, end) = (sel.start() as usize, sel.end() as usize);
            let edit = Edit {
                begin,
                end,
                replacement: b"add_dependency".to_vec(),
                replacement_json: None,
            };
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                begin,
                end,
                Some(vec![edit]),
            ));
        }
        ruby_prism::visit_call_node(self, node);
    }
}
