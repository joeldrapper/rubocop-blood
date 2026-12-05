//! `Lint/RefinementImportMethods`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a receiverless `include`/`prepend` send
//! whose Parser parent is a `block` (not `numblock`/`itblock`) whose method
//! is `refine` (any receiver, `.` or `&.`), at the selector, and replaces the
//! selector with `import_methods`. The message says "deprecated in Ruby 3.1"
//! for `TargetRubyVersion` 3.1 and "removed in Ruby 3.2" for 3.2 or later;
//! the runner applies `minimum_target_ruby_version 3.1`.
//!
//! Parser-vs-Prism mapping:
//!
//! * The `refine` block = a CallNode named `refine` whose `block` is a
//!   BlockNode. Its parameters decide the Parser type: a
//!   NumberedParametersNode makes it a `numblock` (target >= 2.7, always
//!   here), an ItParametersNode an `itblock` when the target is 3.4 or later
//!   (a plain `block` before that); neither is `block_type?`.
//! * The send's parent is the block only when it is the block's whole body:
//!   a StatementsNode with exactly one statement (two or more are a `begin`
//!   in Parser; a `rescue`/`ensure` body is a BeginNode in Prism, a
//!   `rescue`/`ensure` node in Parser; `(include Bar)` is a `begin`).
//! * The send = that statement as a CallNode without receiver named
//!   `include`/`prepend`, without a literal block (`include Bar do end` is
//!   a `block` whose parent is the refine block; a block-pass is an
//!   argument in Parser, so `include(&b)` still counts).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/RefinementImportMethods";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RefinementImportMethods),
    notes: "0 diffs: spec corpus, 10 repo dirs, TargetRubyVersion 3.0/3.1/3.3 on 2 repos, edge files at 3.0-3.4 (it/numblock, CRLF, BOM, heredoc, rescue/ensure bodies); autocorrect a/A 0 diffs",
};

pub struct RefinementImportMethods;

pub struct Cfg {
    ruby: f64,
    /// `Config#it_block`: `it` blocks are `itblock`s.
    itblock: bool,
}

impl super::NativeCop for RefinementImportMethods {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            ruby: config.target_ruby_version(),
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn check(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"refine" {
            return;
        }
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        match block.parameters() {
            Some(Node::NumberedParametersNode { .. }) => return,
            Some(Node::ItParametersNode { .. }) if self.cfg.itblock => return,
            _ => {}
        }
        let Some(stmts) = block.body().and_then(|b| b.as_statements_node()) else {
            return;
        };
        let body = stmts.body();
        if body.len() != 1 {
            return;
        }
        let Some(send) = body.iter().next().and_then(|n| n.as_call_node()) else {
            return;
        };
        let name = send.name();
        let name = name.as_slice();
        if send.receiver().is_some()
            || !(name == b"include" || name == b"prepend")
            || send.block().is_some_and(|b| b.as_block_node().is_some())
        {
            return;
        }
        let Some(sel) = send.message_loc() else {
            return;
        };
        let current = std::str::from_utf8(name).unwrap_or_default();
        let message = if self.cfg.ruby >= 3.2 {
            format!(
                "Use `import_methods` instead of `{current}` because it was removed in Ruby 3.2."
            )
        } else {
            format!(
                "Use `import_methods` instead of `{current}` because it is deprecated in Ruby 3.1."
            )
        };
        let (begin, end) = (sel.start() as usize, sel.end() as usize);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: b"import_methods".to_vec(),
                replacement_json: None,
            }]),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}
