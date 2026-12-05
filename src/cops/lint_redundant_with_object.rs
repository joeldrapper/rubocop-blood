//! `Lint/RedundantWithObject`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_block`/`on_numblock`/
//! `on_itblock`:
//!
//! ```text
//! {
//!   (block    $(call _ {:each_with_object :with_object} _) (args (arg _)) ...)
//!   (numblock $(call _ {:each_with_object :with_object} _) 1 ...)
//!   (itblock  $(call _ {:each_with_object :with_object} _) _ ...)
//! }
//! ```
//!
//! and flags from the send's selector to the send's end. Parser-vs-Prism
//! mapping:
//!
//! * `block`/`numblock`/`itblock` with a `call` = a Prism CallNode whose
//!   `block` is a BlockNode (a `&blk` BlockArgumentNode is a Parser argument,
//!   not a block, and cannot sit beside a literal block anyway). `call _`
//!   takes any receiver, none included, and `send` or `csend` (`&.`).
//! * Exactly one Parser argument (`_`) = one entry in Prism's `arguments`
//!   (a splat, a keyword hash or `...` are each one node in both ASTs).
//! * `(args (arg _))` = a BlockParametersNode without block locals
//!   (`|v; x|` adds a Parser `shadowarg`) whose ParametersNode has exactly
//!   one RequiredParameterNode (a `|(v)|` MultiTargetNode is an `mlhs`) and
//!   nothing else, except an ImplicitRestNode: Parser drops the trailing
//!   comma of `|v,|` and gives `(args (arg :v))`.
//! * `numblock ... 1` = NumberedParametersNode with `maximum == 1`, when the
//!   target Ruby is 2.7 or later (before that Parser reads `_1` as a plain
//!   name and the block has empty `args`, which never matches).
//! * `itblock` = ItParametersNode, when the target Ruby is 3.4 or later
//!   (before that Parser gives a `block` with empty `args`).
//! * The send's Parser end = `util::send_range` (without the block).
//!
//! Correction, as upstream: `each_with_object` replaces the range with
//! `each`; `with_object` removes the range and `send.loc.dot` (`.`, `&.` or
//! `::`). Both are only `replace` calls, so they are `edits`. Upstream bug
//! reproduced: a receiverless `with_object(x) { |v| }` has no dot, and
//! `corrector.remove(nil)` raises `TypeError` inside the corrector block, so
//! no offense is added and the error is reported for the block node (unless
//! a directive disables the offense, when the block does not run).

use super::util::{BlockKind, block_kind, literal_block, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Visit};

pub const COP_NAME: &str = "Lint/RedundantWithObject";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantWithObject),
    notes: "spec corpus, 5 repos own + default config (no options); \
            numblock/itblock by target Ruby; -a/-A difftest; \
            receiverless `with_object` TypeError reproduced",
};

const MSG_EACH_WITH_OBJECT: &str = "Use `each` instead of `each_with_object`.";
const MSG_WITH_OBJECT: &str = "Remove redundant `with_object`.";

pub struct RedundantWithObject;

pub struct Cfg {
    /// Target Ruby >= 2.7: Parser builds `numblock`s.
    numblock: bool,
    /// Target Ruby >= 3.4: Parser builds `itblock`s.
    itblock: bool,
}

impl super::NativeCop for RedundantWithObject {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

/// `(args (arg _))`.
fn single_plain_arg(block: &BlockNode<'_>) -> bool {
    let Some(params) = block.parameters() else {
        return false;
    };
    let Some(bp) = params.as_block_parameters_node() else {
        return false;
    };
    if bp.locals().iter().next().is_some() {
        return false;
    }
    let Some(p) = bp.parameters() else {
        return false;
    };
    let mut req = p.requireds().iter();
    let one_required = req
        .next()
        .is_some_and(|r| r.as_required_parameter_node().is_some())
        && req.next().is_none();
    one_required
        && p.optionals().iter().next().is_none()
        && p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some())
        && p.posts().iter().next().is_none()
        && p.keywords().iter().next().is_none()
        && p.keyword_rest().is_none()
        && p.block().is_none()
}

impl Walker<'_, '_> {
    fn matches(&self, call: &CallNode<'_>, block: &BlockNode<'_>) -> bool {
        let name = call.name().as_slice();
        if name != b"each_with_object" && name != b"with_object" {
            return false;
        }
        let one_arg = call.arguments().is_some_and(|a| a.arguments().len() == 1);
        if !one_arg {
            return false;
        }
        match block_kind(block) {
            BlockKind::Block => single_plain_arg(block),
            BlockKind::Numblock => {
                self.cfg.numblock
                    && block
                        .parameters()
                        .and_then(|p| p.as_numbered_parameters_node())
                        .is_some_and(|n| n.maximum() == 1)
            }
            BlockKind::Itblock => self.cfg.itblock,
        }
    }

    fn check(&mut self, call: &CallNode<'_>) {
        let Some(block) = literal_block(call) else {
            return;
        };
        if !self.matches(call, &block) {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        let begin = selector.start() as usize;
        let end = send_range(call).1;
        let edit = |b: usize, e: usize, text: &[u8]| Edit {
            begin: b,
            end: e,
            replacement: text.to_vec(),
            replacement_json: None,
        };
        let (message, edits) = if call.name().as_slice() == b"each_with_object" {
            (MSG_EACH_WITH_OBJECT, vec![edit(begin, end, b"each")])
        } else {
            match call.call_operator_loc() {
                Some(dot) => (
                    MSG_WITH_OBJECT,
                    vec![
                        edit(dot.start() as usize, dot.end() as usize, b""),
                        edit(begin, end, b""),
                    ],
                ),
                None => {
                    // `corrector.remove(send.loc.dot)` with no dot raises.
                    if self.file.offense_enabled(COP_NAME, begin, end) {
                        let start = call.location().start() as usize;
                        let (line, column) = self.file.source.line_index().line_col(start);
                        self.file.cop_error(super::CopError {
                            cop: COP_NAME,
                            line: Some(line as u64),
                            column: Some(column as u64),
                            class: "TypeError".into(),
                            message: "Expected a Parser::Source::Range, Comment or \
                                      RuboCop::AST::Node, got NilClass"
                                .into(),
                        });
                        return;
                    }
                    (MSG_WITH_OBJECT, vec![edit(begin, end, b"")])
                }
            }
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message.to_string(),
            begin,
            end,
            Some(edits),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}
