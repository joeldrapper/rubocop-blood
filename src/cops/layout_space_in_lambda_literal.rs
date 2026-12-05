//! `Layout/SpaceInLambdaLiteral`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every stabby lambda (`->`, a
//! `(send nil :lambda)` whose source is `->` and that is its block's send
//! node) whose block has explicit arguments (`node.parent.arguments?`), and
//! checks the gap between the end of `->` and the beginning of the block's
//! `args` node (its `(` when parenthesised, else the first argument).
//!
//! - `require_no_space`: a non-empty gap is an offense at the gap, corrected
//!   by `corrector.remove(space)`.
//! - `require_space`: an empty gap is an offense from the start of the block
//!   (the `->`) to the end of the `args`, corrected by
//!   `corrector.insert_before(args, ' ')`.
//!
//! In Prism every `->` is a `LambdaNode` (Parser's `block`/`numblock`/
//! `itblock` around the `lambda` send). Its `parameters` is a
//! `BlockParametersNode` for explicit arguments (located like Parser's `args`:
//! with its parentheses when there are any), or a `NumberedParametersNode` /
//! `ItParametersNode` for `_1` / `it` (a `numblock` / `itblock`, whose
//! `arguments` are always empty upstream). `->() {}` is a
//! `BlockParametersNode` with no parameters and no block-locals: Parser's
//! empty `args`, so not checked.
//!
//! No tokens: the cop and `RangeHelp#range_between` only use node locations.

use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{LambdaNode, Visit};

pub const COP_NAME: &str = "Layout/SpaceInLambdaLiteral";

const MSG_REQUIRE_SPACE: &str = "Use a space between `->` and `(` in lambda literals.";
const MSG_REQUIRE_NO_SPACE: &str = "Do not use spaces between `->` and `(` in lambda literals.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceInLambdaLiteral),
    notes: "0 diffs incl. -a/-A: spec corpus (11 offenses), 5 default repos (125), both EnforcedStyles (require_space: 848 on discourse/mastodon), edge cases (no-paren args, do-end, tabs, numbered/it, nested, CRLF, BOM, multibyte, heredocs)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceInLambdaLiteral;

/// `ConfigurableEnforcedStyle#style`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    RequireNoSpace,
    RequireSpace,
}

struct Settings {
    style: Style,
}

impl super::NativeCop for SpaceInLambdaLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `style` raises on a missing or unsupported style: leave that to
        // the bridge.
        let style = match cop_config.str("EnforcedStyle") {
            Some("require_no_space") => Style::RequireNoSpace,
            Some("require_space") => Style::RequireSpace,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        Ok(Box::new(Settings { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            style: self.style,
            len: file.source.raw.len(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker {
    style: Style,
    len: usize,
    offenses: Vec<Offense>,
}

impl Checker {
    /// `on_send` for one `->`.
    fn check(&mut self, node: &LambdaNode<'_>) {
        // arrow_lambda_with_args?: explicit, non-empty `args`.
        let Some(params) = node.parameters() else {
            return;
        };
        let Some(params) = params.as_block_parameters_node() else {
            return; // numblock / itblock: `arguments` is empty
        };
        if params.parameters().is_none() && params.locals().iter().next().is_none() {
            return; // `->() {}`: empty `args`
        }
        let args = params.location();
        let (args_begin, args_end) = (args.start() as usize, args.end() as usize);
        // space_after_arrow: `arrow.end.join(parentheses.begin)`
        let arrow_end = node.operator_loc().end() as usize;
        let space = arrow_end < args_begin;

        match self.style {
            Style::RequireSpace if !space => {
                // range_of_offense: block begin to `args` end.
                let mut corrector = Corrector::new(self.len);
                // insert_before(lambda_arguments(node), ' ')
                if corrector.insert_before(args_begin, args_end, " ").is_err() {
                    return;
                }
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: MSG_REQUIRE_SPACE.to_string(),
                    begin: node.location().start() as usize,
                    end: args_end,
                    correctable: true,
                    corrector: Some(corrector),
                    ..Offense::default()
                });
            }
            Style::RequireNoSpace if space => {
                // add_offense(space) { corrector.remove(space) }
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: MSG_REQUIRE_NO_SPACE.to_string(),
                    begin: arrow_end,
                    end: args_begin,
                    correctable: true,
                    edits: vec![Edit {
                        begin: arrow_end,
                        end: args_begin,
                        replacement: vec![],
                        replacement_json: None,
                    }],
                    ..Offense::default()
                });
            }
            _ => {}
        }
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.check(node);
        ruby_prism::visit_lambda_node(self, node);
    }
}
