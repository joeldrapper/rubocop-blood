//! `Lint/RequireParentheses`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send`/`csend` that has
//! arguments and no `)` closing them. If its first argument is a ternary
//! whose condition is an `and`/`or` node (and the method is neither `[]` nor
//! an assignment method), it flags from the call's start to the condition's
//! end; otherwise, for a predicate method (`?`), it flags the whole send when
//! the last argument is an `and`/`or` node. Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode. The sends Parser nests in other
//!   nodes (operator-assignment targets `a[i] += 1`, multiple-assignment
//!   targets `a[i], b = ...`, the `=~` of `match_with_lvasgn`) are all `[]`,
//!   `[]=` or `=~`, which can never offend, so they are not reconstructed.
//! * Parser's arguments include a block-pass: `&blk` (Prism's
//!   BlockArgumentNode in `block`) is then the last argument, so
//!   `foo? a && b, &blk` is not an offense.
//! * `parenthesized?` = Prism's `closing_loc` is `)` (`[]` calls close with
//!   `]`).
//! * Parser's `and`/`or` cover both `&&`/`||` and `and`/`or` = Prism's
//!   AndNode/OrNode; a parenthesized operand is a `begin`
//!   (ParenthesesNode), which does not count.
//! * Ternary = an IfNode without `if_keyword_loc`.
//! * The predicate offense covers the Parser `send` (no literal block):
//!   `util::send_range`.

use super::util::{has_parser_args, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/RequireParentheses";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RequireParentheses),
    notes: "Verified against rubocop 1.92.3: 0 diffs on the spec corpus, the real corpus \
            (own configs, and TargetRubyVersion 3.4 + parser_prism), and an adversarial set \
            (CRLF, binary encoding, multibyte, heredocs, &., numbered/it blocks, block-pass, \
            splat/kwargs, super/yield, char literals, disable directives) at Ruby 2.7-4.0 on \
            both parsers. No options, no autocorrect; nothing goes to the bridge.",
};

const MSG: &str = "Use parentheses in the method call to avoid confusion about precedence.";

const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

pub struct RequireParentheses;

pub struct Cfg;

impl super::NativeCop for RequireParentheses {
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

fn operator_keyword(node: &Node<'_>) -> bool {
    node.as_and_node().is_some() || node.as_or_node().is_some()
}

impl Walker {
    fn add(&mut self, begin: usize, end: usize) {
        if !self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if !has_parser_args(call) || call.closing_loc().is_some_and(|c| c.as_slice() == b")") {
            return;
        }
        let args: Vec<Node<'_>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        let block_arg = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some());
        let ternary = args
            .first()
            .and_then(|a| a.as_if_node())
            .filter(|i| i.if_keyword_loc().is_none());
        let name = call.name();
        let name = name.as_slice();
        if let Some(ternary) = ternary {
            let assignment = !COMPARISON_OPERATORS.contains(&name) && name.ends_with(b"=");
            let cond = ternary.predicate();
            if name == b"[]" || assignment || !operator_keyword(&cond) {
                return;
            }
            self.add(
                call.location().start() as usize,
                cond.location().end() as usize,
            );
        } else if name.ends_with(b"?") {
            let last_and = match &block_arg {
                Some(b) => operator_keyword(b),
                None => args.last().is_some_and(operator_keyword),
            };
            if last_and {
                let (b, e) = send_range(call);
                self.add(b, e);
            }
        }
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
