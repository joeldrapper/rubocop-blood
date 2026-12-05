//! `Lint/EachWithObjectArgument`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every `send`/`csend` matching
//! `(call _ :each_with_object $_)` (any receiver, none included, exactly one
//! Parser argument) whose argument is `immutable_literal?`: one of `int`,
//! `float`, `rational`, `complex`, `sym`, `dsym`, `true`, `false`, `nil`
//! (`regopt` cannot be an argument). Strings, arrays, hashes, regexps and
//! ranges are mutable. No correction. Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode named `each_with_object` (`a::m` and
//!   `&.` included). The offense covers the Parser `send` range, without a
//!   literal block (`send_range`).
//! * Parser arguments = Prism arguments plus a `&blk` block argument
//!   (`parser_args`), so `m(0, &b)` has two and is accepted.
//! * Immutable literals: IntegerNode, SourceLineNode (`__LINE__` is an
//!   `int`), FloatNode, RationalNode, ImaginaryNode, SymbolNode,
//!   InterpolatedSymbolNode (`dsym`), True/False/NilNode. A unary sign
//!   followed by whitespace before a numeric (`- 1`) is one numeric literal
//!   in Parser but a `-@` CallNode in Prism (`signed_numeric`).
//!   `__FILE__` (`str`), `__ENCODING__` (`const`) and parenthesized literals
//!   (`begin`) do not count.

use super::util::{offense, parser_args, send_range, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/EachWithObjectArgument";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EachWithObjectArgument),
    notes: "0 diffs: spec corpus (4), 5 repos own + default config (0 offenses), adversarial edges at TargetRuby 2.7 and 3.4 (send/csend/::, signed numerics, rational/imaginary, dsym, __LINE__/__FILE__/__ENCODING__, parens, ranges, block-pass, splat, heredoc, CRLF, multibyte, numblock/itblock); no options, no correction",
};

const MSG: &str = "The argument to each_with_object cannot be immutable.";

pub struct EachWithObjectArgument;

pub struct Cfg;

impl super::NativeCop for EachWithObjectArgument {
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
        let mut w = Walker {
            offenses: vec![],
            fold_signed_numeric: file.config.parser_engine() == "parser_whitequark",
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
    /// parser_whitequark lexes `- 1` as one literal; Prism's translation
    /// keeps the `-@` send.
    fold_signed_numeric: bool,
}

/// `Node#immutable_literal?` for a Parser argument.
fn immutable_literal(node: &Node<'_>, fold_signed_numeric: bool) -> bool {
    matches!(
        node,
        Node::IntegerNode { .. }
            | Node::SourceLineNode { .. }
            | Node::FloatNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::NilNode { .. }
    ) || fold_signed_numeric
        && node
            .as_call_node()
            .is_some_and(|c| signed_numeric(&c).is_some())
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.name().as_slice() == b"each_with_object" {
            let args = parser_args(node.arguments(), node.block());
            if let [arg] = args.as_slice()
                && immutable_literal(arg, self.fold_signed_numeric)
            {
                let (begin, end) = send_range(node);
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
        ruby_prism::visit_call_node(self, node);
    }
}
