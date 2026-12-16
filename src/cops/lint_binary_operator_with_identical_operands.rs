//! `Lint/BinaryOperatorWithIdenticalOperands`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) callbacks and their Prism counterparts:
//!
//! * `on_send` (no `on_csend`): a `CallNode` without safe navigation named
//!   one of `RESTRICT_ON_SEND` (`&&`/`||` can never be send names, `&` and
//!   the math operators are not listed) that is a `binary_operation?`
//!   (has a receiver: the expression then starts before the selector) and
//!   whose receiver equals its first Parser argument (a `&blk` block pass
//!   included). The offense is the send range, without a literal block.
//!   `re =~ x` with a static regexp literal receiver is Parser's
//!   `match_with_lvasgn`, not a send, captures or not (Prism only makes a
//!   `MatchWriteNode` with captures); under parser_whitequark below Ruby
//!   3.3 an interpolation of string literals still counts as static.
//! * `on_and`/`on_or`: `AndNode`/`OrNode` (`&&`/`and`, `||`/`or`; the
//!   `&&=` forms are separate Prism nodes, as `and_asgn` is in Parser),
//!   message with the operator's source.
//!
//! Parser node equality (`==`: type and children) goes through
//! `util::ParserEq::equal` (`==`, not `eql?`: `1i == 1.0i`); node kinds
//! without a dedicated case compare by source text.

use super::util::{ParserEq, offense, parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{AndNode, CallNode, Node, OrNode, Visit};

pub const COP_NAME: &str = "Lint/BinaryOperatorWithIdenticalOperands";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BinaryOperatorWithIdenticalOperands),
    notes: "0 diffs: spec corpus, corpus (own/default config), edge fixtures (Ruby 2.7 parser_whitequark and 3.4 Prism: complex literal ==, static regexp =~, heredocs, &&/and/||/or); no config options, no autocorrect; Parser node == via util::ParserEq::equal",
};

const OPERATORS: &[&[u8]] = &[
    b"==", b"!=", b"===", b"<=>", b"=~", b">", b">=", b"<", b"<=", b"|", b"^",
];

pub struct BinaryOperatorWithIdenticalOperands;

pub struct Cfg;

impl super::NativeCop for BinaryOperatorWithIdenticalOperands {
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
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut c = Checker {
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

struct Checker<'a> {
    eq: ParserEq<'a>,
    /// Parser below version 33: `static_regexp_node` takes interpolations.
    legacy_static_regexp: bool,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn same(&self, a: &Node<'_>, b: &Node<'_>) -> bool {
        self.eq.equal(a, b)
    }

    fn add(&mut self, op: &[u8], begin: usize, end: usize) {
        let msg = format!(
            "Binary operator `{}` has identical operands.",
            String::from_utf8_lossy(op)
        );
        self.offenses
            .push(offense(COP_NAME, Severity::Warning, msg, begin, end, None));
    }

    /// Parser's `static_regexp_node`: `=~` on it is `match_with_lvasgn`.
    fn static_regexp(&self, node: &Node<'_>) -> bool {
        if node.as_regular_expression_node().is_some() {
            return true;
        }
        let Some(re) = node.as_interpolated_regular_expression_node() else {
            return false;
        };
        self.legacy_static_regexp
            && re.parts().iter().all(|p| {
                p.as_string_node().is_some()
                    || p.as_embedded_statements_node().is_some_and(|e| {
                        e.statements()
                            .is_none_or(|s| s.body().iter().all(|b| b.as_string_node().is_some()))
                    })
            })
    }

    fn check_send(&mut self, call: &CallNode<'_>) {
        let name = call.name().as_slice();
        if call.is_safe_navigation() || !OPERATORS.contains(&name) {
            return;
        }
        let Some(recv) = call.receiver() else { return };
        // Only the infix form is `match_with_lvasgn`; `/a/.=~(/a/)` stays a send.
        if name == b"=~" && call.call_operator_loc().is_none() && self.static_regexp(&recv) {
            return;
        }
        let Some(first) = parser_args(call.arguments(), call.block())
            .into_iter()
            .next()
        else {
            return;
        };
        if self.same(&recv, &first) {
            let (b, e) = send_range(call);
            self.add(name, b, e);
        }
    }

    fn check_logical(&mut self, lhs: &Node<'_>, rhs: &Node<'_>, op: &[u8], node: &Node<'_>) {
        if self.same(lhs, rhs) {
            let loc = node.location();
            self.add(op, loc.start() as usize, loc.end() as usize);
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check_send(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_and_node(&mut self, node: &AndNode<'pr>) {
        let op = node.operator_loc();
        self.check_logical(&node.left(), &node.right(), op.as_slice(), &node.as_node());
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &OrNode<'pr>) {
        let op = node.operator_loc();
        self.check_logical(&node.left(), &node.right(), op.as_slice(), &node.as_node());
        ruby_prism::visit_or_node(self, node);
    }
}
