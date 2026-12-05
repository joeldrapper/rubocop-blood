//! `Lint/UselessOr`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_or`: when the `or`'s lhs is a
//! `(send _ %TRUTHY_RETURN_VALUE_METHODS)` it flags the `or` itself;
//! otherwise, when the rhs is one, it climbs to the `or`'s parent (skipping
//! one `begin`) and flags that parent if it is an `or`. An offense covers the
//! flagged `or`'s operator through the end of its rhs, and the correction
//! replaces the whole `or` with its lhs's source. Parser-vs-Prism mapping:
//!
//! * `or` = a Prism OrNode (both `||` and `or`).
//! * `(send _ :m)` = a CallNode without safe navigation (`csend` does not
//!   match), named `m`, with no arguments and no block: a block-pass `&b`
//!   (BlockArgumentNode) is an argument in Parser, and a literal block makes
//!   Parser wrap the send in a `block` node. The receiver may be absent.
//! * The parent of an `or` that is itself an `or` child: the inner OrNode is
//!   the outer's `left`/`right` directly, or a statement of a
//!   ParenthesesNode that is (Parser's `begin`, whose children are the
//!   parenthesised statements). Only one `begin` is skipped, so `((...))`
//!   does not reach the outer `or`. No other Parser `begin` (bodies,
//!   interpolation) can be the direct child of an `or`.
//! * The upstream bug is kept: the message's rhs is the flagged parent's rhs,
//!   which for `a || (b || x.to_s)` is `(b || x.to_s)` itself, and the
//!   correction then drops it.
//! * A second offense at the same range (`x.to_s || (a || y.to_s)`) is
//!   dropped, as `add_offense` does; the parent's own check runs first, then
//!   its left subtree, then its right, as Parser's traversal visits them.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Node, OrNode, Visit};

pub const COP_NAME: &str = "Lint/UselessOr";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessOr),
    notes: "spec corpus (70), 5 repos own/default config and with the cop \
            enabled (46/23 offenses), -a/-A autocorrect on rails, mastodon, \
            discourse all 0 diffs",
};

const TRUTHY_RETURN_VALUE_METHODS: &[&[u8]] = &[
    b"to_a",
    b"to_c",
    b"to_d",
    b"to_i",
    b"to_f",
    b"to_h",
    b"to_r",
    b"to_s",
    b"to_sym",
    b"intern",
    b"inspect",
    b"hash",
    b"object_id",
    b"__id__",
];

pub struct UselessOr;

pub struct Cfg;

impl super::NativeCop for UselessOr {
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
        let mut w = Walker {
            src: file.source,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    src: &'a SourceFile,
    offenses: Vec<Offense>,
}

/// `truthy_return_value_method?`: `(send _ %TRUTHY_RETURN_VALUE_METHODS)`.
fn truthy_return_value_method(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    !call.is_safe_navigation()
        && call.arguments().is_none()
        && call.block().is_none()
        && TRUTHY_RETURN_VALUE_METHODS.contains(&call.name().as_slice())
}

/// The `or` nodes whose Parser parent (after skipping one `begin`) is the
/// `or` owning `child`.
fn child_ors<'pr>(child: Node<'pr>, out: &mut Vec<OrNode<'pr>>) {
    if let Some(or) = child.as_or_node() {
        out.push(or);
    } else if let Some(parens) = child.as_parentheses_node()
        && let Some(body) = parens.body()
    {
        match body.as_statements_node() {
            Some(stmts) => out.extend(stmts.body().iter().filter_map(|s| s.as_or_node())),
            None => out.extend(body.as_or_node()),
        }
    }
}

impl Walker<'_> {
    fn range(node: &Node<'_>) -> (usize, usize) {
        let loc = node.location();
        (loc.start() as usize, loc.end() as usize)
    }

    fn report_offense(&mut self, or_node: &OrNode<'_>, truthy_node: &Node<'_>) {
        let begin = or_node.operator_loc().start() as usize;
        let rhs = or_node.right();
        let (_, end) = Self::range(&rhs);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let (tb, te) = Self::range(truthy_node);
        let (rb, re) = Self::range(&rhs);
        let message = format!(
            "`{}` will never evaluate because `{}` always returns a truthy value.",
            self.src.text(rb, re),
            self.src.text(tb, te)
        );
        let (lb, le) = Self::range(&or_node.left());
        let mut replacement = vec![];
        self.src.buffer_bytes(lb, le, &mut replacement);
        let loc = or_node.location();
        let edit = Edit {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            replacement,
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    /// `on_or` for `node` itself, then the second branch of `on_or` for each
    /// `or` whose parent is `node`, in traversal order.
    fn on_or(&mut self, node: &OrNode<'_>) {
        let lhs = node.left();
        if truthy_return_value_method(&lhs) {
            self.report_offense(node, &lhs);
        }
        let mut children = vec![];
        child_ors(node.left(), &mut children);
        child_ors(node.right(), &mut children);
        for child in children {
            let rhs = child.right();
            if !truthy_return_value_method(&child.left()) && truthy_return_value_method(&rhs) {
                self.report_offense(node, &rhs);
            }
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_or_node(&mut self, node: &OrNode<'pr>) {
        self.on_or(node);
        ruby_prism::visit_or_node(self, node);
    }
}
