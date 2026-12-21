//! `Layout/SingleLineBlockChain`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send`/`csend` whose receiver is
//! an `any_block` (`block`, `numblock`, `itblock`, lambdas included) that
//! opens and closes on one line, and that has a dot (`.`, `&.` or `::`) on
//! the closing line before its selector (the `(` of `foo.()`). The offense
//! runs from the dot to the end of the selector and is corrected by
//! inserting a newline before it, unless the receiver opens a heredoc on
//! the dot's line.
//!
//! In Prism the sends are the `CallNode`s with a call operator, plus the
//! sends Parser builds inside `a.b += 1` / `||=` / `&&=`
//! (`Call{Operator,Or,And}WriteNode`) and `a.b, c = ...` / `rescue => a.b` /
//! `for a.b in` targets (`CallTargetNode`). A Parser `any_block` receiver
//! is a `CallNode`, `SuperNode` or `ForwardingSuperNode` with a literal
//! `BlockNode` (whatever its parameters), or a `LambdaNode`.
//!
//! No tokens: the cop and `RangeHelp#range_between` only use node locations.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    InterpolatedStringNode, InterpolatedXStringNode, Location, Node, StringNode, Visit, XStringNode,
};
use std::collections::HashSet;

use super::util::{column, line0};

pub const COP_NAME: &str = "Layout/SingleLineBlockChain";

const MSG: &str = "Put method call on a separate line if chained to a single line block.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SingleLineBlockChain),
    notes: "0 diffs (cop enabled via --only / -c): spec corpus (6 offenses), 5 default repos (8503), 2 config variants incl. AutoCorrect: false, edge cases (&., numbered/it blocks, lambdas, super, .(), op-assign/masgn targets, heredocs, CRLF, BOM, tabs, multibyte); -a/-A acdiff 0 diffs",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SingleLineBlockChain;

struct Settings;

impl super::NativeCop for SingleLineBlockChain {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: file.source,
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
        ]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                // `selector_range`: `l.(1)` has no selector, so the `(` instead.
                let selector = if node.message_loc().is_none() && node.name().as_slice() == b"call"
                {
                    node.opening_loc()
                } else {
                    node.message_loc()
                };
                v.on_send(node.receiver(), node.call_operator_loc(), selector);
            } else if let Some(node) = node.as_call_operator_write_node() {
                v.on_send(
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            } else if let Some(node) = node.as_call_or_write_node() {
                v.on_send(
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            } else if let Some(node) = node.as_call_and_write_node() {
                v.on_send(
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            } else if let Some(node) = node.as_call_target_node() {
                v.on_send(
                    Some(node.receiver()),
                    Some(node.call_operator_loc()),
                    Some(node.message_loc()),
                );
            }
        }
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a SourceFile,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

/// The `loc.begin` / `loc.end` (`{`/`do` and `}`/`end`) of the Parser
/// `any_block` node `node` is, if it is one.
fn block_delimiters<'pr>(node: &Node<'pr>) -> Option<(Location<'pr>, Location<'pr>)> {
    if let Some(lambda) = node.as_lambda_node() {
        return Some((lambda.opening_loc(), lambda.closing_loc()));
    }
    let block = if let Some(call) = node.as_call_node() {
        call.block()?.as_block_node()?
    } else if let Some(sup) = node.as_super_node() {
        sup.block()?.as_block_node()?
    } else {
        node.as_forwarding_super_node()?.block()?
    };
    Some((block.opening_loc(), block.closing_loc()))
}

impl Checker<'_> {
    /// `on_send` / `on_csend`. `selector` is `selector_range(node)`: the
    /// selector, or for `foo.()` (no selector) the opening parenthesis.
    fn on_send(
        &mut self,
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
    ) {
        let Some(receiver) = receiver else {
            return;
        };
        let Some((begin, end)) = self.offending_range(&receiver, dot, selector) else {
            return;
        };
        if self.heredoc_opened_before(&receiver, begin) {
            return;
        }
        if !self.seen.insert((begin, end)) {
            return;
        }
        // `corrector.insert_before(range, "\n")`
        let mut corrector = Corrector::new(self.src.raw.len());
        if corrector.insert_before(begin, end, "\n").is_err() {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }

    /// `offending_range`: the dot through the selector, for a dot on the
    /// closing line of a single line block receiver.
    fn offending_range(
        &self,
        receiver: &Node<'_>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
    ) -> Option<(usize, usize)> {
        let (open, close) = block_delimiters(receiver)?;
        let closing_line = line0(self.src, close.start() as usize);
        if line0(self.src, open.start() as usize) < closing_line {
            return None;
        }
        let dot = dot?;
        let selector = selector?;
        if !self.call_method_after_block(&dot, &selector, closing_line) {
            return None;
        }
        Some((dot.start() as usize, selector.end() as usize))
    }

    /// `call_method_after_block?`: the dot is not past the closing line and
    /// comes before the selector's column.
    fn call_method_after_block(
        &self,
        dot: &Location<'_>,
        selector: &Location<'_>,
        closing_line: usize,
    ) -> bool {
        if line0(self.src, dot.start() as usize) > closing_line {
            return false;
        }
        column(self.src, dot.start() as usize) < column(self.src, selector.start() as usize)
    }

    /// `heredoc_opened_before?`: a heredoc (`str`/`dstr`/`xstr`) in the
    /// receiver opens on the offense's line.
    fn heredoc_opened_before(&self, receiver: &Node<'_>, range_begin: usize) -> bool {
        let mut finder = HeredocFinder {
            src: self.src,
            line: line0(self.src, range_begin),
            found: false,
        };
        finder.visit(receiver);
        finder.found
    }
}

/// Walks a receiver for a heredoc whose opening (`str.first_line`) is on
/// `line`.
struct HeredocFinder<'a> {
    src: &'a SourceFile,
    line: usize,
    found: bool,
}

impl HeredocFinder<'_> {
    fn check(&mut self, opening: Option<Location<'_>>) {
        if let Some(open) = opening
            && open.as_slice().starts_with(b"<<")
            && line0(self.src, open.start() as usize) == self.line
        {
            self.found = true;
        }
    }
}

impl<'pr> Visit<'pr> for HeredocFinder<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.check(node.opening_loc());
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.check(node.opening_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &XStringNode<'pr>) {
        self.check(Some(node.opening_loc()));
    }

    fn visit_interpolated_x_string_node(&mut self, node: &InterpolatedXStringNode<'pr>) {
        self.check(Some(node.opening_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}
