//! `Layout/SpaceAroundMethodCallOperator`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks, for every `send`/`csend` whose `loc.dot`
//! is `.` or `&.` (not `::`), the gap between the receiver and the dot and
//! the gap between the dot and the selector (the `(` of `foo.()`), and for
//! every `const` with a `::`, the gap between the `::` and the name. A gap
//! of only spaces and tabs is an offense, corrected by removing it.
//!
//! In Prism the sends are the `CallNode`s with a call operator, plus the
//! sends Parser builds inside `a.b += 1` / `||=` / `&&=`
//! (`Call{Operator,Or,And}WriteNode`) and `a.b, c = ...` / `rescue => a.b` /
//! `for a.b in` targets (`CallTargetNode`). The consts are the
//! `ConstantPathNode`s, except the target of a `Foo::Bar = 1` / `+=` / `||=`
//! / `&&=` write, which Parser builds as a `casgn` (its scope is still a
//! const); `ConstantPathTargetNode`s are `casgn`s too.
//!
//! No tokens: the cop and `RangeHelp#range_between` only use node locations
//! and the source.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, CallTargetNode,
    ConstantPathAndWriteNode, ConstantPathNode, ConstantPathOperatorWriteNode,
    ConstantPathOrWriteNode, ConstantPathWriteNode, Location, Node, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/SpaceAroundMethodCallOperator";

const MSG: &str = "Avoid using spaces around a method call operator.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceAroundMethodCallOperator),
    notes: "Verified 0 diffs vs 1.92.3: spec corpus (44 offenses, at 2.7 and 3.4 Prism), 10 corpus variants, src corpus with Severity and 3.4 Prism stress configs, adversarial set (218 offenses: CRLF, BOM, multibyte, binary, heredoc receivers, foo.(), op-assign/masgn/rescue/for targets, casgn scopes, directives) at Ruby 2.7/3.1/3.3/3.4 Prism, sinatra with 862 injected offenses; -a/-A identical on all. No options; nothing goes to the bridge.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceAroundMethodCallOperator;

struct Settings;

impl super::NativeCop for SpaceAroundMethodCallOperator {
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
            src: &file.source.raw,
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_> {
    /// `check_space`: the gap must be non-empty and only spaces and tabs
    /// (`/\A[ \t]+\z/`).
    fn check_space(&mut self, begin: usize, end: usize) {
        if end <= begin {
            return;
        }
        if !self.src[begin..end]
            .iter()
            .all(|&b| b == b' ' || b == b'\t')
        {
            return;
        }
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: vec![],
                replacement_json: None,
            }],
            ..Offense::default()
        });
    }

    /// `on_send`: `selector` is the selector, or for `foo.()` (`call`
    /// without a selector) the opening parenthesis.
    fn check_send(
        &mut self,
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
    ) {
        let (Some(receiver), Some(dot)) = (receiver, dot) else {
            return;
        };
        let dot_text = dot.as_slice();
        if dot_text != b"." && dot_text != b"&." {
            return;
        }
        // check_space_before_dot
        self.check_space(receiver.location().end() as usize, dot.start() as usize);
        // check_space_after_dot
        if let Some(selector) = selector {
            self.check_space(dot.end() as usize, selector.start() as usize);
        }
    }

    /// `on_const` for a const with a `::` (`Foo::Bar`, `::Bar`).
    fn check_const(&mut self, node: &ConstantPathNode<'_>) {
        self.check_space(
            node.delimiter_loc().end() as usize,
            node.name_loc().start() as usize,
        );
    }

    /// The target of a constant path write is a `casgn` in Parser: only its
    /// scope is visited as a const.
    fn visit_casgn_target(&mut self, target: &ConstantPathNode<'_>) {
        if let Some(parent) = target.parent() {
            self.visit(&parent);
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let selector = if node.message_loc().is_none() && node.name().as_slice() == b"call" {
            node.opening_loc()
        } else {
            node.message_loc()
        };
        self.check_send(node.receiver(), node.call_operator_loc(), selector);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        self.check_send(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        self.check_send(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        self.check_send(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        self.check_send(
            Some(node.receiver()),
            Some(node.call_operator_loc()),
            Some(node.message_loc()),
        );
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        self.check_const(node);
        ruby_prism::visit_constant_path_node(self, node);
    }

    fn visit_constant_path_write_node(&mut self, node: &ConstantPathWriteNode<'pr>) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_or_write_node(&mut self, node: &ConstantPathOrWriteNode<'pr>) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_and_write_node(&mut self, node: &ConstantPathAndWriteNode<'pr>) {
        self.visit_casgn_target(&node.target());
        self.visit(&node.value());
    }
}
