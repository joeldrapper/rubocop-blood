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
    ConstantPathNode, Location, Node,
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
        v.walk(file.nodes());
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
}

/// Whether `node` is the `target` of `parent`, a constant path write.
fn is_casgn_target(parent: &Node<'_>, node: &Node<'_>) -> bool {
    let target = if let Some(w) = parent.as_constant_path_write_node() {
        w.target()
    } else if let Some(w) = parent.as_constant_path_operator_write_node() {
        w.target()
    } else if let Some(w) = parent.as_constant_path_or_write_node() {
        w.target()
    } else if let Some(w) = parent.as_constant_path_and_write_node() {
        w.target()
    } else {
        return false;
    };
    let (t, n) = (target.location(), node.location());
    (t.start(), t.end()) == (n.start(), n.end())
}

impl Checker<'_> {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        use super::nodes::Kind;
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
            Kind::ConstantPathNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::CallNode => self.at_call(&node.as_call_node().unwrap()),
                Kind::CallOperatorWriteNode => {
                    self.at_call_operator_write(&node.as_call_operator_write_node().unwrap())
                }
                Kind::CallOrWriteNode => {
                    self.at_call_or_write(&node.as_call_or_write_node().unwrap())
                }
                Kind::CallAndWriteNode => {
                    self.at_call_and_write(&node.as_call_and_write_node().unwrap())
                }
                Kind::CallTargetNode => self.at_call_target(&node.as_call_target_node().unwrap()),
                // The target of a constant path write is a `casgn` in
                // Parser: only its scope is visited as a const.
                Kind::ConstantPathNode => {
                    if !nodes
                        .parent_node(id)
                        .is_some_and(|p| is_casgn_target(p, node))
                    {
                        self.at_constant_path(&node.as_constant_path_node().unwrap())
                    }
                }
                _ => unreachable!(),
            }
        }
    }

    fn at_call(&mut self, node: &CallNode<'_>) {
        let selector = if node.message_loc().is_none() && node.name().as_slice() == b"call" {
            node.opening_loc()
        } else {
            node.message_loc()
        };
        self.check_send(node.receiver(), node.call_operator_loc(), selector);
    }

    fn at_call_operator_write(&mut self, node: &CallOperatorWriteNode<'_>) {
        self.check_send(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }

    fn at_call_or_write(&mut self, node: &CallOrWriteNode<'_>) {
        self.check_send(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }

    fn at_call_and_write(&mut self, node: &CallAndWriteNode<'_>) {
        self.check_send(
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }

    fn at_call_target(&mut self, node: &CallTargetNode<'_>) {
        self.check_send(
            Some(node.receiver()),
            Some(node.call_operator_loc()),
            Some(node.message_loc()),
        );
    }

    fn at_constant_path(&mut self, node: &ConstantPathNode<'_>) {
        self.check_const(node);
    }
}
