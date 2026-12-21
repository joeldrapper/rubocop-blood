//! `Lint/AmbiguousAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) includes `CheckAssignment`, so its
//! `check_assignment(node, rhs)` runs for every Parser assignment node
//! (`lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/`casgn`/`masgn`/`op_asgn`/
//! `or_asgn`/`and_asgn`, rhs = `node.expression`) and every `send`/`csend`
//! (rhs = `node.last_argument`). It needs `node.loc.operator`, and flags the
//! two characters from the operator's last one (always its `=`) to the rhs's
//! first one when they read `=-`, `=+`, `=*` or `=!`. No configuration, no
//! autocorrection. Parser-vs-Prism mapping:
//!
//! * `lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/`casgn` with a value = Prism's
//!   Local/Instance/ClassVariable/GlobalVariable/Constant/ConstantPath
//!   `WriteNode` (`operator_loc`, `value`). Without a value (masgn, `for`,
//!   `rescue =>` targets) Parser has no operator; Prism makes them
//!   `*TargetNode`s, which are not visited here.
//! * `masgn` = MultiWriteNode (`operator_loc`, `value`).
//! * `op_asgn` = the `*OperatorWriteNode`s (`binary_operator_loc`), and
//!   `or_asgn`/`and_asgn` = the `*OrWriteNode`s/`*AndWriteNode`s
//!   (`operator_loc`), for variables, constants, constant paths, calls
//!   (`a.b += 1`, `a&.b ||= 1`) and indexes (`a[0] &&= 1`).
//! * A `send`/`csend` has `loc.operator` only as a setter or index
//!   assignment (`a.b = 1`, `a&.b = 1`, `a[0] = 1`): Prism's CallNode with
//!   an `equal_loc`; its last argument is the rhs. Setter targets of a
//!   masgn/op-assign have no operator in Parser and are not CallNodes in
//!   Prism.
//!
//! The rhs begins where Parser's does in every shape (a unary-signed
//! literal includes its sign, an implicit array from `*x` or `1, 2` starts
//! at its first element, a `-> {}` lambda at `->`). The operator and the
//! mistake characters are ASCII, so `range_between` over characters is the
//! same as over bytes here.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Lint/AmbiguousAssignment";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AmbiguousAssignment),
    notes: "0 diffs: spec corpus (44), 10 real-repo dirs default/own config + Enabled variant (no offenses), 80-case edge files (every asgn/op/or/and-asgn shape, masgn, setters/index/&., signed literals, lambdas, heredocs, CRLF/BOM/multibyte/tabs); no options, no autocorrect",
};

/// `MISTAKES`: the second character of the two-character mistake, and the
/// operator upstream suggests.
fn suggestion(byte: u8) -> Option<&'static str> {
    match byte {
        b'-' => Some("-="),
        b'+' => Some("+="),
        b'*' => Some("*="),
        b'!' => Some("!="),
        _ => None,
    }
}

pub struct AmbiguousAssignment;

impl super::NativeCop for AmbiguousAssignment {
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

pub struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            raw: &file.source.raw,
            offenses: vec![],
        };
        // The old walk checked every node `visit_branch_node_enter` saw:
        // the nodes ruby-prism's visitor enters (not typed fields), in
        // preorder. Only these kinds have an operator and a rhs.
        let nodes = file.nodes();
        for id in nodes.ids_of_any(CHECKED) {
            if !nodes.entered(id) {
                continue;
            }
            if let Some((operator, rhs)) = operator_and_rhs(nodes.node(id)) {
                w.check_assignment(&operator, &rhs);
            }
        }
        w.offenses
    }
}

/// The kinds [`operator_and_rhs`] matches.
const CHECKED: &[Kind] = &[
    Kind::LocalVariableWriteNode,
    Kind::InstanceVariableWriteNode,
    Kind::ClassVariableWriteNode,
    Kind::GlobalVariableWriteNode,
    Kind::ConstantWriteNode,
    Kind::ConstantPathWriteNode,
    Kind::MultiWriteNode,
    Kind::LocalVariableOperatorWriteNode,
    Kind::InstanceVariableOperatorWriteNode,
    Kind::ClassVariableOperatorWriteNode,
    Kind::GlobalVariableOperatorWriteNode,
    Kind::ConstantOperatorWriteNode,
    Kind::ConstantPathOperatorWriteNode,
    Kind::CallOperatorWriteNode,
    Kind::IndexOperatorWriteNode,
    Kind::LocalVariableOrWriteNode,
    Kind::InstanceVariableOrWriteNode,
    Kind::ClassVariableOrWriteNode,
    Kind::GlobalVariableOrWriteNode,
    Kind::ConstantOrWriteNode,
    Kind::ConstantPathOrWriteNode,
    Kind::CallOrWriteNode,
    Kind::IndexOrWriteNode,
    Kind::LocalVariableAndWriteNode,
    Kind::InstanceVariableAndWriteNode,
    Kind::ClassVariableAndWriteNode,
    Kind::GlobalVariableAndWriteNode,
    Kind::ConstantAndWriteNode,
    Kind::ConstantPathAndWriteNode,
    Kind::CallAndWriteNode,
    Kind::IndexAndWriteNode,
    Kind::CallNode,
];

/// `CheckAssignment#on_*` + `extract_rhs`: the operator location and the
/// rhs of an assignment (or setter call) node, when it has both.
fn operator_and_rhs<'pr>(node: &Node<'pr>) -> Option<(Location<'pr>, Node<'pr>)> {
    macro_rules! shapes {
        ($($as:ident => $op:ident),* $(,)?) => {
            $(if let Some(n) = node.$as() {
                return Some((n.$op(), n.value()));
            })*
        };
    }
    shapes!(
        // on_lvasgn / ivasgn / cvasgn / gvasgn / casgn / masgn
        as_local_variable_write_node => operator_loc,
        as_instance_variable_write_node => operator_loc,
        as_class_variable_write_node => operator_loc,
        as_global_variable_write_node => operator_loc,
        as_constant_write_node => operator_loc,
        as_constant_path_write_node => operator_loc,
        as_multi_write_node => operator_loc,
        // on_op_asgn
        as_local_variable_operator_write_node => binary_operator_loc,
        as_instance_variable_operator_write_node => binary_operator_loc,
        as_class_variable_operator_write_node => binary_operator_loc,
        as_global_variable_operator_write_node => binary_operator_loc,
        as_constant_operator_write_node => binary_operator_loc,
        as_constant_path_operator_write_node => binary_operator_loc,
        as_call_operator_write_node => binary_operator_loc,
        as_index_operator_write_node => binary_operator_loc,
        // on_or_asgn
        as_local_variable_or_write_node => operator_loc,
        as_instance_variable_or_write_node => operator_loc,
        as_class_variable_or_write_node => operator_loc,
        as_global_variable_or_write_node => operator_loc,
        as_constant_or_write_node => operator_loc,
        as_constant_path_or_write_node => operator_loc,
        as_call_or_write_node => operator_loc,
        as_index_or_write_node => operator_loc,
        // on_and_asgn
        as_local_variable_and_write_node => operator_loc,
        as_instance_variable_and_write_node => operator_loc,
        as_class_variable_and_write_node => operator_loc,
        as_global_variable_and_write_node => operator_loc,
        as_constant_and_write_node => operator_loc,
        as_constant_path_and_write_node => operator_loc,
        as_call_and_write_node => operator_loc,
        as_index_and_write_node => operator_loc,
    );
    // on_send / on_csend: setter and index assignments (`loc.operator`),
    // rhs = `last_argument`.
    let call = node.as_call_node()?;
    let operator = call.equal_loc()?;
    let rhs = call.arguments()?.arguments().iter().last()?;
    Some((operator, rhs))
}

struct Walker<'a> {
    raw: &'a [u8],
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// `check_assignment`: the range from the operator's last character to
    /// the rhs's first, when it is one of `MISTAKES`.
    fn check_assignment(&mut self, operator: &Location<'_>, rhs: &Node<'_>) {
        let begin = operator.end() as usize - 1;
        let rhs_begin = rhs.location().start() as usize;
        if rhs_begin != begin + 1 || self.raw[begin] != b'=' {
            return;
        }
        let Some(op) = self.raw.get(rhs_begin).copied().and_then(suggestion) else {
            return;
        };
        let end = rhs_begin + 1;
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("Suspicious assignment detected. Did you mean `{op}`?"),
            begin,
            end,
            None,
        ));
    }
}
