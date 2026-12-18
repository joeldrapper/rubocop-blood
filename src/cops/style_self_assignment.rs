//! `Style/SelfAssignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks `lvasgn`/`ivasgn`/`cvasgn` with a value
//! (Prism's `LocalVariableWriteNode`, `InstanceVariableWriteNode`,
//! `ClassVariableWriteNode`; the value-less Parser forms are targets in
//! Prism). The value is unwrapped through single-statement parentheses
//! (Parser `begin` with one child). Then:
//!
//! * a `send` (not `csend`; a call with a literal block is a Parser `block`)
//!   with exactly one Parser argument (a `&blk` counts) whose method is in
//!   `OPS` and whose receiver is the same variable read, or
//! * an `and`/`or` spelled `&&`/`||` whose left side is the same variable
//!   read.
//!
//! The correction inserts the operator before `=` and replaces the whole
//! (parenthesized) value with the argument's / right side's source.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Style/SelfAssignment";

const OPS: &[&[u8]] = &[
    b"+", b"-", b"*", b"**", b"/", b"%", b"^", b"<<", b">>", b"|", b"&",
];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SelfAssignment),
    notes: "no options; zero diffs: spec corpus, full corpus (src + default), autocorrect -a/-A incl. rubocop spec suite",
};

pub struct SelfAssignment;

struct Configured;

impl super::NativeCop for SelfAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: &file.source.raw,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::LocalVariableWriteNode,
            super::nodes::Kind::InstanceVariableWriteNode,
            super::nodes::Kind::ClassVariableWriteNode,
        ]) {
            v.on_node(nodes.node(id));
        }
        v.offenses
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VarType {
    Lvar,
    Ivar,
    Cvar,
}

struct Checker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

/// `unparenthesized`: strips Parser `begin`s with exactly one child.
fn unparenthesized<'pr>(mut node: Node<'pr>) -> Node<'pr> {
    while let Some(p) = node.as_parentheses_node() {
        let Some(body) = p.body() else {
            break;
        };
        let inner = match body.as_statements_node() {
            Some(s) => {
                let list = s.body();
                if list.len() != 1 {
                    break;
                }
                list.iter().next().unwrap()
            }
            None => body,
        };
        node = inner;
    }
    node
}

/// Whether `node` is `s(var_type, name)`.
fn is_var(node: &Node<'_>, var_type: VarType, name: &[u8]) -> bool {
    match var_type {
        VarType::Lvar => node
            .as_local_variable_read_node()
            .is_some_and(|n| n.name().as_slice() == name),
        VarType::Ivar => node
            .as_instance_variable_read_node()
            .is_some_and(|n| n.name().as_slice() == name),
        VarType::Cvar => node
            .as_class_variable_read_node()
            .is_some_and(|n| n.name().as_slice() == name),
    }
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl Checker<'_> {
    fn check(
        &mut self,
        node: (usize, usize),
        name: &[u8],
        operator: (usize, usize),
        value: Node<'_>,
        var_type: VarType,
    ) {
        let (vb, ve) = range(&value.location());
        let rhs = unparenthesized(value);
        // (operator text, new rhs range)
        let found: Option<(Vec<u8>, (usize, usize))> = if let Some(call) = rhs.as_call_node() {
            if call.is_safe_navigation()
                || call.block().is_some_and(|b| b.as_block_node().is_some())
            {
                return;
            }
            let mut args: Vec<(usize, usize)> = call
                .arguments()
                .map(|a| a.arguments().iter().map(|n| range(&n.location())).collect())
                .unwrap_or_default();
            if let Some(b) = call.block() {
                args.push(range(&b.location()));
            }
            if args.len() != 1 {
                return;
            }
            let method = call.name().as_slice();
            if !OPS.contains(&method) {
                return;
            }
            if !call.receiver().is_some_and(|r| is_var(&r, var_type, name)) {
                return;
            }
            Some((method.to_vec(), args[0]))
        } else if let Some(and) = rhs.as_and_node() {
            let op = and.operator_loc().as_slice();
            if op != b"&&" || !is_var(&and.left(), var_type, name) {
                return;
            }
            Some((op.to_vec(), range(&and.right().location())))
        } else if let Some(or) = rhs.as_or_node() {
            let op = or.operator_loc().as_slice();
            if op != b"||" || !is_var(&or.left(), var_type, name) {
                return;
            }
            Some((op.to_vec(), range(&or.right().location())))
        } else {
            None
        };
        let Some((op, new_rhs)) = found else {
            return;
        };
        let mut c = Corrector::new(self.src.len());
        let _ = c.insert_before(operator.0, operator.1, op.clone());
        let _ = c.replace(vb, ve, self.src[new_rhs.0..new_rhs.1].to_vec());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Use self-assignment shorthand `{}=`.",
                String::from_utf8_lossy(&op)
            ),
            begin: node.0,
            end: node.1,
            correctable: true,
            corrector: Some(c),
            ..Offense::default()
        });
    }
}

impl Checker<'_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_local_variable_write_node() {
            let node = &node;
            self.check(
                range(&node.location()),
                node.name().as_slice(),
                range(&node.operator_loc()),
                node.value(),
                VarType::Lvar,
            );
        } else if let Some(node) = node.as_instance_variable_write_node() {
            let node = &node;
            self.check(
                range(&node.location()),
                node.name().as_slice(),
                range(&node.operator_loc()),
                node.value(),
                VarType::Ivar,
            );
        } else if let Some(node) = node.as_class_variable_write_node() {
            let node = &node;
            self.check(
                range(&node.location()),
                node.name().as_slice(),
                range(&node.operator_loc()),
                node.value(),
                VarType::Cvar,
            );
        }
    }
}
