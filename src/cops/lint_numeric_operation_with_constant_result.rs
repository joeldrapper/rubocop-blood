//! `Lint/NumericOperationWithConstantResult`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two matchers:
//!
//! * `on_send` (`*`, `/`, `**`; `&.` returns early):
//!   `(call (call nil? $_lhs) $_operation ({int | call nil?} $_rhs))`;
//! * `on_op_asgn`: `(op-asgn (lvasgn $_lhs) $_operation ({int lvar} $_rhs))`.
//!
//! The result is `0` for `*` by an integer zero (`rhs.to_s == '0'`), `1` for
//! `**` by zero, and `1` for `/` when `rhs == lhs` (two equal method names,
//! or two equal local variable names). The offense is the whole node; the
//! correction replaces it with the result (`send`), or with
//! `"#{lhs} = #{result}"` (`op-asgn`). Parser-vs-Prism mapping:
//!
//! * `send` = a CallNode without `&.`. Its range is `util::send_range` (a
//!   literal block makes Parser wrap the send in a `block` node, which stays
//!   outside the offense and the replacement). Exactly one Parser argument:
//!   one Prism argument and no `&blk` (a block-pass is an argument in
//!   Parser).
//! * `(call nil? $_name)` = a CallNode with no receiver, no arguments, no
//!   `&blk` and no literal block (a literal block makes it a `block` node).
//!   Prism's ItLocalVariableReadNode is Parser's `(send nil :it)` unless the
//!   engine is the Prism translation at target 3.4+, where it is `(lvar
//!   :it)`.
//! * `int` = an IntegerNode; Parser (whitequark only) also folds `- 0` into
//!   one literal, which Prism parses as a `-@` call (`util::signed_numeric`).
//!   `__LINE__` is an `int` in Parser but is never `0`.
//! * `(op-asgn (lvasgn ...))` = a LocalVariableOperatorWriteNode (its
//!   `binary_operator` is the operation; any operator, not only the three
//!   above). `lvar` = LocalVariableReadNode (or `it` as above).

use super::util::{has_parser_args, offense, send_range, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, LocalVariableOperatorWriteNode, Node, Visit};

pub const COP_NAME: &str = "Lint/NumericOperationWithConstantResult";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NumericOperationWithConstantResult),
    notes: "0 diffs: spec corpus, 5 repos own + default config, adversarial edge files \
            (2.7 whitequark, 3.3 parser_prism, 3.4: `it`, `- 0`, blocks, block-pass, lvar \
            vs vcall, op-asgn); difftest -a/-A on rails/mastodon/discourse and -A on the \
            rubocop spec corpus; no config options",
};

const MSG: &str = "Numeric operation with a constant result detected.";

pub struct NumericOperationWithConstantResult;

impl super::NativeCop for NumericOperationWithConstantResult {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let whitequark = config.parser_engine() == "parser_whitequark";
        Ok(Box::new(Cfg {
            whitequark,
            it_lvar: !whitequark && config.target_ruby_version() >= 3.4,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

pub struct Cfg {
    /// Parser gem: folds `- 0` into one literal.
    whitequark: bool,
    /// Prism translation at 3.4+: `it` is `(lvar :it)`, not a send.
    it_lvar: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'c> {
    cfg: &'c Cfg,
    offenses: Vec<Offense>,
}

/// A captured `$_rhs`: an integer literal's zero-ness, or a name.
enum Operand {
    Int { zero: bool },
    Name(Vec<u8>),
}

fn int_is_zero(node: &Node<'_>) -> Option<bool> {
    let i = node.as_integer_node()?;
    let value = i.value();
    let (_, digits) = value.to_u32_digits();
    Some(digits.iter().all(|&d| d == 0))
}

impl Walker<'_> {
    /// `(call nil? $_name)`: the method name.
    fn vcall_name(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        if let Some(c) = node.as_call_node() {
            return (c.receiver().is_none() && !has_parser_args(&c) && c.block().is_none())
                .then(|| c.name().as_slice().to_vec());
        }
        if node.as_it_local_variable_read_node().is_some() && !self.cfg.it_lvar {
            return Some(b"it".to_vec());
        }
        None
    }

    /// `lvar`: the variable name.
    fn lvar_name(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        if let Some(l) = node.as_local_variable_read_node() {
            return Some(l.name().as_slice().to_vec());
        }
        if node.as_it_local_variable_read_node().is_some() && self.cfg.it_lvar {
            return Some(b"it".to_vec());
        }
        None
    }

    /// `int`, folding `- 0` as whitequark Parser does.
    fn int_operand(&self, node: &Node<'_>) -> Option<Operand> {
        if let Some(zero) = int_is_zero(node) {
            return Some(Operand::Int { zero });
        }
        if self.cfg.whitequark
            && let Some(c) = node.as_call_node()
            && let Some(num) = signed_numeric(&c)
            && let Some(zero) = int_is_zero(&num)
        {
            return Some(Operand::Int { zero });
        }
        None
    }

    fn add(&mut self, begin: usize, end: usize, replacement: Vec<u8>) {
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let edits = vec![Edit {
            begin,
            end,
            replacement,
            replacement_json: None,
        }];
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(edits),
        ));
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() {
            return;
        }
        let op = call.name();
        let op = op.as_slice();
        if !matches!(op, b"*" | b"/" | b"**") {
            return;
        }
        let Some(lhs) = call.receiver().and_then(|r| self.vcall_name(&r)) else {
            return;
        };
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args: Vec<Node<'_>> = args.arguments().iter().collect();
        let [arg] = &args[..] else {
            return;
        };
        let Some(rhs) = self
            .int_operand(arg)
            .or_else(|| self.vcall_name(arg).map(Operand::Name))
        else {
            return;
        };
        let Some(result) = constant_result(&lhs, op, &rhs) else {
            return;
        };
        let (b, e) = send_range(call);
        self.add(b, e, result.to_string().into_bytes());
    }

    fn on_op_asgn(&mut self, node: &LocalVariableOperatorWriteNode<'_>) {
        let lhs = node.name().as_slice().to_vec();
        let op = node.binary_operator();
        let value = node.value();
        let Some(rhs) = self
            .int_operand(&value)
            .or_else(|| self.lvar_name(&value).map(Operand::Name))
        else {
            return;
        };
        let Some(result) = constant_result(&lhs, op.as_slice(), &rhs) else {
            return;
        };
        let loc = node.location();
        let mut replacement = lhs;
        replacement.extend_from_slice(format!(" = {result}").as_bytes());
        self.add(loc.start() as usize, loc.end() as usize, replacement);
    }
}

/// Upstream's `constant_result?`.
fn constant_result(lhs: &[u8], op: &[u8], rhs: &Operand) -> Option<u8> {
    match rhs {
        Operand::Int { zero: true } => match op {
            b"*" => Some(0),
            b"**" => Some(1),
            _ => None,
        },
        Operand::Name(name) if name == lhs && op == b"/" => Some(1),
        _ => None,
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.on_op_asgn(node);
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }
}
