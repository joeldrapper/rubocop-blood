//! `Lint/UselessNumericOperation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags `recv + 0`, `recv - 0`, `recv * 1`,
//! `recv / 1`, `recv ** 1` (any `send`/`csend` form, `x.+(0)`, `x&.+(0)`)
//! whose receiver is a variable, a constant or a bare method call, and the
//! abbreviated assignments `v += 0`, `v -= 0`, `v *= 1`, `v /= 1`,
//! `v **= 1` to a variable or constant. It corrects the call to the
//! receiver's source and the assignment to `v = v`. Parser-vs-Prism
//! mapping:
//!
//! * `(call $recv $op (int $n))` = a Prism CallNode named `+ - * / **` with
//!   a receiver, exactly one argument that is an IntegerNode, and no
//!   block-pass (`&blk` is a second Parser argument). A literal block
//!   (`x.+(0) { }`) wraps the `send` in Parser, so the send still matches:
//!   the offense and the replaced range are the send without its block
//!   (`util::send_range`). `x + (0)` is a `begin`/ParenthesesNode, not an
//!   `int`; `-0` is an `int` (IntegerNode) in both. Parser also builds
//!   `__LINE__` as `(int <line>)`, so a Prism SourceLineNode on line 1 is
//!   the number 1 (`x * __LINE__` there is an offense upstream).
//! * The receiver: `lvar` = LocalVariableReadNode (numbered parameters too)
//!   or ItLocalVariableReadNode; `ivar`/`cvar`/`gvar` = the matching Prism
//!   read nodes; `const` = ConstantReadNode/ConstantPathNode (`Foo::BAR`,
//!   `::BAR`); `(send nil? _)` = a CallNode without receiver, arguments or
//!   block of any kind (`foo`, `foo()`, `foo!`; Parser wraps `foo { }` in a
//!   `block` and puts `&b` among the arguments). Back-reference and
//!   nth-reference globals (`$&`, `$1`) are `back_ref`/`nth_ref`, not
//!   `gvar`.
//! * `(op-asgn {lvasgn ivasgn cvasgn gvasgn casgn} $op (int $n))` = Prism's
//!   Local/Instance/Class/GlobalVariableOperatorWriteNode,
//!   ConstantOperatorWriteNode and ConstantPathOperatorWriteNode (a
//!   `casgn` with a scope) whose value is an IntegerNode; `binary_operator`
//!   is Parser's operator. The variable's source is the name (the target
//!   path for a constant path).
//! * Under parser_whitequark a spaced sign folds into the literal (`x + - 0`
//!   is `(send (lvar :x) :+ (int 0))`, `x * + 1` multiplies by `(int 1)`),
//!   where Prism has a `-@`/`+@` CallNode (`util::signed_numeric`).
//! * Offenses can't nest (an offending call's receiver is never itself an
//!   offending node), so plain `replace` edits are enough.

use super::util::{offense, send_range, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node, Visit};

pub const COP_NAME: &str = "Lint/UselessNumericOperation";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessNumericOperation),
    notes: "Verified: spec corpus (20), 5 real repos own and default config (3), \
            autocorrect -a/-A difftest on rails/mastodon/discourse, -a/-A on the spec \
            corpus plus edge cases (37 corrections). No config options. Reproduces \
            Parser's `__LINE__` as `int` (`x * __LINE__` on line 1).",
};

const MSG: &str = "Do not apply inconsequential numeric operations to variables.";

pub struct UselessNumericOperation;

pub struct Cfg;

impl super::NativeCop for UselessNumericOperation {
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
            src: &file.source.raw,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s [u8],
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// `useless?(operation, number)` for a value matching `(int $_)`.
/// Parser also builds `__LINE__` as an `int` (its line), so on line 1 it is
/// the number 1 (Prism's SourceLineNode).
fn useless(src: &[u8], op: &[u8], value: &Node<'_>, whitequark: bool) -> bool {
    // A spaced sign Parser folds into the literal (`- 0`, `+ 1`).
    let mut negate = false;
    let folded;
    let value = match value.as_call_node().filter(|_| whitequark) {
        Some(sign) => match signed_numeric(&sign) {
            Some(lit) => {
                negate = sign.name().as_slice() == b"-@";
                folded = lit;
                &folded
            }
            None => return false,
        },
        None => value,
    };
    if let Some(line) = value.as_source_line_node() {
        let start = line.location().start() as usize;
        let first_line = !src[..start].contains(&b'\n');
        return first_line && matches!(op, b"*" | b"/" | b"**");
    }
    let Some(int) = value.as_integer_node() else {
        return false;
    };
    let v = int.value();
    let (negative, digits) = v.to_u32_digits();
    let negative = negative != negate;
    let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
    match &digits[..len] {
        [] => matches!(op, b"+" | b"-"),
        [1] if !negative => matches!(op, b"*" | b"/" | b"**"),
        _ => false,
    }
}

/// `{lvar ivar cvar gvar const (send nil? _)}`.
fn variable_receiver(node: &Node<'_>) -> bool {
    if node.as_local_variable_read_node().is_some()
        || node.as_it_local_variable_read_node().is_some()
        || node.as_instance_variable_read_node().is_some()
        || node.as_class_variable_read_node().is_some()
        || node.as_global_variable_read_node().is_some()
        || node.as_constant_read_node().is_some()
        || node.as_constant_path_node().is_some()
    {
        return true;
    }
    node.as_call_node()
        .is_some_and(|c| c.receiver().is_none() && c.arguments().is_none() && c.block().is_none())
}

impl Walker<'_> {
    fn slice(&self, loc: &Location<'_>) -> &[u8] {
        &self.src[loc.start() as usize..loc.end() as usize]
    }

    fn add(&mut self, begin: usize, end: usize, replacement: Vec<u8>) {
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
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        ));
    }

    fn on_send(&mut self, call: &ruby_prism::CallNode<'_>) {
        let name = call.name();
        let name = name.as_slice();
        if !matches!(name, b"+" | b"-" | b"*" | b"/" | b"**") {
            return;
        }
        let Some(recv) = call.receiver() else {
            return;
        };
        if !variable_receiver(&recv) {
            return;
        }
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
        if args.len() != 1 || !useless(self.src, name, &args[0], self.whitequark) {
            return;
        }
        let (b, e) = send_range(call);
        let replacement = self.slice(&recv.location()).to_vec();
        self.add(b, e, replacement);
    }

    fn on_op_asgn(
        &mut self,
        whole: &Location<'_>,
        var: &Location<'_>,
        op: &[u8],
        value: &Node<'_>,
    ) {
        if !useless(self.src, op, value, self.whitequark) {
            return;
        }
        let v = self.slice(var).to_vec();
        let mut replacement = v.clone();
        replacement.extend_from_slice(b" = ");
        replacement.extend_from_slice(&v);
        self.add(whole.start() as usize, whole.end() as usize, replacement);
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.on_op_asgn(
            &node.location(),
            &node.name_loc(),
            op.as_slice(),
            &node.value(),
        );
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_instance_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.on_op_asgn(
            &node.location(),
            &node.name_loc(),
            op.as_slice(),
            &node.value(),
        );
        ruby_prism::visit_instance_variable_operator_write_node(self, node);
    }

    fn visit_class_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.on_op_asgn(
            &node.location(),
            &node.name_loc(),
            op.as_slice(),
            &node.value(),
        );
        ruby_prism::visit_class_variable_operator_write_node(self, node);
    }

    fn visit_global_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.on_op_asgn(
            &node.location(),
            &node.name_loc(),
            op.as_slice(),
            &node.value(),
        );
        ruby_prism::visit_global_variable_operator_write_node(self, node);
    }

    fn visit_constant_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        self.on_op_asgn(
            &node.location(),
            &node.name_loc(),
            op.as_slice(),
            &node.value(),
        );
        ruby_prism::visit_constant_operator_write_node(self, node);
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantPathOperatorWriteNode<'pr>,
    ) {
        let op = node.binary_operator();
        let target = node.target().location();
        self.on_op_asgn(&node.location(), &target, op.as_slice(), &node.value());
        ruby_prism::visit_constant_path_operator_write_node(self, node);
    }
}
