//! `Lint/LiteralAssignmentInCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) hooks `on_if`/`on_while`/`on_until` and walks
//! every descendant of the condition (the node itself included), skipping
//! the `body` of any `block`/`numblock`/`itblock`/`def`/`defs` on the way.
//! Each equals-assignment with an operator (`lvasgn`, `ivasgn`, `cvasgn`,
//! `gvasgn`, `casgn`, `masgn`) whose right-hand side is made only of literals
//! is flagged from the `=` to the end of the right-hand side. There is no
//! autocorrection. Parser-vs-Prism mapping:
//!
//! * `if` = Prism IfNode (`if`, modifier `if`, ternary, `elsif`) and
//!   UnlessNode, except the IfNode/UnlessNode Prism makes of a `case`/`in`
//!   guard (Parser's `if_guard`, which is not an `if`). `while`/`until` =
//!   WhileNode/UntilNode, except `begin ... end while` (Parser's
//!   `while_post`/`until_post`, which upstream does not hook).
//! * The assignments = Local/Instance/Class/GlobalVariableWriteNode,
//!   ConstantWriteNode, ConstantPathWriteNode, MultiWriteNode. The
//!   operator-less ones Parser nests in `masgn`/`rescue`/`for` are Prism's
//!   *TargetNodes, which never match. `a[i] = 1`/`a.b = 1` are sends.
//! * A literal block hangs off Prism's call (`block`), so a BlockNode's body
//!   is skipped while its parameters (Parser's `args`) are walked; DefNode
//!   and LambdaNode likewise. `scope_body?` compares with structural `==`:
//!   when a block's `send` child equals its body (`foo(x = 1) { foo(x = 1) }`)
//!   upstream skips the send too, which is reproduced with `ParserEq` (and
//!   for `super(x = 1) { super(x = 1) }`).
//! * Literals (`Node#literal?`): `str` (a StringNode, `__FILE__`, but not a
//!   string literal spanning lines, which Parser makes a `dstr`), `int`
//!   (also `__LINE__`, and `- 1` under parser_whitequark), `float`,
//!   `rational`, `complex`, `sym`, `dsym` (also interpolated), `regexp`
//!   (also interpolated), `true`/`false`/`nil`, `irange`/`erange` (whatever
//!   the endpoints). `dstr` (InterpolatedStringNode) and `xstr` are not;
//!   arrays need literal elements, hashes literal pair keys and values
//!   (a `**kwsplat` is not looked at, as `HashNode#keys`/`#values` skip it;
//!   a KeywordHashNode element of an array is a Parser `hash`). Parentheses
//!   are a `begin`, not a literal. A splat is never a literal, so
//!   `parallel_assignment_with_splat_operator?` never decides anything.

use super::util::{ParserEq, offense, parser_args, parser_sexp, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use ruby_prism::{
    BlockNode, CallNode, DefNode, InNode, LambdaNode, Location, Node, SuperNode, UnlessNode,
    UntilNode, Visit, WhileNode,
};

pub const COP_NAME: &str = "Lint/LiteralAssignmentInCondition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&LiteralAssignmentInCondition),
    notes: "0 diffs: spec corpus, src/default repos (also with an Enabled: true \
            config), and stress cases (multi-line strings/heredocs as dstr, \
            `- 1` under parser_whitequark, kwsplat hashes, in-guards, while_post, \
            block/def/lambda bodies, send/super == body quirk). No options; \
            no autocorrect.",
};

pub struct LiteralAssignmentInCondition;

pub struct Cfg;

impl super::NativeCop for LiteralAssignmentInCondition {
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
        let mut w = Walker {
            file,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            whitequark,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    eq: ParserEq<'a>,
    whitequark: bool,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    /// `on_if`: walk the condition.
    fn on_condition(&mut self, cond: &Node<'_>) {
        let mut c = Condition { w: self };
        c.visit(cond);
    }

    fn check(&mut self, operator: Location<'_>, rhs: &Node<'_>) {
        if !self.all_literals(rhs) {
            return;
        }
        let begin = operator.start() as usize;
        let end = rhs.location().end() as usize;
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let r = rhs.location();
        let literal = self.file.source.quote(r.start() as usize, r.end() as usize);
        let message = format!(
            "Don't use literal assignment `= {}` in conditional, \
             should be `==` or non-literal operand.",
            literal.text
        );
        self.offenses.push(
            offense(COP_NAME, Severity::Warning, message, begin, end, None)
                .with_message_state(literal.state(State::FORMATTED_BINARY)),
        );
    }

    fn all_literals(&self, node: &Node<'_>) -> bool {
        if let Some(n) = node.as_array_node() {
            n.elements().iter().all(|e| self.all_literals(&e))
        } else if let Some(n) = node.as_hash_node() {
            self.pairs_literal(n.elements().iter())
        } else if let Some(n) = node.as_keyword_hash_node() {
            self.pairs_literal(n.elements().iter())
        } else if node.as_string_node().is_some() {
            // A string literal spanning lines is a Parser `dstr`.
            !parser_sexp(&self.file.source.raw, node).starts_with(b"(dstr")
        } else if let Some(c) = node.as_call_node() {
            self.whitequark && signed_numeric(&c).is_some()
        } else {
            node.as_integer_node().is_some()
                || node.as_float_node().is_some()
                || node.as_rational_node().is_some()
                || node.as_imaginary_node().is_some()
                || node.as_symbol_node().is_some()
                || node.as_interpolated_symbol_node().is_some()
                || node.as_regular_expression_node().is_some()
                || node.as_interpolated_regular_expression_node().is_some()
                || node.as_true_node().is_some()
                || node.as_false_node().is_some()
                || node.as_nil_node().is_some()
                || node.as_range_node().is_some()
                || node.as_source_file_node().is_some()
                || node.as_source_line_node().is_some()
        }
    }

    fn pairs_literal<'pr>(&self, mut elements: impl Iterator<Item = Node<'pr>>) -> bool {
        elements.all(|e| match e.as_assoc_node() {
            Some(pair) => self.all_literals(&pair.value()) && self.all_literals(&pair.key()),
            None => true,
        })
    }

    /// Whether Parser's `send` child of the `block` for `call` is `==` to the
    /// block's body (upstream's `scope_body?` then skips it too).
    fn send_equals_body(&self, call: &CallNode<'_>, block: &BlockNode<'_>) -> bool {
        let Some(stmt) = single_body(block) else {
            return false;
        };
        let mut send = if call.is_safe_navigation() {
            b"(csend".to_vec()
        } else {
            b"(send".to_vec()
        };
        match call.receiver() {
            Some(r) => {
                send.push(b' ');
                send.extend(self.eq.sexp(&r));
            }
            None => send.extend_from_slice(b" nil"),
        }
        let name = call.name();
        let name = name.as_slice();
        send.extend_from_slice(format!(" {}:", name.len()).as_bytes());
        send.extend_from_slice(name);
        self.args_sexp(
            call.arguments().map(|a| a.arguments().iter().collect()),
            &mut send,
        );
        send == self.eq.sexp(&stmt)
    }

    /// The same for a `super(...)` with a literal block: its `super` child
    /// equals a body that is a `super` with equal arguments.
    fn super_equals_body(&self, node: &SuperNode<'_>, block: &BlockNode<'_>) -> bool {
        let Some(body) = single_body(block).and_then(|s| s.as_super_node()) else {
            return false;
        };
        if body.block().is_some_and(|b| b.as_block_node().is_some()) {
            return false;
        }
        let (mut a, mut b) = (vec![], vec![]);
        self.args_sexp(
            node.arguments().map(|a| a.arguments().iter().collect()),
            &mut a,
        );
        self.args_sexp(Some(parser_args(body.arguments(), body.block())), &mut b);
        a == b
    }

    fn args_sexp(&self, args: Option<Vec<Node<'_>>>, out: &mut Vec<u8>) {
        for a in args.unwrap_or_default() {
            out.push(b' ');
            out.extend(self.eq.sexp(&a));
        }
        out.push(b')');
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        self.on_condition(&node.predicate());
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_condition(&node.predicate());
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        if !node.is_begin_modifier() {
            self.on_condition(&node.predicate());
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        if !node.is_begin_modifier() {
            self.on_condition(&node.predicate());
        }
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        // `in pattern if guard`: Prism's IfNode/UnlessNode is Parser's
        // `if_guard`/`unless_guard`, which `on_if` does not see.
        let pattern = node.pattern();
        if let Some(g) = pattern.as_if_node() {
            self.visit(&g.predicate());
            if let Some(s) = g.statements() {
                self.visit_statements_node(&s);
            }
        } else if let Some(g) = pattern.as_unless_node() {
            self.visit(&g.predicate());
            if let Some(s) = g.statements() {
                self.visit_statements_node(&s);
            }
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

/// A block body of one statement (Parser's `body`; several are a `begin`).
fn single_body<'pr>(block: &BlockNode<'pr>) -> Option<Node<'pr>> {
    let stmts = block.body()?.as_statements_node()?;
    let mut it = stmts.body().iter();
    let first = it.next()?;
    it.next().is_none().then_some(first)
}

/// `traverse_node` over one condition.
struct Condition<'w, 'a, 'f> {
    w: &'w mut Walker<'a, 'f>,
}

impl<'pr> Visit<'pr> for Condition<'_, '_, '_> {
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.w.check(node.operator_loc(), &node.value());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_instance_variable_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableWriteNode<'pr>,
    ) {
        self.w.check(node.operator_loc(), &node.value());
        ruby_prism::visit_instance_variable_write_node(self, node);
    }

    fn visit_class_variable_write_node(&mut self, node: &ruby_prism::ClassVariableWriteNode<'pr>) {
        self.w.check(node.operator_loc(), &node.value());
        ruby_prism::visit_class_variable_write_node(self, node);
    }

    fn visit_global_variable_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableWriteNode<'pr>,
    ) {
        self.w.check(node.operator_loc(), &node.value());
        ruby_prism::visit_global_variable_write_node(self, node);
    }

    fn visit_constant_write_node(&mut self, node: &ruby_prism::ConstantWriteNode<'pr>) {
        self.w.check(node.operator_loc(), &node.value());
        ruby_prism::visit_constant_write_node(self, node);
    }

    fn visit_constant_path_write_node(&mut self, node: &ruby_prism::ConstantPathWriteNode<'pr>) {
        self.w.check(node.operator_loc(), &node.value());
        ruby_prism::visit_constant_path_write_node(self, node);
    }

    fn visit_multi_write_node(&mut self, node: &ruby_prism::MultiWriteNode<'pr>) {
        self.w.check(node.operator_loc(), &node.value());
        ruby_prism::visit_multi_write_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(block) = node.block().and_then(|b| b.as_block_node())
            && self.w.send_equals_body(node, &block)
        {
            self.visit_block_node(&block);
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        if let Some(block) = node.block().and_then(|b| b.as_block_node())
            && self.w.super_equals_body(node, &block)
        {
            self.visit_block_node(&block);
            return;
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        if let Some(p) = node.parameters() {
            self.visit(&p);
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        if let Some(p) = node.parameters() {
            self.visit(&p);
        }
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(p) = node.parameters() {
            self.visit_parameters_node(&p);
        }
    }
}
