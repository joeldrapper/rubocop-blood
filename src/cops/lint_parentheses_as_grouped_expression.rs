//! `Lint/ParenthesesAsGroupedExpression`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send`/`csend` with one
//! argument whose `loc.begin` is `(` and whose source starts with `(`, and
//! removes the space between the selector and that `(`. Parser-vs-Prism
//! mapping:
//!
//! * `send`/`csend` = a CallNode. Parser's `index`/`indexasgn` (`a[i]`,
//!   `a[i] = v`) are not sends, but their `[]`/`[]=` names are operator
//!   methods, which upstream accepts anyway. Parser's argument count is
//!   Prism's arguments plus a `&blk` block argument.
//! * The first argument must be a Parser `begin` with parentheses: a call
//!   argument with `loc.begin` `(` whose source starts with `(` is either
//!   that or a call on a parenthesized receiver (`(a).b(1)`), which
//!   `chained_calls?` accepts. So only a ParenthesesNode argument is
//!   checked; its Parser children are the statements of its body.
//! * `(;)` and `()` are an empty `begin` in both parsers; `not_a_single_expression?`
//!   reads `tSEMI` tokens from `file.tokens()` outside the first statement.
//! * `assignment?` is `ASSIGNMENTS` (variable/constant writes, `masgn`, the
//!   `op`/`or`/`and` writes, Prism's `*OperatorWrite`/`*OrWrite`/`*AndWrite`
//!   nodes) or, on dispatch nodes, `setter_method?` (Prism's `equal_loc`:
//!   attribute and index writes); `call_type? && assignment_method?` adds a
//!   non-index call named `...=` (not a comparison). Its `children.last` is
//!   the write's value or the call's last argument (a `&blk` there is no
//!   value; a call with no arguments makes upstream raise, so no offense).
//! * `any_block` = a CallNode/SuperNode/ForwardingSuperNode with a BlockNode,
//!   or a LambdaNode; `command_call?` looks at the call itself (`super`/
//!   `yield` by their parentheses), never at `zsuper` or `lambda`.
//! * Modifier `if`/`unless`/`while`/`until`: no `end` keyword (and not a
//!   ternary or a `begin ... end while`, which is Parser's `while_post`).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use ruby_prism::{CallNode, Location, Node, Visit};

pub const COP_NAME: &str = "Lint/ParenthesesAsGroupedExpression";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ParenthesesAsGroupedExpression),
    notes: "zero diffs (no options): spec corpus, 5 repos src/default, rubocop spec suite, -a/-A on the repos and the spec mini corpus; ~165 edge files at TargetRubyVersion 2.7/3.0/3.3/3.4 (send/csend/`::`, operators after parens, ranges, hash/array args, blocks/numblock/`it`, yield/super, semicolons, comments, multi-line, heredocs, all assignment/keyword/modifier/command-call shapes, CRLF, BOM, Latin-1, Shift_JIS, binary, directives, __END__), -a/-A alone and with Style/RedundantParentheses; `x in y` is Parser's `match_pattern` (offense) before 3.0",
};

/// rubocop-ast's `OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// rubocop-ast's `COMPARISON_OPERATORS`.
const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

pub struct ParenthesesAsGroupedExpression;

impl super::NativeCop for ParenthesesAsGroupedExpression {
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

pub struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'f, 'a> {
    file: &'f super::FileContext<'a>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}

fn loc_is(loc: Option<Location<'_>>, text: &[u8]) -> bool {
    loc.is_some_and(|l| l.as_slice() == text)
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn is_operator(name: &[u8]) -> bool {
    OPERATOR_METHODS.contains(&name)
}

/// Parser's `index`/`indexasgn`: `a[i]`, `a[i] = v` (not `a.[](i)`).
fn is_index(call: &CallNode<'_>) -> bool {
    call.call_operator_loc().is_none() && matches!(call.name().as_slice(), b"[]" | b"[]=")
}

fn has_block_arg(call: &CallNode<'_>) -> bool {
    call.block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
}

/// Parser's argument count of a call (a `&blk` counts).
fn arg_count(call: &CallNode<'_>) -> usize {
    call.arguments().map_or(0, |a| a.arguments().len()) + usize::from(has_block_arg(call))
}

/// The Parser children of a parenthesized `begin`.
fn paren_children<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let p = node.as_parentheses_node()?;
    Some(match p.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    })
}

impl Walker<'_, '_> {
    fn check(&mut self, node: &CallNode<'_>) {
        // `valid_context?`
        if arg_count(node) != 1 {
            return;
        }
        let Some(first) = node.arguments().and_then(|a| a.arguments().iter().next()) else {
            return;
        };
        // Only a parenthesized `begin` passes `parenthesized_call?`,
        // `start_with?('(')` and `chained_calls?` (see the module doc).
        let Some(children) = paren_children(&first) else {
            return;
        };
        if is_operator(node.name().as_slice()) || node.equal_loc().is_some() {
            return;
        }
        // `spaces_before_left_parenthesis` (checked first: it is cheaper)
        if loc_is(node.closing_loc(), b")") {
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        let (begin, end) = range(&first.location());
        let sel_end = selector.end() as usize;
        if begin <= sel_end || self.invalid_bare_argument(&first, &children) {
            return;
        }
        let argument = self.file.source.quote(begin, end);
        let message = format!("`{}` interpreted as grouped expression.", argument.text);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == sel_end && o.end == begin)
        {
            return;
        }
        let edit = Edit {
            begin: sel_end,
            end: begin,
            replacement: vec![],
            replacement_json: None,
        };
        self.offenses.push(
            offense(
                COP_NAME,
                Severity::Warning,
                message,
                sel_end,
                begin,
                Some(vec![edit]),
            )
            .with_message_state(argument.state(State::FORMATTED_BINARY)),
        );
    }

    fn invalid_bare_argument(&self, arg: &Node<'_>, children: &[Node<'_>]) -> bool {
        // `multiple_statements?` / `not_a_single_expression?`
        let Some(expression) = children.first() else {
            return true;
        };
        if children.len() > 1 {
            return true;
        }
        let (b, e) = range(&arg.location());
        let (eb, ee) = range(&expression.location());
        if self
            .file
            .tokens()
            .within(b, e)
            .any(|t| t.semicolon() && !(t.begin >= eb && t.end <= ee))
        {
            return true;
        }
        // Parser before 3.0 reads `x in y` as `match_pattern`, not
        // `match_pattern_p`.
        innermost_invalid(expression, self.file.config.target_ruby_version() >= 3.0)
    }
}

/// The checks on `innermost_expression`: through `begin`s of one child.
fn innermost_invalid(node: &Node<'_>, match_pattern_p: bool) -> bool {
    if let Some(c) = paren_children(node).filter(|c| c.len() == 1) {
        return innermost_invalid(&c[0], match_pattern_p);
    }
    multiple_values_assignment(node)
        || keyword_operator(node, match_pattern_p)
        || modifier_expression(node)
        || command_call_operand(node)
}

/// `node.assignment? || (node.call_type? && node.assignment_method?)`, with
/// `node.children.last`: `Some(None)` when that is no value node.
fn assignment<'pr>(node: &Node<'pr>) -> Option<Option<Node<'pr>>> {
    macro_rules! writes {
        ($($m:ident),* $(,)?) => {
            $(if let Some(n) = node.$m() { return Some(Some(n.value())); })*
        };
    }
    writes!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_multi_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_call_operator_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
        as_index_operator_write_node,
        as_index_or_write_node,
        as_index_and_write_node,
    );
    let call = node.as_call_node()?;
    let name = call.name().as_slice();
    let assignment_method =
        !is_index(&call) && name.ends_with(b"=") && !COMPARISON_OPERATORS.contains(&name);
    if call.equal_loc().is_none() && !assignment_method {
        return None;
    }
    if has_block_arg(&call) {
        return Some(None);
    }
    Some(call.arguments().and_then(|a| a.arguments().iter().last()))
}

fn multiple_values_assignment(node: &Node<'_>) -> bool {
    if node.as_multi_write_node().is_some() {
        return true;
    }
    match assignment(node) {
        None => false,
        Some(Some(v)) => v.as_array_node().is_some_and(|a| a.opening_loc().is_none()),
        // `children.last` is the method name: upstream raises (no offense).
        Some(None) => node
            .as_call_node()
            .is_some_and(|c| c.arguments().is_none() && !has_block_arg(&c)),
    }
}

/// `negation_method?` with the selector `!` or `not`, on a `send`.
fn prefix_negation(node: &Node<'_>, selector: &[u8]) -> bool {
    node.as_call_node().is_some_and(|c| {
        !c.is_safe_navigation()
            && c.receiver().is_some()
            && c.name().as_slice() == b"!"
            && loc_is(c.message_loc(), selector)
    })
}

fn keyword_operator(node: &Node<'_>, match_pattern_p: bool) -> bool {
    if let Some(n) = node.as_and_node() {
        return n.operator_loc().as_slice() == b"and";
    }
    if let Some(n) = node.as_or_node() {
        return n.operator_loc().as_slice() == b"or";
    }
    node.as_rescue_modifier_node().is_some()
        || (match_pattern_p && node.as_match_predicate_node().is_some())
        || prefix_negation(node, b"not")
}

fn modifier_expression(node: &Node<'_>) -> bool {
    if let Some(n) = node.as_if_node() {
        return n.if_keyword_loc().is_some() && n.end_keyword_loc().is_none();
    }
    if let Some(n) = node.as_unless_node() {
        return n.end_keyword_loc().is_none();
    }
    if let Some(n) = node.as_while_node() {
        return !n.is_begin_modifier() && n.end_keyword_loc().is_none();
    }
    if let Some(n) = node.as_until_node() {
        return !n.is_begin_modifier() && n.end_keyword_loc().is_none();
    }
    false
}

fn command_call_operand(node: &Node<'_>) -> bool {
    if let Some(value) = assignment(node) {
        value.is_some_and(|v| command_call_value(&v))
    } else if prefix_negation(node, b"!") {
        command_call_value(&node.as_call_node().unwrap().receiver().unwrap())
    } else {
        command_call_with_do_block(node)
    }
}

fn command_call_value(node: &Node<'_>) -> bool {
    command_call(node) || command_call_operand(node)
}

/// `command_call?`: a block is judged by its call (`send_node`).
fn command_call(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        return !is_index(&c)
            && (c.arguments().is_some() || has_block_arg(&c))
            && !loc_is(c.closing_loc(), b")")
            && !is_operator(c.name().as_slice());
    }
    if let Some(s) = node.as_super_node() {
        let block_arg = s
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some());
        return (s.arguments().is_some() || block_arg) && !loc_is(s.rparen_loc(), b")");
    }
    if let Some(y) = node.as_yield_node() {
        return y.arguments().is_some() && !loc_is(y.rparen_loc(), b")");
    }
    false
}

fn command_call_with_do_block(node: &Node<'_>) -> bool {
    // `node = node.receiver while node.call_type? && node.receiver`
    if let Some(c) = node.as_call_node() {
        let literal_block = c.block().is_some_and(|b| b.as_block_node().is_some());
        if let Some(r) = c.receiver().filter(|_| !literal_block && !is_index(&c)) {
            return command_call_with_do_block(&r);
        }
    }
    let block = if let Some(c) = node.as_call_node() {
        c.block().and_then(|b| b.as_block_node())
    } else if let Some(s) = node.as_super_node() {
        s.block().and_then(|b| b.as_block_node())
    } else {
        None
    };
    block.is_some_and(|b| b.closing_loc().as_slice() == b"end") && command_call(node)
}
