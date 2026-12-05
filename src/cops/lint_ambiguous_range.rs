//! `Lint/AmbiguousRange`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) hooks `on_irange`/`on_erange` and flags each
//! boundary that is not `acceptable?`, wrapping it in parentheses. The
//! mapping onto Prism:
//!
//! * `irange`/`erange` = `RangeNode` (also in `when` and `in` patterns);
//!   flip-flops are `FlipFlopNode`s, as Parser's `iflipflop`/`eflipflop`.
//! * `begin` = `ParenthesesNode`; `kwbegin` (`BeginNode`) is not one.
//! * `literal?`: string, symbol, numeric, regexp, xstring, array, hash,
//!   range, `true`/`false`/`nil` nodes, interpolated or not, plus
//!   `__FILE__` (`str`) and `__LINE__` (`int`). `__ENCODING__` is a `const`.
//! * `variable?`: local, instance, class and global variable reads (also
//!   `_1`/`it`); `$1`/`$&` (`nth_ref`/`back_ref`) are not variables.
//! * `call_type?` = a `CallNode` without a literal block (one with a block
//!   is Parser's `block`; `&blk` stays an argument of the `send`).
//!   `selector` is `message_loc`.
//! * `basic_literal?` (a call's receiver): `str` (a `StringNode`, unless
//!   Parser splits it into a `dstr` by lines), `sym` (likewise `dsym`),
//!   `int`, `float`, `rational`, `complex`, `true`, `false`, `nil`.
//! * parser_whitequark lexes a sign, whitespace and an unsigned numeric as
//!   one literal (`- 1` is `(int -1)`), and binds it tighter than the calls
//!   on it: Prism's `-@(1.foo)` is Parser's `(send (int -1) :foo)`, while
//!   `- 1 ** 2` stays `-@(1 ** 2)` in both. See [`Checker::whitequark_unfold`].

use super::util::{operator_method, parser_sexp, signed_numeric};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, RangeNode, SymbolNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/AmbiguousRange";

const MSG: &str = "Wrap complex range boundaries with parentheses to avoid ambiguity.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AmbiguousRange),
    notes: "0 diffs: spec corpus, 5 default repos, RequireParenthesesForMethodChains \
            true/false on rails/mastodon/discourse, edge files (whitequark sign folding, \
            dstr/dsym receivers, CRLF, BOM, heredocs, patterns, _1/it); autocorrect -a/-A \
            on specs + rails/mastodon/sinatra (also with the option) and the edge files",
};

pub struct AmbiguousRange;

pub struct Cfg {
    /// `RequireParenthesesForMethodChains` (truthy).
    method_chains: bool,
}

impl super::NativeCop for AmbiguousRange {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            method_chains: cop_config
                .get("RequireParenthesesForMethodChains")
                .is_some_and(Value::truthy),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            src: &file.source.raw,
            method_chains: self.method_chains,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            seen: HashSet::new(),
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    method_chains: bool,
    whitequark: bool,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_range_node(&mut self, node: &RangeNode<'pr>) {
        self.on_irange(node);
        ruby_prism::visit_range_node(self, node);
    }
}

impl Checker<'_> {
    /// `on_irange`/`on_erange` with `each_boundary`.
    fn on_irange(&mut self, range: &RangeNode<'_>) {
        for boundary in [range.left(), range.right()].into_iter().flatten() {
            if self.acceptable(&boundary) {
                continue;
            }
            let loc = boundary.location();
            let (begin, end) = (loc.start() as usize, loc.end() as usize);
            // `add_offense` drops a second offense at the same range.
            if !self.seen.insert((begin, end)) {
                continue;
            }
            let mut corrector = Corrector::new(self.src.len());
            let _ = corrector.wrap(begin, end, "(", ")");
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Warning,
                message: MSG.to_string(),
                begin,
                end,
                correctable: true,
                corrector: Some(corrector),
                ..Default::default()
            });
        }
    }

    /// `acceptable?`.
    fn acceptable(&self, node: &Node<'_>) -> bool {
        node.as_parentheses_node().is_some()
            || self.literal(node)
            || self.rational_literal(node)
            || variable(node)
            || const_type(node)
            || node.as_self_node().is_some()
            || node
                .as_call_node()
                .filter(|c| !has_literal_block(c))
                .is_some_and(|c| self.acceptable_call(&c))
    }

    /// `acceptable_call?`.
    fn acceptable_call(&self, node: &CallNode<'_>) -> bool {
        if let Some(inner) = self.whitequark_unfold(node) {
            return self.acceptable(&inner);
        }
        if unary_operation(node) {
            return true;
        }
        // Require parentheses when making a method call on a literal to
        // avoid the ambiguity of `1..2.to_a`.
        if node.receiver().is_some_and(|r| self.basic_literal(&r)) {
            return false;
        }
        let name = node.name();
        if operator_method(name.as_slice()) && name.as_slice() != b"[]" {
            return false;
        }
        // `require_parentheses_for_method_chain? || node.receiver.nil?`
        !self.method_chains || node.receiver().is_none()
    }

    /// Under parser_whitequark, a Prism sign call `-@`/`+@` whose operand
    /// starts with an unsigned numeric literal (`- 1.foo`, `- 1[0]`) is
    /// Parser's node for that operand, with the sign folded into the literal
    /// (`(send (int -1) :foo)`). Returns the operand then. A bare literal
    /// (`- 1`) is left to [`Self::literal`], and `- 1 ** 2` is the same
    /// unary `-@` in both parsers.
    fn whitequark_unfold<'pr>(&self, node: &CallNode<'pr>) -> Option<Node<'pr>> {
        if !self.whitequark
            || !matches!(node.name().as_slice(), b"-@" | b"+@")
            || node.call_operator_loc().is_some()
            || node.arguments().is_some()
            || node.block().is_some()
        {
            return None;
        }
        let operand = node.receiver()?;
        if operand.location().start() <= node.location().start()
            || !self.src[operand.location().start() as usize].is_ascii_digit()
        {
            return None;
        }
        let call = operand.as_call_node()?;
        let pow_of_numeric = call.name().as_slice() == b"**"
            && call.call_operator_loc().is_none()
            && call.receiver().is_some_and(|r| is_numeric(&r));
        (!pow_of_numeric).then_some(operand)
    }

    /// `literal?`.
    fn literal(&self, node: &Node<'_>) -> bool {
        node.as_string_node().is_some()
            || node.as_interpolated_string_node().is_some()
            || node.as_x_string_node().is_some()
            || node.as_interpolated_x_string_node().is_some()
            || node.as_symbol_node().is_some()
            || node.as_interpolated_symbol_node().is_some()
            || is_numeric(node)
            || node.as_array_node().is_some()
            || node.as_hash_node().is_some()
            || node.as_regular_expression_node().is_some()
            || node.as_interpolated_regular_expression_node().is_some()
            || node.as_range_node().is_some()
            || node.as_true_node().is_some()
            || node.as_false_node().is_some()
            || node.as_nil_node().is_some()
            || node.as_source_file_node().is_some()
            || node.as_source_line_node().is_some()
            || self.signed_numeric(node).is_some()
    }

    /// `basic_literal?`: `literal?` but not `dstr`, `xstr`, `dsym`, `array`,
    /// `hash`, `irange`, `erange` or `regexp`.
    fn basic_literal(&self, node: &Node<'_>) -> bool {
        if node.as_string_node().is_some() {
            // A string literal spanning lines is a `dstr`.
            return !parser_sexp(self.src, node).starts_with(b"(dstr");
        }
        if let Some(sym) = node.as_symbol_node() {
            return !dsym(&sym);
        }
        is_numeric(node)
            || node.as_true_node().is_some()
            || node.as_false_node().is_some()
            || node.as_nil_node().is_some()
            || node.as_source_file_node().is_some()
            || node.as_source_line_node().is_some()
            || self.signed_numeric(node).is_some()
    }

    /// `RationalLiteral#rational_literal?`:
    /// `(send (int _) :/ (rational _))`.
    fn rational_literal(&self, node: &Node<'_>) -> bool {
        let Some(call) = node.as_call_node() else {
            return false;
        };
        if call.name().as_slice() != b"/" || call.is_safe_navigation() || call.block().is_some() {
            return false;
        }
        let int = |n: &Node<'_>| {
            n.as_integer_node().is_some()
                || n.as_source_line_node().is_some()
                || self
                    .signed_numeric(n)
                    .is_some_and(|l| l.as_integer_node().is_some())
        };
        let rational = |n: &Node<'_>| {
            n.as_rational_node().is_some()
                || self
                    .signed_numeric(n)
                    .is_some_and(|l| l.as_rational_node().is_some())
        };
        let args: Vec<Node<'_>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        call.receiver().is_some_and(|r| int(&r)) && args.len() == 1 && rational(&args[0])
    }

    /// `- 1` under parser_whitequark: Parser's numeric literal.
    fn signed_numeric<'pr>(&self, node: &Node<'pr>) -> Option<Node<'pr>> {
        if !self.whitequark {
            return None;
        }
        signed_numeric(&node.as_call_node()?)
    }
}

/// `int`, `float`, `rational` or `complex`.
fn is_numeric(node: &Node<'_>) -> bool {
    node.as_integer_node().is_some()
        || node.as_float_node().is_some()
        || node.as_rational_node().is_some()
        || node.as_imaginary_node().is_some()
}

/// `variable?`: `lvar`, `ivar`, `cvar`, `gvar`.
fn variable(node: &Node<'_>) -> bool {
    node.as_local_variable_read_node().is_some()
        || node.as_it_local_variable_read_node().is_some()
        || node.as_instance_variable_read_node().is_some()
        || node.as_class_variable_read_node().is_some()
        || node.as_global_variable_read_node().is_some()
}

/// `const_type?` (`__ENCODING__` is `Encoding::UTF_8`).
fn const_type(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some()
        || node.as_constant_path_node().is_some()
        || node.as_source_encoding_node().is_some()
}

/// A call with a literal block is Parser's `block`, not a `send`.
fn has_literal_block(call: &CallNode<'_>) -> bool {
    call.block().is_some_and(|b| b.as_block_node().is_some())
}

/// `unary_operation?`: an operator method whose selector starts the node.
fn unary_operation(node: &CallNode<'_>) -> bool {
    node.message_loc()
        .is_some_and(|s| s.start() == node.location().start())
        && operator_method(node.name().as_slice())
}

/// Whether Parser makes a `dsym` of a symbol literal: one `str` per source
/// line of its content, where a line continuation (`\` before the newline)
/// of a `:"..."` symbol does not split.
fn dsym(sym: &SymbolNode<'_>) -> bool {
    let content = sym.content_loc().as_slice();
    let interpolating = sym
        .opening_loc()
        .is_some_and(|o| o.as_slice().starts_with(b":\""));
    content.iter().enumerate().any(|(i, &b)| {
        if b != b'\n' || i + 1 == content.len() {
            return false;
        }
        let backslashes = content[..i]
            .iter()
            .rev()
            .take_while(|&&c| c == b'\\')
            .count();
        !(interpolating && backslashes % 2 == 1)
    })
}
