//! `Style/RedundantException`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every receiverless `raise`/`fail`
//! send. With exactly two arguments, the first `RuntimeError`/`::RuntimeError`
//! (`exploded?`), it reports the send (MSG_1) and corrects by removing from
//! the constant to the message and replacing the message with
//! `message_source`. With exactly one argument that is
//! `RuntimeError.new(<one arg>)` (`compact?`), it reports the send (MSG_2)
//! and replaces the `new` call with `message_source`, unless a heredoc body
//! of the message ends inside that call (offense without correction). A
//! `nil` message is never reported.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser `send` = a Prism CallNode without a literal `BlockNode` (one
//!   with a literal block is Parser's `block`, which wraps the send, so the
//!   outer `raise ... do end` still matches and is reported without its
//!   block: `util::send_range`). `csend` (`&.`) never matches either
//!   pattern, which both say `send`.
//! * Parser's arguments are Prism's `arguments` plus a `&blk`
//!   BlockArgumentNode (`block_pass`, last): `raise RuntimeError, &b` is an
//!   exploded offense with a `block_pass` message (corrected to
//!   `(&b).to_s`, as upstream does).
//! * `(const {nil? cbase} :RuntimeError)` = `util::is_global_const`.
//! * `nil_type?` = NilNode.
//! * `any_str_type?` (`str`, `dstr`, `xstr`) = StringNode,
//!   InterpolatedStringNode, XStringNode, InterpolatedXStringNode and
//!   SourceFileNode (`__FILE__` is a `str` in Parser).
//! * `require_parentheses?` on a non-call: no parentheses for
//!   `basic_literal?` (true, false, nil, int incl. `__LINE__`, float,
//!   complex, rational, sym = TrueNode, FalseNode, NilNode, IntegerNode,
//!   SourceLineNode, FloatNode, ImaginaryNode, RationalNode, SymbolNode),
//!   `variable?` (lvar/ivar/gvar/cvar, incl. `_1` and `it` reads), `const`
//!   (incl. `__ENCODING__`, a `const` in Parser), `self`, `begin`
//!   (ParenthesesNode) and `array`; everything else (hash, kwargs, splat,
//!   block_pass, dsym, regexp, ranges, nth_ref/back_ref, blocks, lambdas,
//!   `yield`, `super`, `defined?`, assignments, ...) gets them.
//! * On a call (`call_type?`: `send` or `csend`, not block-wrapped):
//!   `method?(:[])` is the name `[]`, `operator_method?` the
//!   rubocop-ast operator list, `arguments?` includes a block-pass,
//!   `parenthesized?` is a `)` closing (Prism's `closing_loc`).
//! * `str.heredoc?` = a string-ish node whose opening starts with `<<`;
//!   `heredoc_end` is Prism's `closing_loc` (which also covers the
//!   terminator's indentation and newline; the `<` comparison against the
//!   `new` call's end is the same, since that call's `)` can only follow the
//!   terminator line). Prism gives a heredoc the location of its opening,
//!   as Parser's expression range.
//! * Under parser_whitequark a spaced sign folds into the numeric literal
//!   below any postfix calls (`- 1` is `(int -1)`, `- 1.abs` is `(send
//!   (int -1) :abs)`), where Prism has a `-@`/`+@` call around the operand
//!   (`util::signed_numeric_operand`): `require_parentheses?` looks at the
//!   operand, so `raise RuntimeError, - 1` becomes `raise - 1.to_s`.

use super::util::{has_parser_args, is_global_const, literal_block, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallNode, InterpolatedStringNode, InterpolatedXStringNode, Location, Node, StringNode, Visit,
    XStringNode,
};

pub const COP_NAME: &str = "Style/RedundantException";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantException),
    notes: "spec corpus, 5 repos (own and default config) and autocorrect (-a, -A, specs) with 0 diffs; no options",
};

const MSG_1: &str = "Redundant `RuntimeError` argument can be removed.";
const MSG_2: &str = "Redundant `RuntimeError.new` call can be replaced with just the message.";

/// rubocop-ast's `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

pub struct RedundantException;

pub struct Cfg {
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for RedundantException {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            whitequark: self.whitequark,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'f, 'a> {
    file: &'f super::FileContext<'a>,
    whitequark: bool,
    offenses: Vec<Offense>,
}

fn start(loc: &Location<'_>) -> usize {
    loc.start() as usize
}

fn end(loc: &Location<'_>) -> usize {
    loc.end() as usize
}

/// A Parser `send` (not `csend`, not wrapped in a `block`).
fn plain_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    node.as_call_node()
        .filter(|c| !c.is_safe_navigation() && literal_block(c).is_none())
}

/// The Parser arguments of a call: Prism's arguments, then a block-pass.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call
        .block()
        .filter(|b| b.as_block_argument_node().is_some())
    {
        args.push(b);
    }
    args
}

fn string_message(node: &Node<'_>) -> bool {
    node.as_string_node().is_some()
        || node.as_interpolated_string_node().is_some()
        || node.as_x_string_node().is_some()
        || node.as_interpolated_x_string_node().is_some()
        || node.as_source_file_node().is_some()
}

fn require_parentheses(node: &Node<'_>, whitequark: bool) -> bool {
    if whitequark
        && let Some((operand, _)) = node
            .as_call_node()
            .and_then(|c| super::util::signed_numeric_operand(&c))
    {
        return require_parentheses(&operand, whitequark);
    }
    // `call_type?` is `send` or `csend`; a call with a literal block is a
    // Parser `block`.
    if let Some(call) = node.as_call_node().filter(|c| literal_block(c).is_none()) {
        let name = call.name();
        let name = name.as_slice();
        let parenthesized = call.closing_loc().is_some_and(|c| c.as_slice() == b")");
        return name != b"[]"
            && (OPERATOR_METHODS.contains(&name) || (has_parser_args(&call) && !parenthesized));
    }
    !(node.as_true_node().is_some()
        || node.as_false_node().is_some()
        || node.as_nil_node().is_some()
        || node.as_integer_node().is_some()
        || node.as_source_line_node().is_some()
        || node.as_float_node().is_some()
        || node.as_imaginary_node().is_some()
        || node.as_rational_node().is_some()
        || node.as_symbol_node().is_some()
        || node.as_local_variable_read_node().is_some()
        || node.as_it_local_variable_read_node().is_some()
        || node.as_instance_variable_read_node().is_some()
        || node.as_global_variable_read_node().is_some()
        || node.as_class_variable_read_node().is_some()
        || node.as_constant_read_node().is_some()
        || node.as_constant_path_node().is_some()
        || node.as_source_encoding_node().is_some()
        || node.as_self_node().is_some()
        || node.as_parentheses_node().is_some()
        || node.as_array_node().is_some())
}

/// Whether some heredoc in `message` (itself included) ends before `limit`.
struct HeredocInside {
    limit: usize,
    found: bool,
}

impl HeredocInside {
    fn check(&mut self, opening: Option<Location<'_>>, closing: Option<Location<'_>>) {
        if let (Some(o), Some(c)) = (opening, closing)
            && o.as_slice().starts_with(b"<<")
            && end(&c) < self.limit
        {
            self.found = true;
        }
    }
}

impl<'pr> Visit<'pr> for HeredocInside {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.check(node.opening_loc(), node.closing_loc());
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.check(node.opening_loc(), node.closing_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &XStringNode<'pr>) {
        self.check(Some(node.opening_loc()), Some(node.closing_loc()));
    }

    fn visit_interpolated_x_string_node(&mut self, node: &InterpolatedXStringNode<'pr>) {
        self.check(Some(node.opening_loc()), Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

impl Walker<'_, '_> {
    fn message_source(&self, message: &Node<'_>) -> String {
        let loc = message.location();
        let src = self.file.source.text(start(&loc), end(&loc));
        if string_message(message) {
            src.into_owned()
        } else if require_parentheses(message, self.whitequark) {
            format!("({src}).to_s")
        } else {
            format!("{src}.to_s")
        }
    }

    fn add(&mut self, call: &CallNode<'_>, message: &str, edits: Option<Vec<Edit>>) {
        let (b, e) = send_range(call);
        if self.offenses.iter().any(|o| o.begin == b && o.end == e) {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message.to_string(),
            b,
            e,
            edits,
        ));
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.receiver().is_some() || !matches!(call.name().as_slice(), b"raise" | b"fail") {
            return;
        }
        let args = parser_args(call);
        match args.as_slice() {
            [exception, message] if is_global_const(exception, &[b"RuntimeError"]) => {
                if message.as_nil_node().is_some() {
                    return;
                }
                let ml = message.location();
                let edits = vec![
                    Edit {
                        begin: start(&exception.location()),
                        end: start(&ml),
                        replacement: vec![],
                        replacement_json: None,
                    },
                    Edit {
                        begin: start(&ml),
                        end: end(&ml),
                        replacement: self.message_source(message).into_bytes(),
                        replacement_json: None,
                    },
                ];
                self.add(call, MSG_1, Some(edits));
            }
            [arg] => {
                let Some(new_call) = plain_send(arg) else {
                    return;
                };
                if new_call.name().as_slice() != b"new"
                    || !new_call
                        .receiver()
                        .is_some_and(|r| is_global_const(&r, &[b"RuntimeError"]))
                {
                    return;
                }
                let inner = parser_args(&new_call);
                let [message] = inner.as_slice() else {
                    return;
                };
                if message.as_nil_node().is_some() {
                    return;
                }
                let (nb, ne) = send_range(&new_call);
                let mut h = HeredocInside {
                    limit: ne,
                    found: false,
                };
                h.visit(message);
                let edits = (!h.found).then(|| {
                    vec![Edit {
                        begin: nb,
                        end: ne,
                        replacement: self.message_source(message).into_bytes(),
                        replacement_json: None,
                    }]
                });
                self.add(call, MSG_2, edits);
            }
            _ => {}
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
