//! `Style/YodaCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send` (not `csend`) of a
//! comparison operator but `===`, skipping non-equality operators under the
//! `*_equality_operators_only` styles and `__FILE__ == $0` (or `!=`,
//! `$PROGRAM_NAME`). With `rhs` the first argument and `lhs` the receiver,
//! the call is fine when there is no argument, when both or neither side is
//! a "constant portion" (`recursive_literal?` or `const_type?`), or when
//! `lhs` is a `dstr` or a `regexp` with a `#{}`. Otherwise the require
//! styles report a constant `rhs` and the forbid styles a constant `lhs`.
//!
//! Parser shapes over Prism:
//!
//! * The `send` is the `CallNode` without its literal block (Parser wraps
//!   it in a `block`); its arguments are Prism's plus a `&blk` block pass,
//!   so `1.==(&b)` has a (non-literal) first argument.
//! * `recursive_literal?`: a `send` (no `&.`, no literal block) of a
//!   comparison operator, `*`, `!` or `<=>` whose receiver and arguments
//!   are literal (`!()` / `not()` have the empty `begin` as receiver, which
//!   is); `and`/`or`, `begin` (parentheses, `#{}`), `pair` and the composite
//!   literals (`dstr`, `dsym`, `xstr`, `regexp`, `array`, `hash`, ranges)
//!   whose children all are (`#@a` interpolates the variable itself, a
//!   splat or `**h` is not literal); and the basic literals, with
//!   `__FILE__`/`__LINE__` as `str`/`int`. Under parser_whitequark `- 1` is
//!   one `int`; under parser_prism it is a `-@` send, not literal.
//!   `__ENCODING__` is the `const` `Encoding::UTF_8`.
//! * `dstr`: an interpolated or concatenated string, or a string literal
//!   spanning source lines (`util::parser_sexp`). A regexp's interpolation
//!   is a `begin` child, so `/#@a/` does not count.
//! * The correction is upstream's: either insert `"rhs op "` before the
//!   receiver and remove from the receiver's end to the send's end, or
//!   remove from the send's start to the argument and insert `" op lhs"`
//!   after it (so `1.==(x)` becomes `x == 1)`, as upstream makes it).

use super::util::{literal_block, parser_args, parser_sexp, send_range, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/YodaCondition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&YodaCondition),
    notes: "0 diffs (offenses, -a, -A): spec corpus (all 4 styles), full corpus, default repos under each non-default style, edge file (heredoc, CRLF, multibyte, &., numblock/itblock, block pass) under all styles at 2.7/3.4 and parser_prism",
};

/// `RESTRICT_ON_SEND` (`COMPARISON_OPERATORS`) less `===`
/// (`NONCOMMUTATIVE_OPERATORS`).
const COMPARISONS: &[&[u8]] = &[b"==", b"!=", b"<=", b">=", b">", b"<"];
const EQUALITY_OPERATORS: &[&[u8]] = &[b"==", b"!="];
const ENFORCE_YODA_STYLES: &[&str] = &[
    "require_for_all_comparison_operators",
    "require_for_equality_operators_only",
];
const EQUALITY_ONLY_STYLES: &[&str] = &[
    "forbid_for_equality_operators_only",
    "require_for_equality_operators_only",
];

pub struct YodaCondition;

struct Configured {
    enforce_yoda: bool,
    equality_only: bool,
    safe: bool,
}

impl super::NativeCop for YodaCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises for a missing style or
        // one not in `SupportedStyles`; the bridge reproduces that.
        let Some(style) = cop_config.str("EnforcedStyle") else {
            return Err("EnforcedStyle is not a string".into());
        };
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| s == style)
        {
            return Err(format!("EnforcedStyle {style} not in SupportedStyles"));
        }
        // `Offense#correction_safe` is `safe_autocorrect?` (`Safe: false` by
        // default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            enforce_yoda: ENFORCE_YODA_STYLES.contains(&style),
            equality_only: EQUALITY_ONLY_STYLES.contains(&style),
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            fold: file.config.parser_engine() == "parser_whitequark",
            out: vec![],
        };
        v.visit(&file.parse.node());
        v.out
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Configured,
    fold: bool,
    out: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn text(&self, (b, e): (usize, usize)) -> String {
        self.file.source.text(b, e).into_owned()
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() {
            return;
        }
        let method = call.name().as_slice();
        if !COMPARISONS.contains(&method) {
            return;
        }
        let args = parser_args(call.arguments(), call.block());
        if self.cfg.equality_only && !EQUALITY_OPERATORS.contains(&method) {
            return;
        }
        let Some(lhs) = call.receiver() else {
            return;
        };
        if file_constant_equal_program_name(&lhs, method, &args) {
            return;
        }
        // `valid_yoda?`.
        let Some(rhs) = args.first() else {
            return;
        };
        let (cl, cr) = (self.constant_portion(&lhs), self.constant_portion(rhs));
        if cl == cr || self.interpolation(&lhs) {
            return;
        }
        if self.cfg.enforce_yoda == cl {
            return;
        }
        let node = send_range(call);
        let recv = range(&lhs);
        let arg = range(rhs);
        let op = reverse_comparison(method);
        let mut c = Corrector::new(self.file.source.raw.len());
        if cr {
            // `move_argument_to_front`.
            let replacement = format!("{} {op} ", self.text(arg));
            let _ = c.insert_before(recv.0, recv.1, replacement);
            let _ = c.remove(recv.1, node.1);
        } else {
            // `move_receiver_to_back`.
            let _ = c.remove(node.0, arg.0);
            let _ = c.insert_after(arg.0, arg.1, format!(" {op} {}", self.text(recv)));
        }
        let mut o = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Reverse the order of the operands `{}`.", self.text(node)),
            begin: node.0,
            end: node.1,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        };
        o.correction_safe = self.cfg.safe;
        self.out.push(o);
    }

    /// `constant_portion?`: `recursive_literal?` or `const_type?`.
    fn constant_portion(&self, node: &Node<'_>) -> bool {
        recursive_literal(node, self.fold)
            || node.as_constant_read_node().is_some()
            || node.as_constant_path_node().is_some()
            || node.as_source_encoding_node().is_some()
    }

    /// `interpolation?`: a `dstr`, or a `regexp` with a `begin` child.
    fn interpolation(&self, node: &Node<'_>) -> bool {
        match node {
            Node::InterpolatedStringNode { .. } => true,
            Node::StringNode { .. } => {
                parser_sexp(&self.file.source.raw, node).starts_with(b"(dstr")
            }
            Node::InterpolatedRegularExpressionNode { .. } => node
                .as_interpolated_regular_expression_node()
                .is_some_and(|r| {
                    r.parts()
                        .iter()
                        .any(|p| p.as_embedded_statements_node().is_some())
                }),
            _ => false,
        }
    }
}

/// `(send #source_file_path_constant? {:== :!=} (gvar #program_name?))`.
fn file_constant_equal_program_name(lhs: &Node<'_>, method: &[u8], args: &[Node<'_>]) -> bool {
    lhs.location().as_slice() == b"__FILE__"
        && EQUALITY_OPERATORS.contains(&method)
        && args.len() == 1
        && args[0]
            .as_global_variable_read_node()
            .is_some_and(|g| matches!(g.name().as_slice(), b"$0" | b"$PROGRAM_NAME"))
}

fn reverse_comparison(method: &[u8]) -> &'static str {
    match method {
        b"<" => ">",
        b"<=" => ">=",
        b">" => "<",
        b">=" => "<=",
        b"==" => "==",
        _ => "!=",
    }
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// rubocop-ast's `recursive_literal?` on the Parser node for `node`.
fn recursive_literal(node: &Node<'_>, fold: bool) -> bool {
    const METHODS: &[&[u8]] = &[
        b"==", b"===", b"!=", b"<=", b">=", b">", b"<", b"*", b"!", b"<=>",
    ];
    let all = |list: ruby_prism::NodeList<'_>| list.iter().all(|n| recursive_literal(&n, fold));
    let parts = |list: ruby_prism::NodeList<'_>| {
        list.iter().all(|p| {
            if p.as_string_node().is_some() {
                true
            } else if let Some(e) = p.as_embedded_statements_node() {
                e.statements().is_none_or(|s| all(s.body()))
            } else {
                // `#@a` is the variable itself.
                p.as_embedded_variable_node().is_none() && recursive_literal(&p, fold)
            }
        })
    };
    match node {
        Node::CallNode { .. } => {
            let c = node.as_call_node().expect("call");
            if fold && signed_numeric(&c).is_some() {
                return true;
            }
            literal_block(&c).is_none()
                && !c.is_safe_navigation()
                && METHODS.contains(&c.name().as_slice())
                && c.receiver().is_some_and(|r| recursive_literal(&r, fold))
                && parser_args(c.arguments(), c.block())
                    .iter()
                    .all(|a| recursive_literal(a, fold))
        }
        Node::AndNode { .. } => {
            let n = node.as_and_node().expect("and");
            recursive_literal(&n.left(), fold) && recursive_literal(&n.right(), fold)
        }
        Node::OrNode { .. } => {
            let n = node.as_or_node().expect("or");
            recursive_literal(&n.left(), fold) && recursive_literal(&n.right(), fold)
        }
        Node::InterpolatedStringNode { .. } => {
            parts(node.as_interpolated_string_node().expect("dstr").parts())
        }
        Node::InterpolatedSymbolNode { .. } => {
            parts(node.as_interpolated_symbol_node().expect("dsym").parts())
        }
        Node::InterpolatedXStringNode { .. } => {
            parts(node.as_interpolated_x_string_node().expect("xstr").parts())
        }
        Node::InterpolatedRegularExpressionNode { .. } => parts(
            node.as_interpolated_regular_expression_node()
                .expect("regexp")
                .parts(),
        ),
        Node::ArrayNode { .. } => all(node.as_array_node().expect("array").elements()),
        Node::HashNode { .. } => all(node.as_hash_node().expect("hash").elements()),
        Node::KeywordHashNode { .. } => all(node.as_keyword_hash_node().expect("hash").elements()),
        Node::AssocNode { .. } => {
            let n = node.as_assoc_node().expect("pair");
            recursive_literal(&n.key(), fold) && recursive_literal(&n.value(), fold)
        }
        Node::RangeNode { .. } => {
            let n = node.as_range_node().expect("range");
            n.left().is_none_or(|l| recursive_literal(&l, fold))
                && n.right().is_none_or(|r| recursive_literal(&r, fold))
        }
        Node::ParenthesesNode { .. } => {
            let n = node.as_parentheses_node().expect("begin");
            n.body().is_none_or(|b| match b.as_statements_node() {
                Some(s) => all(s.body()),
                None => recursive_literal(&b, fold),
            })
        }
        Node::StringNode { .. }
        | Node::XStringNode { .. }
        | Node::RegularExpressionNode { .. }
        | Node::SymbolNode { .. }
        | Node::IntegerNode { .. }
        | Node::FloatNode { .. }
        | Node::RationalNode { .. }
        | Node::ImaginaryNode { .. }
        | Node::TrueNode { .. }
        | Node::FalseNode { .. }
        | Node::NilNode { .. }
        | Node::SourceFileNode { .. }
        | Node::SourceLineNode { .. } => true,
        _ => false,
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
