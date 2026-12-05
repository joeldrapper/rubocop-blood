//! `Security/Eval`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches every Parser `send` (not `csend`)
//! `(send {nil? (send nil? :binding) (const {cbase nil?} :Kernel)} :eval
//! $!str ...)` and flags its selector, unless the first argument is a `dstr`
//! that is `recursive_literal?`. Parser-vs-Prism mapping:
//!
//! * `send` = a non-safe-navigation Prism CallNode named `eval`. The sends
//!   Parser nests in other nodes (operator-assignment and multiple-assignment
//!   targets) never have arguments or are named `eval=`, so they never match.
//! * The receiver `(send nil? :binding)` is a receiverless `binding` call
//!   with no arguments (a `&blk` is one in Parser) and no literal block
//!   (Parser wraps it in a `block`); a local variable `binding` does not
//!   count. `(const {cbase nil?} :Kernel)` is `util::is_global_const`.
//! * The first Parser argument is Prism's first argument, or the `&blk`
//!   (BlockArgumentNode) when there is none: a block-pass is not a `str`.
//! * `str` is a StringNode or `__FILE__` (SourceFileNode: Parser emits file
//!   and line as literals). A StringNode Parser builds as a `dstr` of `str`s
//!   (a multi-line string or heredoc) is recursively literal, so it does not
//!   offend either. An InterpolatedStringNode is a `dstr`.
//! * `recursive_literal?` is reproduced on Prism nodes (`recursive_literal`):
//!   `and`/`or`, composite literals (`dstr`, `xstr`, `dsym`, `array`,
//!   `hash`, ranges, `regexp`), `begin` (interpolation, parentheses) and
//!   `pair` recurse into their children; a `send` (not `csend`, no literal
//!   block) of a comparison operator, `*`, `!` or `<=>` recurses into its
//!   receiver and arguments; anything else must be a Parser literal.
//!   `__LINE__` is an `int`; `__ENCODING__` a `const`; an implicit hash value
//!   (`{a:}`) an `lvar`/`send` that is never literal; a regexp in a
//!   condition (`match_current_line`) and flip-flops are not literals.

use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Security/Eval";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Eval),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest --only), fixtures at \
            TargetRubyVersion 2.6/default/3.4 and ParserEngine parser_prism (recursive_literal? \
            shapes: operators, csend, !/not on regexp and ranges, flip-flops, xstr, dsym, \
            %-literals, heredocs, __FILE__/__LINE__/__ENCODING__, splat/kwsplat/block-pass, \
            binding(&b)/binding(), cbase/scoped Kernel, _1/it, directives), CRLF, magic \
            encoding, invalid UTF-8; no autocorrect",
};

const MSG: &str = "The use of `eval` is a serious security risk.";

/// `LITERAL_RECURSIVE_METHODS`.
const RECURSIVE_METHODS: &[&[u8]] = &[
    b"==", b"===", b"!=", b"<=", b">=", b">", b"<", b"*", b"!", b"<=>",
];

pub struct Eval;

pub struct Cfg;

impl super::NativeCop for Eval {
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
        let mut w = Walker { offenses: vec![] };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// `(send nil? :binding)`.
fn is_binding_send(node: &Node<'_>) -> bool {
    node.as_call_node().is_some_and(|c| {
        c.receiver().is_none()
            && c.name().as_slice() == b"binding"
            && c.arguments().is_none()
            && c.block().is_none()
    })
}

/// The receiver alternatives of the pattern.
fn receiver_matches(call: &CallNode<'_>) -> bool {
    match call.receiver() {
        None => true,
        Some(r) => is_binding_send(&r) || is_global_const(&r, &[b"Kernel"]),
    }
}

/// The call's first argument in Parser's sense.
fn first_arg<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if let Some(a) = call.arguments().and_then(|a| a.arguments().iter().next()) {
        return Some(a);
    }
    call.block()
        .filter(|b| b.as_block_argument_node().is_some())
}

/// Whether `node` offends as the first argument: not a `str`, and not a
/// recursively literal `dstr`.
fn offends(node: &Node<'_>) -> bool {
    if node.as_string_node().is_some() || node.as_source_file_node().is_some() {
        return false;
    }
    match node.as_interpolated_string_node() {
        Some(_) => !recursive_literal(node),
        None => true,
    }
}

/// `children.compact.all?(&:recursive_literal?)` over Prism nodes.
fn all_recursive<'pr>(mut nodes: impl Iterator<Item = Node<'pr>>) -> bool {
    nodes.all(|n| recursive_literal(&n))
}

/// The statements of a Parser `begin` body (parentheses, interpolation).
fn body_recursive(body: Option<Node<'_>>) -> bool {
    match body {
        None => true,
        Some(b) => match b.as_statements_node() {
            Some(s) => all_recursive(s.body().iter()),
            None => recursive_literal(&b),
        },
    }
}

/// `Node#recursive_literal?` for the Parser node `node` stands for.
fn recursive_literal(node: &Node<'_>) -> bool {
    match node {
        // Basic literals (`str`, `int`, `float`, `sym`, `true`, ...).
        Node::StringNode { .. }
        | Node::SourceFileNode { .. }
        | Node::SourceLineNode { .. }
        | Node::IntegerNode { .. }
        | Node::FloatNode { .. }
        | Node::RationalNode { .. }
        | Node::ImaginaryNode { .. }
        | Node::SymbolNode { .. }
        | Node::TrueNode { .. }
        | Node::FalseNode { .. }
        | Node::NilNode { .. }
        | Node::XStringNode { .. }
        | Node::RegularExpressionNode { .. } => true,
        Node::InterpolatedStringNode { .. } => {
            all_recursive(node.as_interpolated_string_node().unwrap().parts().iter())
        }
        Node::InterpolatedXStringNode { .. } => {
            all_recursive(node.as_interpolated_x_string_node().unwrap().parts().iter())
        }
        Node::InterpolatedSymbolNode { .. } => {
            all_recursive(node.as_interpolated_symbol_node().unwrap().parts().iter())
        }
        // The `regopt` child is a literal.
        Node::InterpolatedRegularExpressionNode { .. } => all_recursive(
            node.as_interpolated_regular_expression_node()
                .unwrap()
                .parts()
                .iter(),
        ),
        Node::EmbeddedStatementsNode { .. } => body_recursive(
            node.as_embedded_statements_node()
                .unwrap()
                .statements()
                .map(|s| s.as_node()),
        ),
        Node::ParenthesesNode { .. } => body_recursive(node.as_parentheses_node().unwrap().body()),
        Node::ArrayNode { .. } => all_recursive(node.as_array_node().unwrap().elements().iter()),
        Node::HashNode { .. } => all_recursive(node.as_hash_node().unwrap().elements().iter()),
        Node::KeywordHashNode { .. } => {
            all_recursive(node.as_keyword_hash_node().unwrap().elements().iter())
        }
        Node::AssocNode { .. } => {
            let a = node.as_assoc_node().unwrap();
            recursive_literal(&a.key()) && recursive_literal(&a.value())
        }
        Node::RangeNode { .. } => {
            let r = node.as_range_node().unwrap();
            r.left().is_none_or(|n| recursive_literal(&n))
                && r.right().is_none_or(|n| recursive_literal(&n))
        }
        Node::AndNode { .. } => {
            let a = node.as_and_node().unwrap();
            recursive_literal(&a.left()) && recursive_literal(&a.right())
        }
        Node::OrNode { .. } => {
            let o = node.as_or_node().unwrap();
            recursive_literal(&o.left()) && recursive_literal(&o.right())
        }
        Node::CallNode { .. } => {
            let c = node.as_call_node().unwrap();
            if c.is_safe_navigation()
                || c.block().is_some_and(|b| b.as_block_node().is_some())
                || !RECURSIVE_METHODS.contains(&c.name().as_slice())
            {
                return false;
            }
            // Every recursive method is an operator with a receiver.
            c.receiver().is_some_and(|r| recursive_literal(&r))
                && c.arguments()
                    .is_none_or(|a| all_recursive(a.arguments().iter()))
                && c.block().is_none()
        }
        _ => false,
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.name().as_slice() == b"eval"
            && !node.is_safe_navigation()
            && receiver_matches(node)
            && first_arg(node).is_some_and(|a| offends(&a))
            && let Some(sel) = node.message_loc()
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                sel.start() as usize,
                sel.end() as usize,
                None,
            ));
        }
        ruby_prism::visit_call_node(self, node);
    }
}
