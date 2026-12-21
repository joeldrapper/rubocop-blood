//! `Lint/SendWithMixinArgument`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches every Parser `send` (not `csend`):
//! `(send {nil? self (const _ _)} {:send :public_send :__send__}
//! ({sym str} $#mixin_method?) $(const _ _)+)`. The offense runs from the
//! selector to the end of the send; the message names the mixin method, the
//! modules' sources joined by `, ` and the offense's source. The correction
//! replaces that range with `include A, B` when the send is a statement
//! (`statement?`), else with `include(A, B)`.
//!
//! Parser shapes over Prism:
//!
//! * The `send` is a non-safe-navigation `CallNode`; the other sends Parser
//!   builds (operator-assignment and multiple-assignment targets) are
//!   attribute or index calls without these arguments.
//! * The receiver is absent, a `SelfNode`, or a `const`
//!   (`ConstantReadNode`/`ConstantPathNode`, any scope).
//! * Parser's arguments are Prism's plus a block-pass, which is last and not
//!   a `const`: a `BlockArgumentNode` means no match.
//! * `sym`/`str` = `SymbolNode`/`StringNode` (interpolated or adjacent
//!   literals are `dsym`/`dstr` in both); the value is `unescaped`. A value
//!   with a newline is a `dstr` in Parser but never a mixin name.
//! * The send's end excludes a literal block (`util::send_range`).
//! * `statement?` needs the Parser parent of the send:
//!   - a send with a literal block has the `block` as parent, and is not its
//!     body: never a statement;
//!   - `nil` (the program's only statement) and `begin` (a `StatementsNode`
//!     with two or more statements anywhere, `ParenthesesNode`,
//!     `EmbeddedStatementsNode`, the `^(...)` of `PinnedExpressionNode`) and
//!     `kwbegin` (a `BeginNode` with `begin`, without rescue or ensure, which
//!     would be the parent instead) are statements;
//!   - the only statement of a class, module, `class << self`, non-endless
//!     def (no `=`), block or lambda body (`BlockNode`/`LambdaNode`, Parser's
//!     `block`/`numblock`/`itblock`) is a statement; a body with `rescue` or
//!     `ensure` is an implicit `BeginNode`, whose `rescue`/`ensure` is the
//!     parent;
//!   - an `if` parent (`IfNode` with a keyword, `elsif`, modifier;
//!     `UnlessNode`): the only statement of a branch or `else` is; a ternary
//!     (`IfNode` without keyword) is not;
//!   - every other parent (`when`, `in`, `while`, `for`, `rescue`, `ensure`,
//!     `case`'s and `begin`'s `else`, arguments, ...) is not.

use super::nodes::Kind;
use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, StatementsNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/SendWithMixinArgument";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SendWithMixinArgument),
    notes: "0 diffs: spec corpus, corpus (own/default config), autocorrect -a/-A \
            (repos, specs), statement? edge cases; no options",
};

const MIXIN_METHODS: &[&[u8]] = &[b"include", b"prepend", b"extend"];
const SEND_METHODS: &[&[u8]] = &[b"send", b"public_send", b"__send__"];

pub struct SendWithMixinArgument;

pub struct Cfg;

impl super::NativeCop for SendWithMixinArgument {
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
        let root = file.parse.node();
        let mut w = Walker {
            src: &file.source.raw,
            source: file.source,
            statements: HashSet::new(),
            offenses: vec![],
        };
        if let Some(program) = root.as_program_node() {
            // A single top-level statement has no parent; several are a `begin`.
            w.single(&program.statements());
        }
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::StatementsNode,
            Kind::ParenthesesNode,
            Kind::EmbeddedStatementsNode,
            Kind::PinnedExpressionNode,
            Kind::BeginNode,
            Kind::ClassNode,
            Kind::ModuleNode,
            Kind::SingletonClassNode,
            Kind::DefNode,
            Kind::BlockNode,
            Kind::LambdaNode,
            Kind::IfNode,
            Kind::UnlessNode,
        ]) {
            w.enter(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s [u8],
    source: &'s crate::source::SourceFile,
    /// Ranges of nodes whose Parser parent makes them a `statement?`.
    statements: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some() || node.as_constant_path_node().is_some()
}

/// `({sym str} $#mixin_method?)`: the value.
fn mixin_method(node: &Node<'_>) -> Option<Vec<u8>> {
    let value = match node.as_symbol_node() {
        Some(s) => s.unescaped().to_vec(),
        None => node.as_string_node()?.unescaped().to_vec(),
    };
    MIXIN_METHODS.contains(&value.as_slice()).then_some(value)
}

impl Walker<'_> {
    fn mark(&mut self, node: &Node<'_>) {
        self.statements.insert(range(node));
    }

    /// Marks a body's only statement (`parent.body.equal?(node)`).
    fn single(&mut self, stmts: &StatementsNode<'_>) {
        let body = stmts.body();
        if body.len() == 1
            && let Some(n) = body.iter().next()
        {
            self.mark(&n);
        }
    }

    fn single_body(&mut self, body: Option<Node<'_>>) {
        if let Some(s) = body.as_ref().and_then(|b| b.as_statements_node()) {
            self.single(&s);
        }
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() || !SEND_METHODS.contains(&call.name().as_slice()) {
            return;
        }
        if !call
            .receiver()
            .is_none_or(|r| r.as_self_node().is_some() || is_const(&r))
        {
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
        if args.len() < 2 || !args[1..].iter().all(is_const) {
            return;
        }
        let Some(method) = mixin_method(&args[0]) else {
            return;
        };
        let Some(selector) = call.message_loc() else {
            return;
        };
        let begin = selector.start() as usize;
        let (_, end) = send_range(call);
        // Node sources as Parser's buffer gives them: CRLF as LF, re-encoded
        // to UTF-8, except that an ASCII-8BIT buffer keeps its bytes.
        let binary = self.source.encoding().is_binary();
        let mut names: Vec<u8> = Vec::new();
        for (i, a) in args[1..].iter().enumerate() {
            if i > 0 {
                names.extend_from_slice(b", ");
            }
            let (b, e) = range(a);
            if binary {
                names.extend_from_slice(&crlf_to_lf(&self.src[b..e]));
            } else {
                names.extend_from_slice(self.source.text(b, e).as_bytes());
            }
        }
        let method_s = String::from_utf8_lossy(&method);
        let names_s = String::from_utf8_lossy(&names);
        let message = format!(
            "Use `{method_s} {names_s}` instead of `{}`.",
            self.source.text(begin, end)
        );
        let statement = call.block().is_none()
            && self.statements.contains(&(
                call.location().start() as usize,
                call.location().end() as usize,
            ));
        let mut replacement = method.clone();
        if statement {
            replacement.push(b' ');
            replacement.extend_from_slice(&names);
        } else {
            replacement.push(b'(');
            replacement.extend_from_slice(&names);
            replacement.push(b')');
        }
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
            message,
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
}

impl Walker<'_> {
    /// What the old walk's `visit_*` did on reaching `node`, before
    /// recursing (a node's marks are made before its descendants are
    /// checked, as the walk reached them in preorder).
    fn enter(&mut self, node: &Node<'_>) {
        match node {
            Node::CallNode { .. } => self.on_send(&node.as_call_node().unwrap()),
            Node::StatementsNode { .. } => {
                self.statements_node(&node.as_statements_node().unwrap())
            }
            Node::ParenthesesNode { .. } => {
                self.parentheses_node(&node.as_parentheses_node().unwrap())
            }
            Node::EmbeddedStatementsNode { .. } => {
                self.embedded_statements_node(&node.as_embedded_statements_node().unwrap())
            }
            Node::PinnedExpressionNode { .. } => {
                self.pinned_expression_node(&node.as_pinned_expression_node().unwrap())
            }
            Node::BeginNode { .. } => self.begin_node(&node.as_begin_node().unwrap()),
            Node::ClassNode { .. } => self.single_body(node.as_class_node().unwrap().body()),
            Node::ModuleNode { .. } => self.single_body(node.as_module_node().unwrap().body()),
            Node::SingletonClassNode { .. } => {
                self.single_body(node.as_singleton_class_node().unwrap().body())
            }
            Node::DefNode { .. } => self.def_node(&node.as_def_node().unwrap()),
            Node::BlockNode { .. } => self.single_body(node.as_block_node().unwrap().body()),
            Node::LambdaNode { .. } => self.single_body(node.as_lambda_node().unwrap().body()),
            Node::IfNode { .. } => self.if_node(&node.as_if_node().unwrap()),
            Node::UnlessNode { .. } => self.unless_node(&node.as_unless_node().unwrap()),
            _ => {}
        }
    }

    fn statements_node(&mut self, node: &ruby_prism::StatementsNode<'_>) {
        // Two or more statements are a Parser `begin`.
        if node.body().len() >= 2 {
            for n in node.body().iter() {
                self.mark(&n);
            }
        }
    }

    fn parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'_>) {
        match node.body() {
            Some(b) if b.as_statements_node().is_some() => self.single_body(Some(b)),
            Some(b) => self.mark(&b),
            None => {}
        }
    }

    fn embedded_statements_node(&mut self, node: &ruby_prism::EmbeddedStatementsNode<'_>) {
        if let Some(s) = node.statements() {
            self.single(&s);
        }
    }

    fn pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'_>) {
        self.mark(&node.expression());
    }

    fn begin_node(&mut self, node: &ruby_prism::BeginNode<'_>) {
        if node.begin_keyword_loc().is_some()
            && node.rescue_clause().is_none()
            && node.ensure_clause().is_none()
            && let Some(s) = node.statements()
        {
            self.single(&s);
        }
    }

    fn def_node(&mut self, node: &ruby_prism::DefNode<'_>) {
        if node.equal_loc().is_none() {
            self.single_body(node.body());
        }
    }

    fn if_node(&mut self, node: &ruby_prism::IfNode<'_>) {
        if node.if_keyword_loc().is_some() {
            if let Some(s) = node.statements() {
                self.single(&s);
            }
            if let Some(s) = node
                .subsequent()
                .and_then(|s| s.as_else_node())
                .and_then(|e| e.statements())
            {
                self.single(&s);
            }
        }
    }

    fn unless_node(&mut self, node: &ruby_prism::UnlessNode<'_>) {
        if let Some(s) = node.statements() {
            self.single(&s);
        }
        if let Some(s) = node.else_clause().and_then(|e| e.statements()) {
            self.single(&s);
        }
    }
}

fn crlf_to_lf(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytes.len());
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
            continue;
        }
        out.push(b);
    }
    out
}
