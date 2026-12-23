//! `Lint/UselessConstantScoping`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `casgn`: it flags the whole
//! node when the last of its left siblings that is a `bare_access_modifier?`
//! (`public`/`protected`/`private`/`module_function` with no receiver and no
//! arguments, in macro scope) is `private`, unless a right sibling
//! `private_constant` call names it (a `sym`/`str`/`dstr` argument's `value`
//! as a symbol) or its value is a class-like constructor (`Class.new`,
//! `Module.new`, `Struct.new`, `Data.define`, with or without a block, on a
//! top-level constant). Parser-vs-Prism mapping:
//!
//! * `casgn` with a value = ConstantWriteNode / ConstantPathWriteNode. The
//!   other `casgn`s (operator-assignment, multiple-assignment, `rescue =>`
//!   and `for` targets) have no `send` left sibling, so never offend.
//! * Siblings. A body of two or more statements is a `begin` (Prism's
//!   StatementsNode), and the statements of `begin ... end` without
//!   `rescue`/`ensure` and of parentheses are the `kwbegin`'s/`begin`'s own
//!   children: the left/right siblings are the statements before/after.
//!   A single-statement body is a child of its owner, whose earlier
//!   children can be a bare `send` only in: `class Foo < private` (the
//!   superclass), `class << private` (the expression), `private do X = 1
//!   end` (the block's call), `if c then private else X = 1 end` (the
//!   `then` branch; for `unless` Parser swaps the branches, so the `else`
//!   branch precedes the `unless` body) and the arguments of a class
//!   constructor call (`Struct.new(private, X = 1)`). An `if` condition is
//!   in macro scope only when a branch equals it structurally (`<%0 _>`
//!   compares with `==`), so `if private then X = 1 else private end`
//!   offends (as does the `unless` with the branches swapped). Anywhere
//!   else the preceding `send` is not in macro scope or not a sibling.
//! * `in_macro_scope?` is tracked down the tree: true at the root and in
//!   the children of `class`/`module`/`sclass` and of a class constructor
//!   call or block; `begin`/`kwbegin`/any block (also lambdas and `super`
//!   blocks)/the branches (not the condition) of an `if` pass their own
//!   value on; every other node gives false. StatementsNode, ElseNode and
//!   ArgumentsNode are transparent (not Parser nodes).
//! * `bare_access_modifier?` = a receiverless CallNode with no arguments and
//!   no block (a call with a literal block is a Parser `block`; `&blk` is
//!   an argument).
//! * `private_constant` arguments: a SymbolNode/StringNode is its
//!   `unescaped`, an InterpolatedStringNode is a `dstr` whose `value` joins
//!   its parts (an interpolation contributes its source). Upstream calls
//!   `to_sym` on every `value`, so a numeric literal (`int`, `float`,
//!   `rational`, `complex`) or an `xstr` (whose `value` is its first child
//!   node, or nil) raises NoMethodError; that error is reproduced, at the
//!   `casgn`.

use super::util::{column, is_class_constructor_send, line0, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/UselessConstantScoping";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessConstantScoping),
    notes: "Spec corpus (8) and real repos, own and default config (454), at 0 diffs; \
            no options, no autocorrect; reproduces the NoMethodError on numeric/xstr \
            `private_constant` arguments and the structural `if` condition quirk.",
};

const MSG: &str = "Useless `private` access modifier for constant scope.";

const ACCESS_MODIFIERS: [&[u8]; 4] = [b"public", b"protected", b"private", b"module_function"];

pub struct UselessConstantScoping;

pub struct Cfg;

impl super::NativeCop for UselessConstantScoping {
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
        // Offenses and errors come only from a `casgn` after a bare
        // `private`: skip the walk when the file has no such pair.
        let nodes = file.nodes();
        if nodes
            .ids_of(super::nodes::Kind::ConstantWriteNode)
            .is_empty()
            && nodes
                .ids_of(super::nodes::Kind::ConstantPathWriteNode)
                .is_empty()
        {
            return vec![];
        }
        if !nodes
            .calls()
            .any(|(_, c)| c.receiver().is_none() && c.name().as_slice() == b"private")
        {
            return vec![];
        }
        let mut w = Walker {
            file,
            offenses: vec![],
            scope: true,
            here: true,
            saved: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
    /// `in_macro_scope?` for a Parser node at the position visited next.
    scope: bool,
    /// `in_macro_scope?` of the node just entered.
    here: bool,
    saved: Vec<(bool, bool)>,
}

/// The bare access modifier's name, when `node` is one in a position whose
/// `in_macro_scope?` is `scope`.
fn bare_access_modifier<'pr>(node: &Node<'pr>, scope: bool) -> Option<Vec<u8>> {
    let call = node.as_call_node()?;
    bare_call(&call, scope, false)
}

/// `bare_access_modifier?` of the Parser `send` of `call`; `with_block`
/// says whether the call may carry a literal block (it is then the `send`
/// inside a `block`).
fn bare_call(call: &CallNode<'_>, scope: bool, with_block: bool) -> Option<Vec<u8>> {
    let block_ok = match call.block() {
        None => true,
        Some(b) => with_block && b.as_block_node().is_some(),
    };
    let name = call.name().as_slice();
    (scope
        && block_ok
        && call.receiver().is_none()
        && call.arguments().is_none()
        && ACCESS_MODIFIERS.contains(&name))
    .then(|| name.to_vec())
}

/// A Parser `casgn` with a value: (name, value, start, end).
fn casgn<'pr>(node: &Node<'pr>) -> Option<(Vec<u8>, Node<'pr>, usize, usize)> {
    let loc = node.location();
    let (b, e) = (loc.start() as usize, loc.end() as usize);
    if let Some(w) = node.as_constant_write_node() {
        return Some((w.name().as_slice().to_vec(), w.value(), b, e));
    }
    if let Some(w) = node.as_constant_path_write_node() {
        let name = w.target().name()?.as_slice().to_vec();
        return Some((name, w.value(), b, e));
    }
    None
}

/// The single statement of a body, when it is a StatementsNode of one.
fn single<'pr>(body: Option<Node<'pr>>) -> Option<Node<'pr>> {
    let s = body?.as_statements_node()?;
    let mut it = s.body().iter();
    let first = it.next()?;
    it.next().is_none().then_some(first)
}

fn single_stmts<'pr>(body: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    single(body.map(|s| s.as_node()))
}

/// What upstream's `constant.value.to_sym if constant.respond_to?(:value)`
/// gives for one `private_constant` argument.
enum Value {
    Name(Vec<u8>),
    Skip,
    /// NoMethodError, with the receiver's description.
    Crash(&'static str),
}

/// `DstrNode#value` of the parts of an interpolated string.
fn dstr_value(src: &[u8], parts: ruby_prism::NodeList<'_>) -> Vec<u8> {
    let mut out = vec![];
    for p in parts.iter() {
        if let Some(s) = p.as_string_node() {
            out.extend_from_slice(s.unescaped());
        } else if let Some(d) = p.as_interpolated_string_node() {
            out.extend(dstr_value(src, d.parts()));
        } else if let Some(v) = p.as_embedded_variable_node() {
            let l = v.variable().location();
            out.extend_from_slice(&src[l.start() as usize..l.end() as usize]);
        } else {
            let l = p.location();
            out.extend_from_slice(&src[l.start() as usize..l.end() as usize]);
        }
    }
    out
}

fn arg_value(src: &[u8], node: &Node<'_>) -> Value {
    if let Some(s) = node.as_symbol_node() {
        return Value::Name(s.unescaped().to_vec());
    }
    if let Some(s) = node.as_string_node() {
        return Value::Name(s.unescaped().to_vec());
    }
    if let Some(d) = node.as_interpolated_string_node() {
        return Value::Name(dstr_value(src, d.parts()));
    }
    if node.as_integer_node().is_some() || node.as_source_line_node().is_some() {
        return Value::Crash("an instance of Integer");
    }
    if node.as_float_node().is_some() {
        return Value::Crash("an instance of Float");
    }
    if node.as_rational_node().is_some() {
        return Value::Crash("an instance of Rational");
    }
    if node.as_imaginary_node().is_some() {
        return Value::Crash("an instance of Complex");
    }
    if let Some(x) = node.as_x_string_node() {
        // `(xstr)` when empty, else `(xstr (str ...) ...)`.
        return Value::Crash(if x.unescaped().is_empty() {
            "nil"
        } else {
            "an instance of RuboCop::AST::StrNode"
        });
    }
    if let Some(x) = node.as_interpolated_x_string_node() {
        let first = x.parts().iter().next();
        return Value::Crash(match first {
            Some(p) if p.as_string_node().is_some() => "an instance of RuboCop::AST::StrNode",
            Some(p)
                if p.as_embedded_variable_node().is_some_and(|v| {
                    let v = v.variable();
                    v.as_instance_variable_read_node().is_some()
                        || v.as_class_variable_read_node().is_some()
                        || v.as_global_variable_read_node().is_some()
                }) =>
            {
                "an instance of RuboCop::AST::VarNode"
            }
            Some(_) => "an instance of RuboCop::AST::Node",
            None => "nil",
        });
    }
    // `__FILE__` is a Parser `str` holding a path, never a constant name.
    Value::Skip
}

/// The Parser arguments of a `(send nil? :private_constant ...)`.
fn private_constant_args<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let call = node.as_call_node()?;
    if call.receiver().is_some() || call.name().as_slice() != b"private_constant" {
        return None;
    }
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    match call.block() {
        Some(b) if b.as_block_node().is_some() => return None,
        Some(b) => args.push(b),
        None => {}
    }
    Some(args)
}

impl Walker<'_, '_> {
    /// `on_casgn` past `after_private_modifier?`, with the `casgn`'s right
    /// siblings.
    fn check(&mut self, node: &Node<'_>, right: &[Node<'_>]) {
        let Some((name, value, b, e)) = casgn(node) else {
            return;
        };
        let src = &self.file.source.raw;
        let mut names = vec![];
        for sib in right {
            for arg in private_constant_args(sib).unwrap_or_default() {
                match arg_value(src, &arg) {
                    Value::Name(n) => names.push(n),
                    Value::Skip => {}
                    Value::Crash(what) => {
                        self.file.cop_error(super::CopError {
                            cop: COP_NAME,
                            line: Some(line0(self.file.source, b) as u64 + 1),
                            column: Some(column(self.file.source, b) as u64),
                            class: "NoMethodError".into(),
                            message: format!("undefined method `to_sym' for {what}"),
                        });
                        return;
                    }
                }
            }
        }
        if names.contains(&name) {
            return;
        }
        if value
            .as_call_node()
            .is_some_and(|c| is_class_constructor_send(&c))
        {
            return;
        }
        if self.offenses.iter().any(|o| o.begin == b && o.end == e) {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            b,
            e,
            None,
        ));
    }

    /// Children of one Parser node (statements, or constructor arguments)
    /// whose `in_macro_scope?` is `scope`.
    fn check_siblings(&mut self, nodes: &[Node<'_>], scope: bool) {
        if !scope {
            return;
        }
        let mut last: Option<Vec<u8>> = None;
        for (i, n) in nodes.iter().enumerate() {
            if let Some(m) = bare_access_modifier(n, scope) {
                last = Some(m);
            } else if last.as_deref() == Some(b"private") {
                self.check(n, &nodes[i + 1..]);
            }
        }
    }

    /// `(if _condition <%0 _>)` compares by structure, so a bare access
    /// modifier as an `if`'s condition is in macro scope when the Parser
    /// `else` branch is the same bare call; it then precedes a
    /// single-statement Parser `then` branch.
    fn check_condition(
        &mut self,
        pred: &Node<'_>,
        then_body: Option<Node<'_>>,
        else_body: Option<Node<'_>>,
        scope: bool,
    ) {
        let Some(m) = bare_access_modifier(pred, scope) else {
            return;
        };
        if else_body.and_then(|e| bare_access_modifier(&e, scope)) == Some(m.clone()) {
            self.check_single(Some(m), then_body);
        }
    }

    /// A single-statement body whose Parser parent's earlier child is
    /// `modifier` (a bare access modifier's name, if it is one).
    fn check_single(&mut self, modifier: Option<Vec<u8>>, body: Option<Node<'_>>) {
        if modifier.as_deref() == Some(b"private")
            && let Some(stmt) = body
        {
            self.check(&stmt, &[]);
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.saved.push((self.scope, self.here));
        self.here = self.scope;
        // Not Parser nodes: their children sit where they do.
        if node.as_statements_node().is_none()
            && node.as_else_node().is_none()
            && node.as_arguments_node().is_none()
        {
            self.scope = false;
        }
    }

    fn visit_branch_node_leave(&mut self) {
        (self.scope, self.here) = self.saved.pop().unwrap_or((false, false));
    }

    fn visit_program_node(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_program_node(self, node);
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let body: Vec<Node<'pr>> = node.body().iter().collect();
        if body.len() >= 2 {
            self.check_siblings(&body, self.scope);
        }
        ruby_prism::visit_statements_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        let modifier = node
            .superclass()
            .and_then(|s| bare_access_modifier(&s, true));
        self.check_single(modifier, single(node.body()));
        self.scope = true;
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_module_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        let modifier = bare_access_modifier(&node.expression(), true);
        self.check_single(modifier, single(node.body()));
        self.scope = true;
        ruby_prism::visit_singleton_class_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let here = self.here;
        let ctor = is_class_constructor_send(node);
        let block = node.block();
        let literal = block.as_ref().and_then(|b| b.as_block_node());
        if ctor {
            let mut args: Vec<Node<'pr>> = node
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            if let Some(b) = node
                .block()
                .filter(|b| b.as_block_argument_node().is_some())
            {
                args.push(b);
            }
            self.check_siblings(&args, true);
        }
        if let Some(lit) = &literal {
            self.check_single(bare_call(node, here, true), single(lit.body()));
        }
        self.scope = ctor;
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit(&a.as_node());
        }
        if let Some(b) = block {
            self.scope = if literal.is_some() {
                here || ctor
            } else {
                ctor
            };
            self.visit(&b);
        }
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        let here = self.here;
        self.scope = false;
        if let Some(p) = node.parameters() {
            self.visit(&p);
        }
        self.scope = here;
        if let Some(b) = node.body() {
            self.visit(&b);
        }
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        let here = self.here;
        self.scope = false;
        if let Some(p) = node.parameters() {
            self.visit(&p);
        }
        self.scope = here;
        if let Some(b) = node.body() {
            self.visit(&b);
        }
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let here = self.here;
        self.scope = false;
        if let Some(a) = node.arguments() {
            self.visit(&a.as_node());
        }
        if let Some(b) = node.block() {
            self.scope = b.as_block_node().is_some() && here;
            self.visit(&b);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        let here = self.here;
        if let Some(b) = node.block() {
            self.scope = here;
            self.visit(&b.as_node());
        }
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        let owns = node.begin_keyword_loc().is_some()
            && node.rescue_clause().is_none()
            && node.ensure_clause().is_none();
        self.scope = owns && self.here;
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'pr>) {
        self.scope = self.here;
        ruby_prism::visit_parentheses_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let here = self.here;
        let else_stmts = node.subsequent().and_then(|s| s.as_else_node());
        if let Some(e) = &else_stmts {
            let modifier =
                single_stmts(node.statements()).and_then(|s| bare_access_modifier(&s, here));
            self.check_single(modifier, single_stmts(e.statements()));
        }
        self.check_condition(
            &node.predicate(),
            single_stmts(node.statements()),
            else_stmts.and_then(|e| single_stmts(e.statements())),
            here,
        );
        self.scope =
            here && super::util::ParserEq::for_file(self.file).condition_is_branch(&node.as_node());
        self.visit(&node.predicate());
        self.scope = here;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit(&s);
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        let here = self.here;
        if let Some(e) = node.else_clause() {
            let modifier =
                single_stmts(e.statements()).and_then(|s| bare_access_modifier(&s, here));
            self.check_single(modifier, single_stmts(node.statements()));
        }
        self.check_condition(
            &node.predicate(),
            node.else_clause()
                .and_then(|e| single_stmts(e.statements())),
            single_stmts(node.statements()),
            here,
        );
        self.scope =
            here && super::util::ParserEq::for_file(self.file).condition_is_branch(&node.as_node());
        self.visit(&node.predicate());
        self.scope = here;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(e) = node.else_clause() {
            self.visit(&e.as_node());
        }
    }
}
