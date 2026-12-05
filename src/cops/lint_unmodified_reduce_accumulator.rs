//! `Lint/UnmodifiedReduceAccumulator`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `reduce`/`inject` `block` or
//! `numblock` (not `itblock`) with a body and at least two arguments, takes
//! the first two argument names as accumulator and element, and collects the
//! block's return values: the body's last expression (the last child when the
//! body is a `begin`) plus the first argument of every `next`/`break`
//! descendant of the body whose nearest `any_block` ancestor is this block.
//! A returned `acc[...]`/`acc[...] = ...` is flagged with `MSG_INDEX`; failing
//! that, unless the element is modified somewhere in the body or some return
//! value uses the accumulator, every return value whose variables are only
//! the element is flagged. No autocorrection, no options.
//!
//! Parser-vs-Prism mapping:
//!
//! * `(block (call _ {:reduce :inject} ...) args ...)` = a CallNode (`.` or
//!   `&.`, any receiver) with a literal BlockNode whose parameters are a
//!   BlockParametersNode or absent; `numblock` = NumberedParametersNode. An
//!   ItParametersNode block (`itblock`) never matches.
//! * `argument_list` (`each_descendant(:argument)`, preorder): the
//!   parameters in source order, flattening `(a, b)` destructuring,
//!   descending into default values (nested block/lambda parameters count),
//!   then block-locals (`shadowarg`). An anonymous `*`/`**`/`&` is an
//!   argument named `nil` (an empty accumulator name in the message);
//!   `|a,|`'s ImplicitRestNode and `**nil` are not arguments. A numblock's
//!   are `_1`..`_N` with N = `maximum`.
//! * The Parser body: a StatementsNode of one statement is that statement;
//!   of two or more (or one parenthesized statement) it is a `begin`, whose
//!   last child is the last statement (`util::parser_begin_children`); a
//!   `do ... rescue/ensure ... end` body (implicit BeginNode) is the
//!   `rescue`/`ensure` node itself, whose range is rebuilt here.
//!   `{ |a, b| () }` returns `nil` as its only return value, on which
//!   upstream raises `NoMethodError` (reproduced as a cop error).
//! * `next`/`break` (NextNode/BreakNode) are searched among the body's
//!   descendants (not the body itself): a block body that is a lone `next x`
//!   only returns `next x`. The search stops at any Parser `block` (a call,
//!   `super` or `zsuper` with a literal block, including its receiver and
//!   arguments, which Parser nests inside the block node) and at lambdas.
//!   `first_argument` unwraps a leading parenthesized `begin`
//!   (`WrappedArguments`): `next(x)` returns `x`, `next()` nothing. The
//!   search follows Parser's preorder, so an `unless` visits its `else`
//!   branch before its `then` branch (`(if cond else then)`), which decides
//!   which `acc[...]` the `MSG_INDEX` offense lands on.
//! * Parser `send` (not `csend`) in "is this node a send" tests = a
//!   CallNode without `&.` and without a literal block (that is a `block`).
//!   In descendant searches every non-`&.` CallNode contributes its `send`,
//!   as do the sends Parser nests in `a[i] op= v` (Index*WriteNode),
//!   `a.b op= v` (Call*WriteNode), multiple-assignment / `for` / `rescue =>`
//!   targets (IndexTargetNode, CallTargetNode) and `-> {}` (Parser's
//!   `(send nil :lambda)`). Arguments include a block-pass (`&blk`).
//! * `lvar`/`ivar`/`cvar`/`gvar` = the *ReadNodes (`$1`/`$&` are
//!   `nth_ref`/`back_ref`, not `gvar`); `lvasgn` & co. = the variable
//!   Write/OperatorWrite/OrWrite/AndWrite/Target nodes, except the
//!   LocalVariableTargetNodes of pattern matching (`match_var`) and of a
//!   named-capture `=~` (MatchWriteNode, Parser's `match_with_lvasgn`).
//!   `casgn` captures its scope: `nil` for `X = v`, a node for `A::X = v` /
//!   `::X = v`; `masgn` (MultiWriteNode) captures its `mlhs`.
//! * `expression_values` + `acceptable_return?`: a return value is flagged
//!   when its captured values (variable names, and nodes for the `casgn`
//!   scope, `masgn` and argument-less sends) include the element's name and
//!   nothing else truthy.
//! * `lvar_used?`'s `(SHORTHAND (lvasgn %1))` arm has one child too few and
//!   never matches, as upstream; `(dstr (begin (lvar %1)))` is a string whose
//!   only part is `#{name}`.

use super::util::{offense, parser_begin_children};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/UnmodifiedReduceAccumulator";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnmodifiedReduceAccumulator),
    notes: "0 diffs: spec corpus (38), 10 real-repo dirs own/default config (2), 46-case edge \
            files (index/attr op-asgn, masgn/for/rescue targets, patterns, named captures, \
            casgn scopes, csend, lambdas, next/break through def/while/blocks/unless, \
            numblocks, destructured/anonymous params, heredocs); no options, no autocorrect",
};

pub struct UnmodifiedReduceAccumulator;

/// Target Ruby >= 2.7: `_1` blocks are `numblock`s; below that `_1`/`_2`
/// are plain method calls and the block has no arguments.
pub struct Cfg {
    numblock: bool,
}

impl super::NativeCop for UnmodifiedReduceAccumulator {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            numblock: config.target_ruby_version() >= 2.7,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            numblock: self.numblock,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    numblock: bool,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(block) = node.block().and_then(|b| b.as_block_node()) {
            let name = node.name();
            let name = name.as_slice();
            if name == b"reduce" || name == b"inject" {
                self.on_block(node, &block, name);
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}

/// A return value: a node (with its Parser range) or the `nil` child of an
/// empty `()` body.
struct Ret<'pr> {
    node: Option<Node<'pr>>,
    begin: usize,
    end: usize,
}

impl<'pr> Ret<'pr> {
    fn of(node: Node<'pr>) -> Self {
        let loc = node.location();
        Ret {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            node: Some(node),
        }
    }
}

type Name<'pr> = Option<&'pr [u8]>;

impl Walker<'_, '_> {
    fn on_block<'pr>(&mut self, call: &CallNode<'pr>, block: &BlockNode<'pr>, method: &[u8]) {
        let Some(body) = block.body() else {
            return;
        };
        let args: Vec<Name<'pr>> = match block.parameters() {
            None => vec![],
            Some(p) => {
                if let Some(n) = p.as_numbered_parameters_node() {
                    if !self.numblock {
                        return;
                    }
                    (1..=n.maximum()).map(numbered_name).collect()
                } else if p.as_it_parameters_node().is_some() {
                    return;
                } else {
                    let mut c = ArgCollector { out: vec![] };
                    c.visit(&p);
                    c.out
                }
            }
        };
        if args.len() < 2 {
            return;
        }
        let acc = args[0];
        let el = args[1];

        let rets = return_values(&body);
        let accum = acc.map(|a| String::from_utf8_lossy(a).into_owned());
        let method = String::from_utf8_lossy(method);

        if let Some(r) = rets.iter().find(|r| {
            r.node
                .as_ref()
                .is_some_and(|n| returned_accumulator_index(n, acc, el))
        }) {
            let msg = format!("Do not return an element of the accumulator in `{method}`.");
            self.add(r.begin, r.end, msg);
            return;
        }
        let modified = element_modified(&body, el);
        let returns_acc = rets
            .iter()
            .any(|r| r.node.as_ref().is_some_and(|n| lvar_used(n, acc)));
        if modified || returns_acc {
            return;
        }
        for r in &rets {
            let Some(node) = &r.node else {
                // `expression_values(nil)`: upstream's `on_block` raises.
                let (line, column) = self
                    .file
                    .source
                    .line_index()
                    .line_col(call.location().start() as usize);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "NoMethodError".into(),
                    message: "undefined method `each_node' for nil".into(),
                });
                return;
            };
            if !acceptable_return(node, el) {
                let msg = format!(
                    "Ensure the accumulator `{}` will be modified by `{method}`.",
                    accum.as_deref().unwrap_or("")
                );
                self.add(r.begin, r.end, msg);
            }
        }
    }

    fn add(&mut self, begin: usize, end: usize, message: String) {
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
            None,
        ));
    }
}

fn numbered_name(i: u8) -> Name<'static> {
    const NAMES: [&[u8]; 9] = [
        b"_1", b"_2", b"_3", b"_4", b"_5", b"_6", b"_7", b"_8", b"_9",
    ];
    NAMES.get(usize::from(i) - 1).copied()
}

/// `argument_list` of a block's parameters, in Parser's preorder.
struct ArgCollector<'pr> {
    out: Vec<Name<'pr>>,
}

impl<'pr> Visit<'pr> for ArgCollector<'pr> {
    fn visit_required_parameter_node(&mut self, node: &ruby_prism::RequiredParameterNode<'pr>) {
        self.out.push(Some(node.name().as_slice()));
    }
    fn visit_optional_parameter_node(&mut self, node: &ruby_prism::OptionalParameterNode<'pr>) {
        self.out.push(Some(node.name().as_slice()));
        ruby_prism::visit_optional_parameter_node(self, node);
    }
    fn visit_rest_parameter_node(&mut self, node: &ruby_prism::RestParameterNode<'pr>) {
        self.out.push(node.name().map(|n| n.as_slice()));
    }
    fn visit_required_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::RequiredKeywordParameterNode<'pr>,
    ) {
        self.out.push(Some(node.name().as_slice()));
    }
    fn visit_optional_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.out.push(Some(node.name().as_slice()));
        ruby_prism::visit_optional_keyword_parameter_node(self, node);
    }
    fn visit_keyword_rest_parameter_node(
        &mut self,
        node: &ruby_prism::KeywordRestParameterNode<'pr>,
    ) {
        self.out.push(node.name().map(|n| n.as_slice()));
    }
    fn visit_block_parameter_node(&mut self, node: &ruby_prism::BlockParameterNode<'pr>) {
        self.out.push(node.name().map(|n| n.as_slice()));
    }
    fn visit_block_local_variable_node(&mut self, node: &ruby_prism::BlockLocalVariableNode<'pr>) {
        self.out.push(Some(node.name().as_slice()));
    }
    fn visit_forwarding_parameter_node(
        &mut self,
        _node: &ruby_prism::ForwardingParameterNode<'pr>,
    ) {
        self.out.push(None);
    }
    fn visit_multi_target_node(&mut self, node: &ruby_prism::MultiTargetNode<'pr>) {
        for n in &node.lefts() {
            self.visit(&n);
        }
        if let Some(rest) = node.rest() {
            // `(a, *)`: an anonymous `restarg`.
            match rest.as_splat_node() {
                Some(s) if s.expression().is_none() => self.out.push(None),
                _ => self.visit(&rest),
            }
        }
        for n in &node.rights() {
            self.visit(&n);
        }
    }
}

/// `return_values(block.body)`.
fn return_values<'pr>(body: &Node<'pr>) -> Vec<Ret<'pr>> {
    let mut rets = vec![];
    let mut jumps = JumpCollector { out: vec![] };
    if let Some(begin) = body.as_begin_node() {
        let (b, e) = rescue_range(&begin);
        rets.push(Ret {
            node: Some(begin.as_node()),
            begin: b,
            end: e,
        });
        ruby_prism::visit_begin_node(&mut jumps, &begin);
    } else if let Some(children) = parser_begin_children(body) {
        // A `begin` body: every statement searched, and its last child.
        let stmts = body.as_statements_node().unwrap().body();
        if stmts.len() >= 2 {
            for s in &stmts {
                jumps.visit(&s);
            }
        } else {
            for s in &children {
                jumps.visit(s);
            }
        }
        match children.into_iter().last() {
            Some(last) => rets.push(Ret::of(last)),
            None => {
                let loc = body.location();
                rets.push(Ret {
                    node: None,
                    begin: loc.start() as usize,
                    end: loc.start() as usize,
                });
            }
        }
    } else if let Some(stmt) = body
        .as_statements_node()
        .and_then(|s| s.body().iter().next())
    {
        // One statement is the body itself: only its descendants are searched.
        jumps.visit_children(&stmt);
        rets.push(Ret::of(stmt));
    }
    for arg in jumps.out {
        rets.push(Ret::of(arg));
    }
    rets
}

/// Parser's range of the `rescue`/`ensure` node a `do ... end` body with
/// `rescue`/`ensure` clauses becomes.
fn rescue_range(begin: &ruby_prism::BeginNode<'_>) -> (usize, usize) {
    let start = if let Some(s) = begin.statements() {
        s.location().start() as usize
    } else if let Some(r) = begin.rescue_clause() {
        r.keyword_loc().start() as usize
    } else if let Some(e) = begin.ensure_clause() {
        e.ensure_keyword_loc().start() as usize
    } else {
        begin.location().start() as usize
    };
    let end = if let Some(e) = begin.ensure_clause() {
        match e.statements() {
            Some(s) => s.location().end() as usize,
            None => e.ensure_keyword_loc().end() as usize,
        }
    } else if let Some(e) = begin.else_clause() {
        match e.statements() {
            Some(s) => s.location().end() as usize,
            None => e.else_keyword_loc().end() as usize,
        }
    } else if let Some(mut r) = begin.rescue_clause() {
        while let Some(next) = r.subsequent() {
            r = next;
        }
        match r.statements() {
            Some(s) => s.location().end() as usize,
            None => {
                let mut end = r.keyword_loc().end() as usize;
                for e in &r.exceptions() {
                    end = end.max(e.location().end() as usize);
                }
                if let Some(rf) = r.reference() {
                    end = end.max(rf.location().end() as usize);
                }
                end
            }
        }
    } else {
        begin.location().end() as usize
    };
    (start, end)
}

/// The `first_argument` of every `next`/`break` whose nearest Parser
/// `any_block` ancestor is the reduce block.
struct JumpCollector<'pr> {
    out: Vec<Node<'pr>>,
}

impl<'pr> JumpCollector<'pr> {
    /// Searches the node's descendants, not the node itself: only a
    /// `next`/`break` would differ (a block or lambda stops the search
    /// either way).
    fn visit_children(&mut self, node: &Node<'pr>) {
        if let Some(n) = node.as_next_node() {
            ruby_prism::visit_next_node(self, &n);
        } else if let Some(n) = node.as_break_node() {
            ruby_prism::visit_break_node(self, &n);
        } else {
            self.visit(node);
        }
    }

    fn jump(&mut self, args: Option<ruby_prism::ArgumentsNode<'pr>>) {
        let Some(first) = args.and_then(|a| a.arguments().iter().next()) else {
            return;
        };
        if let Some(p) = first.as_parentheses_node() {
            // `WrappedArguments`: a leading `begin` gives its children.
            let inner = match p.body() {
                None => None,
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().next(),
                    None => Some(b),
                },
            };
            if let Some(n) = inner {
                self.out.push(n);
            }
        } else {
            self.out.push(first);
        }
    }
}

impl<'pr> Visit<'pr> for JumpCollector<'pr> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }
    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        ruby_prism::visit_super_node(self, node);
    }
    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if node.block().is_some() {
            return;
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }
    fn visit_lambda_node(&mut self, _node: &ruby_prism::LambdaNode<'pr>) {}
    fn visit_block_node(&mut self, _node: &BlockNode<'pr>) {}
    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        // Parser's `(if cond else_body then_body)`: the `else` branch comes
        // first in its preorder, which decides `detect`'s pick.
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
    fn visit_next_node(&mut self, node: &ruby_prism::NextNode<'pr>) {
        self.jump(node.arguments());
        ruby_prism::visit_next_node(self, node);
    }
    fn visit_break_node(&mut self, node: &ruby_prism::BreakNode<'pr>) {
        self.jump(node.arguments());
        ruby_prism::visit_break_node(self, node);
    }
}

fn lvar_name<'pr>(node: &Node<'pr>) -> Option<&'pr [u8]> {
    node.as_local_variable_read_node()
        .map(|n| n.name().as_slice())
}

fn is_lvar(node: &Node<'_>, name: Name<'_>) -> bool {
    name.is_some_and(|name| lvar_name(node) == Some(name))
}

/// The node is a Parser `send` (not `csend`, not a `block`).
fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    node.as_call_node().filter(|c| {
        !c.is_safe_navigation() && !c.block().is_some_and(|b| b.as_block_node().is_some())
    })
}

/// A call's Parser arguments (a block-pass included).
fn call_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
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

fn index_args<'pr>(
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<ruby_prism::BlockArgumentNode<'pr>>,
) -> Vec<Node<'pr>> {
    let mut out: Vec<Node<'pr>> = args
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = block {
        out.push(b.as_node());
    }
    out
}

/// `accumulator_index?(val, acc)` and the `detect` condition around it.
fn returned_accumulator_index(val: &Node<'_>, acc: Name<'_>, el: Name<'_>) -> bool {
    let Some(call) = as_send(val) else {
        return false;
    };
    if !call.receiver().is_some_and(|r| is_lvar(&r, acc)) {
        return false;
    }
    match call.name().as_slice() {
        b"[]=" => true,
        b"[]" => call_args(&call).iter().all(|a| !lvar_used(a, el)),
        _ => false,
    }
}

/// `lvar_used?(node, name)`.
fn lvar_used(node: &Node<'_>, name: Name<'_>) -> bool {
    let Some(name) = name else {
        return false;
    };
    if lvar_name(node) == Some(name) {
        return true;
    }
    if let Some(w) = node.as_local_variable_write_node() {
        return w.name().as_slice() == name;
    }
    if let Some(c) = as_send(node) {
        return c.name().as_slice() == b"<<"
            && c.receiver().is_some_and(|r| lvar_name(&r) == Some(name));
    }
    if let Some(s) = node.as_interpolated_string_node() {
        let parts = s.parts();
        if parts.len() != 1 {
            return false;
        }
        let Some(e) = parts
            .iter()
            .next()
            .and_then(|p| p.as_embedded_statements_node())
        else {
            return false;
        };
        let Some(stmts) = e.statements() else {
            return false;
        };
        let body = stmts.body();
        return body.len() == 1
            && body
                .iter()
                .next()
                .is_some_and(|n| lvar_name(&n) == Some(name));
    }
    false
}

/// Whether `` `(lvar name) `` matches: the node or a descendant reads `name`.
fn contains_lvar(node: &Node<'_>, name: &[u8]) -> bool {
    struct Finder<'n> {
        name: &'n [u8],
        found: bool,
    }
    impl<'pr> Visit<'pr> for Finder<'_> {
        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            if lvar_name(&node) == Some(self.name) {
                self.found = true;
            }
        }
    }
    let mut f = Finder { name, found: false };
    f.visit(node);
    f.found
}

/// `{ivar gvar cvar lvar send}`.
fn var_or_send(node: &Node<'_>) -> bool {
    node.as_instance_variable_read_node().is_some()
        || node.as_global_variable_read_node().is_some()
        || node.as_class_variable_read_node().is_some()
        || node.as_local_variable_read_node().is_some()
        || as_send(node).is_some()
}

/// `element_modified?(body, el)` (a search: the body and its descendants).
fn element_modified(body: &Node<'_>, el: Name<'_>) -> bool {
    let Some(el) = el else {
        return false;
    };
    struct Search<'n> {
        el: &'n [u8],
        found: bool,
    }
    impl Search<'_> {
        /// `(send (lvar el) _ <{ivar gvar cvar lvar send} ...>)`.
        fn receiver_arm(&mut self, recv: Option<Node<'_>>, args: &[Node<'_>]) {
            if recv.is_some_and(|r| lvar_name(&r) == Some(self.el)) && args.iter().any(var_or_send)
            {
                self.found = true;
            }
        }
    }
    impl<'pr> Visit<'pr> for Search<'_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            if self.found {
                return;
            }
            if let Some(c) = node.as_call_node() {
                if c.is_safe_navigation() {
                    return;
                }
                let args = call_args(&c);
                let name = c.name();
                let name = name.as_slice();
                // `(send _ !{:[] :[]=} <`(lvar el) `_ ...>)`.
                if name != b"[]"
                    && name != b"[]="
                    && args.len() >= 2
                    && args.iter().any(|a| contains_lvar(a, self.el))
                {
                    self.found = true;
                    return;
                }
                self.receiver_arm(c.receiver(), &args);
            } else if let Some(w) = node.as_index_operator_write_node() {
                if !w.is_safe_navigation() {
                    self.receiver_arm(w.receiver(), &index_args(w.arguments(), w.block()));
                }
            } else if let Some(w) = node.as_index_or_write_node() {
                if !w.is_safe_navigation() {
                    self.receiver_arm(w.receiver(), &index_args(w.arguments(), w.block()));
                }
            } else if let Some(w) = node.as_index_and_write_node() {
                if !w.is_safe_navigation() {
                    self.receiver_arm(w.receiver(), &index_args(w.arguments(), w.block()));
                }
            } else if let Some(w) = node.as_index_target_node() {
                if !w.is_safe_navigation() {
                    self.receiver_arm(Some(w.receiver()), &index_args(w.arguments(), w.block()));
                }
            } else if let Some(w) = node.as_local_variable_write_node() {
                self.found |= w.name().as_slice() == self.el;
            } else if let Some(w) = node.as_local_variable_operator_write_node() {
                self.found |= w.name().as_slice() == self.el;
            } else if let Some(w) = node.as_local_variable_or_write_node() {
                self.found |= w.name().as_slice() == self.el;
            } else if let Some(w) = node.as_local_variable_and_write_node() {
                self.found |= w.name().as_slice() == self.el;
            }
        }
    }
    let mut s = Search { el, found: false };
    s.visit(body);
    s.found
}

/// `acceptable_return?(val, el)`: the values `expression_values` captures
/// are none, or include something other than the element.
fn acceptable_return(val: &Node<'_>, el: Name<'_>) -> bool {
    struct Values<'n> {
        el: Name<'n>,
        has_el: bool,
        has_other: bool,
        in_pattern: bool,
    }
    impl Values<'_> {
        fn name(&mut self, name: &[u8]) {
            if self.el == Some(name) {
                self.has_el = true;
            } else {
                self.has_other = true;
            }
        }
        fn classify(&mut self, node: &Node<'_>) {
            macro_rules! names {
                ($($as:ident),*) => {
                    $(if let Some(n) = node.$as() {
                        return self.name(n.name().as_slice());
                    })*
                };
            }
            names!(
                as_local_variable_read_node,
                as_instance_variable_read_node,
                as_class_variable_read_node,
                as_global_variable_read_node,
                as_local_variable_write_node,
                as_local_variable_operator_write_node,
                as_local_variable_or_write_node,
                as_local_variable_and_write_node,
                as_instance_variable_write_node,
                as_instance_variable_operator_write_node,
                as_instance_variable_or_write_node,
                as_instance_variable_and_write_node,
                as_instance_variable_target_node,
                as_class_variable_write_node,
                as_class_variable_operator_write_node,
                as_class_variable_or_write_node,
                as_class_variable_and_write_node,
                as_class_variable_target_node,
                as_global_variable_write_node,
                as_global_variable_operator_write_node,
                as_global_variable_or_write_node,
                as_global_variable_and_write_node,
                as_global_variable_target_node
            );
            if let Some(n) = node.as_local_variable_target_node() {
                if !self.in_pattern {
                    self.name(n.name().as_slice());
                }
                return;
            }
            if node.as_it_local_variable_read_node().is_some() {
                return self.name(b"it");
            }
            let other = if let Some(c) = node.as_call_node() {
                // `$(send _ _)`: a send without arguments.
                !c.is_safe_navigation()
                    && c.arguments().is_none()
                    && !c
                        .block()
                        .is_some_and(|b| b.as_block_argument_node().is_some())
            } else if let Some(w) = node.as_call_operator_write_node() {
                !w.is_safe_navigation()
            } else if let Some(w) = node.as_call_or_write_node() {
                !w.is_safe_navigation()
            } else if let Some(w) = node.as_call_and_write_node() {
                !w.is_safe_navigation()
            } else if let Some(w) = node.as_call_target_node() {
                !w.is_safe_navigation()
            } else if let Some(w) = node.as_index_operator_write_node() {
                !w.is_safe_navigation() && w.arguments().is_none() && w.block().is_none()
            } else if let Some(w) = node.as_index_or_write_node() {
                !w.is_safe_navigation() && w.arguments().is_none() && w.block().is_none()
            } else if let Some(w) = node.as_index_and_write_node() {
                !w.is_safe_navigation() && w.arguments().is_none() && w.block().is_none()
            } else if let Some(w) = node.as_index_target_node() {
                !w.is_safe_navigation() && w.arguments().is_none() && w.block().is_none()
            } else {
                // `(send nil :lambda)`, a `casgn` scope node, `masgn`'s `mlhs`.
                node.as_lambda_node().is_some()
                    || node.as_multi_write_node().is_some()
                    || node.as_constant_path_write_node().is_some()
                    || node.as_constant_path_operator_write_node().is_some()
                    || node.as_constant_path_or_write_node().is_some()
                    || node.as_constant_path_and_write_node().is_some()
                    || node.as_constant_path_target_node().is_some()
            };
            if other {
                self.has_other = true;
            }
        }
        fn pattern<'pr>(&mut self, pattern: &Node<'pr>)
        where
            Self: Visit<'pr>,
        {
            let saved = self.in_pattern;
            self.in_pattern = true;
            self.visit(pattern);
            self.in_pattern = saved;
        }
    }
    impl<'pr> Visit<'pr> for Values<'_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.classify(&node);
        }
        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            self.classify(&node);
        }
        fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
            // `match_with_lvasgn`: no `lvasgn` children, and not a `send`.
            ruby_prism::visit_call_node(self, &node.call());
        }
        fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
            self.pattern(&node.pattern());
            if let Some(s) = node.statements() {
                self.visit_statements_node(&s);
            }
        }
        fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
            self.visit(&node.value());
            self.pattern(&node.pattern());
        }
        fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
            self.visit(&node.value());
            self.pattern(&node.pattern());
        }
        fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
            let saved = self.in_pattern;
            self.in_pattern = false;
            ruby_prism::visit_pinned_expression_node(self, node);
            self.in_pattern = saved;
        }
    }
    let mut v = Values {
        el,
        has_el: false,
        has_other: false,
        in_pattern: false,
    };
    v.visit(val);
    !v.has_el || v.has_other
}
