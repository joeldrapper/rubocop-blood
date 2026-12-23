//! `Lint/UselessAccessModifier`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs several overlapping procedures over
//! Parser's AST; one walk here reproduces their union:
//!
//! * `on_class`/`on_module`/`on_sclass`, and `on_block` for `class_eval`-like
//!   blocks (`eval_call?`) and, with `ActiveSupportExtensionsEnabled`,
//!   `included` blocks, run `check_node(body)` ("body mode"): a
//!   multi-statement body (`begin`) is scanned as a scope, a lone bare
//!   modifier is an offense, anything else is ignored.
//! * The scan (`check_scope` → `check_child_nodes`) recurses through every
//!   Parser child, except that it stops at access modifiers, method
//!   definitions (`def`, `attr_*`, `define_method`, `MethodCreatingMethods`),
//!   `defs` and (Block-kind) `included` blocks, and starts a fresh scan
//!   ("full mode": the scope node's own children) at classes, modules,
//!   `class << self` and `eval_call?` nodes. A full scan of a scope finds
//!   everything its body-mode run finds, so a scope reached by an enclosing
//!   scan gets the full scan only, and one that is not gets body mode.
//! * `on_begin` on the root `begin` reports every top-level access modifier.
//!
//! The walk keeps the scan state (`Frame`) of the scope it is in, or none
//! where no scan reaches; every node is still visited once, so nested
//! scopes get their callbacks. Parser's `in_macro_scope?` (needed by
//! `bare_access_modifier?`) is tracked alongside: whether the children of
//! the node being visited are in macro scope.
//!
//! A numbered-parameter or `it` `included` block (a Parser `numblock`/
//! `itblock`: Prism's numbered/`it` parameters, from target Ruby 2.7/3.4 on;
//! below, a plain `block`) reached by a scan is both
//! scanned in place and checked in body mode, as upstream (its body is
//! walked twice; duplicate offense ranges are dropped, as `add_offense` does).

use super::util::{
    BlockKind, block_kind, has_parser_args, is_bare_access_modifier_declaration,
    is_class_constructor_send, is_const, literal_block, offense, parser_begin_children, send_range,
    whole_lines_removal,
};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockNode, CallNode, ClassNode, DefNode, IfNode, ModuleNode, Node, SingletonClassNode,
    UnlessNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/UselessAccessModifier";

const ATTRS: &[&[u8]] = &[b"attr", b"attr_reader", b"attr_writer", b"attr_accessor"];

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessAccessModifier),
    notes: "0 diffs: spec corpus, corpus (own/default config), \
            ContextCreatingMethods/MethodCreatingMethods (incl. `included`, \
            ActiveSupportExtensionsEnabled), numblock/itblock `included` by \
            target Ruby; -a/-A difftest (repos and specs)",
};

pub struct UselessAccessModifier;

pub struct Cfg {
    active_support: bool,
    context_creating: Vec<Vec<u8>>,
    method_creating: Vec<Vec<u8>>,
    /// Target Ruby >= 2.7: Parser builds `numblock`s.
    numblock: bool,
    /// Target Ruby >= 3.4: Parser builds `itblock`s.
    itblock: bool,
}

fn method_list(cop_config: &CopConfig, key: &str) -> Result<Vec<Vec<u8>>, String> {
    match cop_config.get(key) {
        None | Some(Value::Nil) => {
            if cop_config.get(key).is_some() {
                // `fetch` returns the nil; `nil.any?` raises upstream.
                return Err(format!("{key} is nil"));
            }
            Ok(vec![])
        }
        Some(Value::Array(items)) => Ok(items
            .iter()
            .map(|v| v.to_s().into_bytes())
            // Upstream skips `included` in both lists.
            .filter(|m| m != b"included")
            .collect()),
        Some(v) => Err(format!("{key} is not a list: {}", v.to_s())),
    }
}

impl super::NativeCop for UselessAccessModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
            active_support: config
                .all_cops("ActiveSupportExtensionsEnabled")
                .is_some_and(Value::truthy),
            context_creating: method_list(cop_config, "ContextCreatingMethods")?,
            method_creating: method_list(cop_config, "MethodCreatingMethods")?,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            eq: super::util::ParserEq::for_file(file),
            src: &file.source.raw,
            cfg: self,
            child_macro: true,
            macro_stack: vec![],
            frame: None,
            offenses: vec![],
            seen: HashSet::new(),
            done: HashSet::new(),
        };
        let root = file.parse.node();
        w.top_level(&root);
        w.visit(&root);
        w.offenses
    }
}

/// The state of one `check_child_nodes` scan.
struct Frame {
    /// `cur_vis` (`nil` after `private_class_method` with arguments).
    cur_vis: Option<Vec<u8>>,
    /// `unused`: the last modifier no method definition followed yet.
    unused: Option<(usize, usize)>,
}

impl Frame {
    fn new() -> Frame {
        Frame {
            cur_vis: Some(b"public".to_vec()),
            unused: None,
        }
    }
}

struct Walker<'a> {
    /// Parser node equality, for conditions ([`super::util::ParserEq::condition_is_branch`]).
    eq: super::util::ParserEq<'a>,
    src: &'a [u8],
    cfg: &'a Cfg,
    /// Whether the Parser children of the node being visited are in macro
    /// scope (`in_macro_scope?`).
    child_macro: bool,
    /// `child_macro` of the enclosing nodes; the top is the visited node's
    /// own macro scope.
    macro_stack: Vec<bool>,
    frame: Option<Frame>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
    /// The fresh checks already run: `(kind, begin, end, macro scope)`.
    /// A fresh check (a new scan, a body-mode check, a walk outside any
    /// scan) does not depend on the enclosing scan's state, so running it
    /// again only finds offenses `seen` drops. Without this, nested `it`/
    /// numbered `included` blocks (each scanned in place and checked in body
    /// mode) would be walked an exponential number of times.
    done: HashSet<(Check, usize, usize, bool)>,
}

/// The kinds of fresh check memoized in `Walker::done`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Check {
    ScopeScan,
    ScopeBody,
    CtorScan,
    EvalScan,
    BlockBody,
    Body,
    Def,
}

impl<'a> Walker<'a> {
    /// Whether the fresh check `kind` of `node` in macro scope `in_macro`
    /// has not run yet (and records it as run).
    fn first(&mut self, kind: Check, node: &Node<'_>, in_macro: bool) -> bool {
        let loc = node.location();
        self.done
            .insert((kind, loc.start() as usize, loc.end() as usize, in_macro))
    }

    fn add(&mut self, (begin, end): (usize, usize), current: &[u8]) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        let msg = format!(
            "Useless `{}` access modifier.",
            String::from_utf8_lossy(current)
        );
        let edit = whole_lines_removal(self.src, begin, end);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            msg,
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    /// The macro scope of the node being visited.
    fn self_macro(&self) -> bool {
        self.macro_stack.last().copied().unwrap_or(true)
    }

    /// `bare_access_modifier?` for a call with no literal block.
    fn is_bare(call: &CallNode<'_>, in_macro: bool) -> bool {
        in_macro && is_bare_access_modifier_declaration(call)
    }

    /// `on_begin` for the root `begin`.
    fn top_level(&mut self, root: &Node<'_>) {
        let Some(program) = root.as_program_node() else {
            return;
        };
        let Some(children) = parser_begin_children(&program.statements().as_node()) else {
            return;
        };
        for child in children {
            let Some(call) = child.as_call_node() else {
                continue;
            };
            if call.is_safe_navigation() || literal_block(&call).is_some() {
                continue;
            }
            let name = call.name().as_slice();
            if Self::is_bare(&call, true)
                || (name == b"private_class_method" && !has_parser_args(&call))
            {
                self.add(send_range(&call), name);
            }
        }
    }

    /// Runs `f` as a full scan of a new scope (`check_scope`).
    fn full_scope(&mut self, f: impl FnOnce(&mut Self)) {
        let saved = self.frame.replace(Frame::new());
        f(self);
        self.finish_frame(saved);
    }

    fn finish_frame(&mut self, saved: Option<Frame>) {
        let frame = std::mem::replace(&mut self.frame, saved);
        if let Some(Frame {
            cur_vis: Some(cur),
            unused: Some(range),
        }) = frame
        {
            self.add(range, &cur);
        }
    }

    /// Runs `f` outside any scan.
    fn unscanned(&mut self, f: impl FnOnce(&mut Self)) {
        let saved = self.frame.take();
        f(self);
        self.frame = saved;
    }

    /// Visits `node` with `child_macro` as its macro scope.
    fn visit_in(&mut self, node: &Node<'_>, child_macro: bool) {
        let saved = std::mem::replace(&mut self.child_macro, child_macro);
        self.visit(node);
        self.child_macro = saved;
    }

    /// `check_node(body)`: body mode for a scope whose body's statements
    /// are in macro scope `body_macro`.
    fn body_mode(&mut self, body: Option<Node<'_>>, body_macro: bool) {
        let Some(body) = body else {
            return;
        };
        if !self.first(Check::Body, &body, body_macro) {
            return;
        }
        let saved = self.frame.take();
        match body.as_statements_node() {
            // A multi-statement body, or a lone parenthesized one.
            Some(_) if parser_begin_children(&body).is_some() => {
                self.frame = Some(Frame::new());
                self.visit_in(&body, body_macro);
                let inner = self.frame.take();
                self.frame = inner;
                self.finish_frame(None);
            }
            Some(s) => {
                if let Some(call) = s.body().iter().next().and_then(|n| n.as_call_node())
                    && literal_block(&call).is_none()
                    && Self::is_bare(&call, body_macro)
                {
                    self.add(send_range(&call), call.name().as_slice());
                }
                self.visit_in(&body, body_macro);
            }
            None => self.visit_in(&body, body_macro),
        }
        self.frame = saved;
    }

    /// A class-like node: `heads` (name, superclass, `class << expr`) and
    /// its body.
    fn scope_node(&mut self, node: &Node<'_>, heads: &[Node<'_>], body: Option<Node<'_>>) {
        if self.frame.is_some() {
            if !self.first(Check::ScopeScan, node, true) {
                return;
            }
            self.full_scope(|w| {
                for h in heads {
                    w.visit_in(h, true);
                }
                if let Some(b) = &body {
                    w.visit_in(b, true);
                }
            });
        } else if self.first(Check::ScopeBody, node, true) {
            for h in heads {
                self.visit_in(h, true);
            }
            self.body_mode(body, true);
        }
    }

    /// A call without a literal block (Parser `send`/`csend`).
    fn on_send(&mut self, call: &CallNode<'_>, in_macro: bool) {
        if self.frame.is_none() {
            self.send_children(call);
            return;
        }
        let name = call.name().as_slice();
        let send = !call.is_safe_navigation();
        if Self::is_bare(call, in_macro) {
            self.new_visibility(send_range(call), name);
            self.unscanned(|w| w.send_children(call));
        } else if send && name == b"private_class_method" {
            if has_parser_args(call) {
                // `check_send_node` returns nil: both become nil.
                let f = self.frame.as_mut().unwrap();
                f.cur_vis = None;
                f.unused = None;
            } else {
                self.add(send_range(call), name);
            }
            self.unscanned(|w| w.send_children(call));
        } else if send && call.receiver().is_none() && self.is_method_creating(name) {
            self.frame.as_mut().unwrap().unused = None;
            self.unscanned(|w| w.send_children(call));
        } else if is_class_constructor_send(call) {
            if !self.first(Check::CtorScan, &call.as_node(), in_macro) {
                return;
            }
            self.full_scope(|w| w.send_children(call));
        } else {
            self.send_children(call);
        }
    }

    /// `static_method_definition?`/`dynamic_method_definition?`/
    /// `any_method_definition?` for a receiverless `send`.
    fn is_method_creating(&self, name: &[u8]) -> bool {
        ATTRS.contains(&name)
            || name == b"define_method"
            || self.cfg.method_creating.iter().any(|m| m == name)
    }

    /// `check_new_visibility`.
    fn new_visibility(&mut self, range: (usize, usize), new_vis: &[u8]) {
        let f = self.frame.as_mut().unwrap();
        if f.cur_vis.as_deref() == Some(new_vis) {
            self.add(range, new_vis);
            return;
        }
        let prev = f.unused.replace(range);
        let cur = f.cur_vis.replace(new_vis.to_vec());
        if let (Some(prev), Some(cur)) = (prev, cur) {
            self.add(prev, &cur);
        }
    }

    /// The Parser children of a `send`: receiver, arguments, block-pass.
    fn send_children(&mut self, call: &CallNode<'_>) {
        let m = is_class_constructor_send(call);
        if let Some(r) = call.receiver() {
            self.visit_in(&r, m);
        }
        if let Some(a) = call.arguments() {
            let saved = std::mem::replace(&mut self.child_macro, m);
            self.visit_arguments_node(&a);
            self.child_macro = saved;
        }
        if let Some(b) = call.block()
            && b.as_block_argument_node().is_some()
        {
            self.visit_in(&b, m);
        }
    }

    /// A call with a literal block (Parser `block`/`numblock`/`itblock`).
    fn on_block(&mut self, call: &CallNode<'_>, block: &BlockNode<'_>, in_macro: bool) {
        let name = call.name().as_slice();
        let send = !call.is_safe_navigation();
        let ctor = is_class_constructor_send(call);
        let eval =
            (send && (name == b"class_eval" || name == b"instance_eval") && !has_parser_args(call))
                || ctor
                || (send
                    && call.receiver().is_none_or(|r| is_const(&r))
                    && self.cfg.context_creating.iter().any(|m| m == name));
        let included = self.cfg.active_support && name == b"included";
        let child_macro = in_macro || ctor;
        if self.frame.is_some() {
            if included && self.is_plain_block(block) {
                self.block_body_mode(call, block, child_macro);
            } else if included {
                // A numbered-parameter or `it` `included` block is scanned in
                // place and, through `on_numblock`/`on_itblock`, also checked
                // in body mode; offenses at the same range are reported once.
                self.block_children(call, block, child_macro);
                self.body_mode(block.body(), child_macro);
            } else if send && call.receiver().is_none() && name == b"define_method" {
                self.frame.as_mut().unwrap().unused = None;
                self.unscanned(|w| w.block_children(call, block, child_macro));
            } else if eval {
                if !self.first(Check::EvalScan, &call.as_node(), child_macro) {
                    return;
                }
                self.full_scope(|w| w.block_children(call, block, child_macro));
            } else {
                self.block_children(call, block, child_macro);
            }
        } else if eval || included {
            self.block_body_mode(call, block, child_macro);
        } else {
            self.block_children(call, block, child_macro);
        }
    }

    /// Whether Parser builds a plain `block` (not a `numblock`/`itblock`,
    /// which exist only from target Ruby 2.7/3.4 on).
    fn is_plain_block(&self, block: &BlockNode<'_>) -> bool {
        match block_kind(block) {
            BlockKind::Block => true,
            BlockKind::Numblock => !self.cfg.numblock,
            BlockKind::Itblock => !self.cfg.itblock,
        }
    }

    fn block_body_mode(&mut self, call: &CallNode<'_>, block: &BlockNode<'_>, child_macro: bool) {
        if !self.first(Check::BlockBody, &call.as_node(), child_macro) {
            return;
        }
        self.unscanned(|w| {
            w.on_send(call, child_macro);
            if let Some(p) = block.parameters() {
                w.visit_in(&p, child_macro);
            }
        });
        self.body_mode(block.body(), child_macro);
    }

    /// The Parser children of a block: the send, the parameters, the body.
    fn block_children(&mut self, call: &CallNode<'_>, block: &BlockNode<'_>, child_macro: bool) {
        self.on_send(call, child_macro);
        if let Some(p) = block.parameters() {
            self.visit_in(&p, child_macro);
        }
        if let Some(b) = block.body() {
            self.visit_in(&b, child_macro);
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.macro_stack.push(self.child_macro);
        self.child_macro = match node {
            Node::ProgramNode { .. }
            | Node::ClassNode { .. }
            | Node::ModuleNode { .. }
            | Node::SingletonClassNode { .. } => true,
            // Parser `begin`, `if` (branches; the condition is handled in
            // `visit_if_node`), `any_block` (`super`'s and lambdas'; calls
            // with blocks are handled in `visit_call_node`).
            Node::StatementsNode { .. }
            | Node::ParenthesesNode { .. }
            | Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::ElseNode { .. }
            | Node::BlockNode { .. }
            | Node::LambdaNode { .. } => self.child_macro,
            // `kwbegin`, unless it holds a `rescue`/`ensure` node.
            Node::BeginNode { .. } => {
                let b = node.as_begin_node().unwrap();
                b.begin_keyword_loc().is_some()
                    && b.rescue_clause().is_none()
                    && b.ensure_clause().is_none()
                    && self.child_macro
            }
            _ => false,
        };
    }

    fn visit_branch_node_leave(&mut self) {
        self.child_macro = self.macro_stack.pop().unwrap_or(true);
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        let in_macro = self.child_macro && self.eq.condition_is_branch(&node.as_node());
        self.visit_in(&node.predicate(), in_macro);
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit(&s);
        }
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        let in_macro = self.child_macro && self.eq.condition_is_branch(&node.as_node());
        self.visit_in(&node.predicate(), in_macro);
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let in_macro = self.self_macro();
        match literal_block(node) {
            Some(block) => self.on_block(node, &block, in_macro),
            None => self.on_send(node, in_macro),
        }
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if let Some(f) = self.frame.as_mut()
            && node.receiver().is_none()
        {
            f.unused = None;
        }
        if self.first(Check::Def, &node.as_node(), false) {
            self.unscanned(|w| ruby_prism::visit_def_node(w, node));
        }
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        let mut heads = vec![node.constant_path()];
        heads.extend(node.superclass());
        self.scope_node(&node.as_node(), &heads, node.body());
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.scope_node(&node.as_node(), &[node.constant_path()], node.body());
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        self.scope_node(&node.as_node(), &[node.expression()], node.body());
    }
}
