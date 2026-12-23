//! `Lint/UselessMethodDefinition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a `def`/`defs` whose body is only `super`
//! (zsuper), or `super(...)` whose arguments have the same sources as the
//! method's parameters, unless a parameter is a `restarg`, `optarg`,
//! `kwoptarg` or `kwrestarg`, or the def is an argument of a `send` that is
//! not a non-bare access modifier (`memoize def foo`). The correction removes
//! the def, or the whole `send` when its parent is one (`private def foo`).
//! Parser-vs-Prism mapping:
//!
//! * `def`/`defs` = DefNode (with or without receiver); the offense covers
//!   its location.
//! * `node.body`: Prism's body is a StatementsNode, whose single statement is
//!   Parser's body (several make a `begin`); a body with `rescue`/`ensure` is
//!   a BeginNode (Parser `rescue`/`ensure`), never `super`.
//! * `zsuper` = ForwardingSuperNode without a literal block; `super` =
//!   SuperNode without a literal block (Parser wraps either in `block`
//!   otherwise). Its arguments are Prism's ArgumentsNode plus a
//!   BlockArgumentNode in `block` (an argument in Parser).
//! * `def_node.arguments`: the ParametersNode's parameters in source order.
//!   `optarg` = `optionals`, `restarg` = RestParameterNode in `rest`,
//!   `kwoptarg` = OptionalKeywordParameterNode in `keywords`, `kwrestarg` =
//!   KeywordRestParameterNode in `keyword_rest` (`...` is Parser's
//!   `forward_arg` and `**nil` its `kwnilarg`, neither of which counts).
//!   Locations match Parser's sources (`a`, `a:`, `&b`, `...`, `(a, b)`).
//! * `node.parent&.send_type?`: Prism has no parent links, so the walker
//!   keeps the stack of nodes it entered. The def's Parser parent is a
//!   `send` when the entered node above it is a non-`&.` CallNode (the def
//!   is its receiver or an argument; a CallNode under MatchWriteNode is
//!   Parser's `match_with_lvasgn` and is not entered), or the receiver or
//!   index arguments of a `Call*WriteNode`/`Index*WriteNode`/`CallTargetNode`/
//!   `IndexTargetNode` (Parser's `send` inside `op_asgn`/`mlhs`), which have
//!   a receiver and so are never access modifiers.
//! * `non_bare_access_modifier?` = a receiverless CallNode named `public`,
//!   `protected`, `private` or `module_function` (it has the def as an
//!   argument) in macro scope. `in_macro_scope?` is evaluated on the entered
//!   stack: ProgramNode (root) and ClassNode/ModuleNode/SingletonClassNode or
//!   a class-constructor call/block are macro scopes; ParenthesesNode,
//!   `begin...end` without `rescue`/`ensure` (`kwbegin`), blocks and lambdas
//!   (`any_block`, a block standing where its call stands), and the branches
//!   of IfNode/UnlessNode (not the predicate) pass their own scope on;
//!   StatementsNode and ElseNode are transparent; anything else is not.
//! * The removed `send` range is the Parser `send` (`util::send_range`).

use super::nodes::Kind;
use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, DefNode, Location, Node};

pub const COP_NAME: &str = "Lint/UselessMethodDefinition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessMethodDefinition),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), -a/-A autocorrect on rails/mastodon/discourse and the spec corpus; no cop options.",
};

const MSG: &str = "Useless method definition detected.";

const ACCESS_MODIFIERS: &[&[u8]] = &[b"public", b"protected", b"private", b"module_function"];

pub struct UselessMethodDefinition;

pub struct Cfg;

impl super::NativeCop for UselessMethodDefinition {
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
        let nodes = file.nodes();
        let mut w = Walker {
            eq: super::util::ParserEq::for_file(file),
            src: &file.source.raw,
            stack: vec![],
            offenses: vec![],
        };
        for (id, node) in nodes.of(Kind::DefNode) {
            // The old walk's stack: the ancestors its `visit_branch_node_enter`
            // saw, outermost first, then the def.
            w.stack.clear();
            w.stack.extend(
                nodes
                    .ancestors(id)
                    .filter(|&a| nodes.entered(a))
                    .map(|a| nodes.node(a)),
            );
            w.stack.reverse();
            w.stack.push(node);
            w.on_def(&node.as_def_node().unwrap());
        }
        w.offenses
    }
}

struct Walker<'s, 'pr> {
    /// Parser node equality, for conditions ([`super::util::ParserEq::condition_is_branch`]).
    eq: super::util::ParserEq<'s>,
    src: &'s [u8],
    /// The nodes a `Visit` walk enters through `Visit::visit` on the way to
    /// the def, outermost first (typed children such as
    /// StatementsNode/ArgumentsNode are not entered: [`entered`]).
    stack: Vec<&'s Node<'pr>>,
    offenses: Vec<Offense>,
}

/// What the def's Parser parent is.
enum Parent {
    /// Not a `send`.
    Other,
    /// A non-bare access modifier `send`, with its range.
    AccessModifier(usize, usize),
    /// Any other `send`.
    OtherSend,
}

fn same(a: &Location<'_>, b: &Location<'_>) -> bool {
    a.start() as usize == b.start() as usize && a.end() as usize == b.end() as usize
}

fn is_block_params(node: &Node<'_>) -> bool {
    node.as_block_parameters_node().is_some()
        || node.as_numbered_parameters_node().is_some()
        || node.as_it_parameters_node().is_some()
}

fn transparent(node: &Node<'_>) -> bool {
    node.as_statements_node().is_some()
        || node.as_else_node().is_some()
        || node.as_arguments_node().is_some()
}

impl<'pr> Walker<'_, 'pr> {
    /// `in_macro_scope?` of the Parser node at `stack[idx]`.
    fn in_macro_scope(&self, mut idx: usize) -> bool {
        loop {
            let x = &self.stack[idx];
            let mut j = idx;
            loop {
                if j == 0 {
                    return true;
                }
                j -= 1;
                if !transparent(&self.stack[j]) {
                    break;
                }
            }
            let p = &self.stack[j];
            match p {
                Node::ProgramNode { .. }
                | Node::ClassNode { .. }
                | Node::ModuleNode { .. }
                | Node::SingletonClassNode { .. } => return true,
                Node::ParenthesesNode { .. } => {}
                Node::BeginNode { .. } => {
                    let b = p.as_begin_node().unwrap();
                    if b.begin_keyword_loc().is_none()
                        || b.rescue_clause().is_some()
                        || b.ensure_clause().is_some()
                    {
                        return false;
                    }
                }
                Node::IfNode { .. } => {
                    if same(
                        &p.as_if_node().unwrap().predicate().location(),
                        &x.location(),
                    ) && !self.eq.condition_is_branch(p)
                    {
                        return false;
                    }
                }
                Node::UnlessNode { .. } => {
                    if same(
                        &p.as_unless_node().unwrap().predicate().location(),
                        &x.location(),
                    ) && !self.eq.condition_is_branch(p)
                    {
                        return false;
                    }
                }
                Node::LambdaNode { .. } | Node::ForwardingSuperNode { .. } => {
                    if is_block_params(x) {
                        return false;
                    }
                }
                Node::BlockNode { .. } => {
                    if is_block_params(x) {
                        return false;
                    }
                    // The Parser block stands where its call stands.
                    if j > 0 {
                        if self.stack[j - 1]
                            .as_call_node()
                            .is_some_and(|call| super::util::is_class_constructor_send(&call))
                        {
                            return true;
                        }
                        idx = j - 1;
                        continue;
                    }
                }
                Node::CallNode { .. } => {
                    return super::util::is_class_constructor_send(&p.as_call_node().unwrap());
                }
                _ => return false,
            }
            idx = j;
        }
    }

    /// The def's Parser parent; the def is the top of the stack.
    fn parent(&self, def: &DefNode<'pr>) -> Parent {
        let n = self.stack.len();
        if n < 2 {
            return Parent::Other;
        }
        let p = &self.stack[n - 2];
        let loc = def.location();
        let not_value = |v: Node<'_>| !same(&v.location(), &loc);
        match p {
            Node::CallNode { .. } => {
                let call = p.as_call_node().unwrap();
                if call.is_safe_navigation() {
                    return Parent::Other;
                }
                if self.non_bare_access_modifier(&call, n - 2) {
                    let (b, e) = send_range(&call);
                    Parent::AccessModifier(b, e)
                } else {
                    Parent::OtherSend
                }
            }
            Node::CallOperatorWriteNode { .. } => {
                let w = p.as_call_operator_write_node().unwrap();
                send_unless(w.is_safe_navigation() || !not_value(w.value()))
            }
            Node::CallAndWriteNode { .. } => {
                let w = p.as_call_and_write_node().unwrap();
                send_unless(w.is_safe_navigation() || !not_value(w.value()))
            }
            Node::CallOrWriteNode { .. } => {
                let w = p.as_call_or_write_node().unwrap();
                send_unless(w.is_safe_navigation() || !not_value(w.value()))
            }
            Node::IndexOperatorWriteNode { .. } => {
                let w = p.as_index_operator_write_node().unwrap();
                send_unless(w.is_safe_navigation() || !not_value(w.value()))
            }
            Node::IndexAndWriteNode { .. } => {
                let w = p.as_index_and_write_node().unwrap();
                send_unless(w.is_safe_navigation() || !not_value(w.value()))
            }
            Node::IndexOrWriteNode { .. } => {
                let w = p.as_index_or_write_node().unwrap();
                send_unless(w.is_safe_navigation() || !not_value(w.value()))
            }
            Node::CallTargetNode { .. } => {
                send_unless(p.as_call_target_node().unwrap().is_safe_navigation())
            }
            Node::IndexTargetNode { .. } => {
                send_unless(p.as_index_target_node().unwrap().is_safe_navigation())
            }
            _ => Parent::Other,
        }
    }

    /// `non_bare_access_modifier?` for a call with the def as an argument.
    fn non_bare_access_modifier(&self, call: &CallNode<'pr>, idx: usize) -> bool {
        call.receiver().is_none()
            && ACCESS_MODIFIERS.contains(&call.name().as_slice())
            && call.arguments().is_some()
            && self.in_macro_scope(idx)
    }

    fn src(&self, loc: &Location<'_>) -> &[u8] {
        &self.src[loc.start() as usize..loc.end() as usize]
    }

    fn on_def(&mut self, def: &DefNode<'pr>) {
        let removal = match self.parent(def) {
            Parent::OtherSend => return,
            Parent::AccessModifier(b, e) => (b, e),
            Parent::Other => (
                def.location().start() as usize,
                def.location().end() as usize,
            ),
        };
        let mut params: Vec<Location<'pr>> = vec![];
        if let Some(ps) = def.parameters() {
            if !ps.optionals().is_empty()
                || ps
                    .rest()
                    .is_some_and(|r| r.as_rest_parameter_node().is_some())
                || ps
                    .keywords()
                    .iter()
                    .any(|k| k.as_optional_keyword_parameter_node().is_some())
                || ps
                    .keyword_rest()
                    .is_some_and(|k| k.as_keyword_rest_parameter_node().is_some())
            {
                return;
            }
            params.extend(ps.requireds().iter().map(|n| n.location()));
            if let Some(r) = ps.rest() {
                params.push(r.location());
            }
            params.extend(ps.posts().iter().map(|n| n.location()));
            params.extend(ps.keywords().iter().map(|n| n.location()));
            if let Some(k) = ps.keyword_rest() {
                params.push(k.location());
            }
            if let Some(b) = ps.block() {
                params.push(b.location());
            }
            params.sort_by_key(|l| l.start() as usize);
        }
        if !self.delegating(def.body(), &params) {
            return;
        }
        let loc = def.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            loc.start() as usize,
            loc.end() as usize,
            Some(vec![Edit {
                begin: removal.0,
                end: removal.1,
                replacement: vec![],
                replacement_json: None,
            }]),
        ));
    }

    /// `delegating?(node.body, node)`.
    fn delegating(&self, body: Option<Node<'pr>>, params: &[Location<'pr>]) -> bool {
        let Some(body) = body else {
            return false;
        };
        let node = match body.as_statements_node() {
            Some(s) => {
                let mut it = s.body().iter();
                match (it.next(), it.next()) {
                    (Some(n), None) => n,
                    _ => return false,
                }
            }
            None => body,
        };
        if let Some(z) = node.as_forwarding_super_node() {
            return z.block().is_none();
        }
        let Some(sup) = node.as_super_node() else {
            return false;
        };
        let mut args: Vec<Location<'pr>> = vec![];
        if let Some(a) = sup.arguments() {
            args.extend(a.arguments().iter().map(|n| n.location()));
        }
        match sup.block() {
            Some(b) if b.as_block_argument_node().is_some() => args.push(b.location()),
            Some(_) => return false,
            None => {}
        }
        args.len() == params.len()
            && args
                .iter()
                .zip(params)
                .all(|(a, p)| self.src(a) == self.src(p))
    }
}

fn send_unless(not_send: bool) -> Parent {
    if not_send {
        Parent::Other
    } else {
        Parent::OtherSend
    }
}
