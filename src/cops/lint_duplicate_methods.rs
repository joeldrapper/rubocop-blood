//! `Lint/DuplicateMethods`, in one pass over Prism's AST.
//!
//! Upstream (rubocop 1.92.3) keeps, per file, a table of method keys (the
//! qualified scope name, `#` or `.`, the method name, prefixed with the
//! enclosing `def`'s name and suffixed with an anonymous block's scope id)
//! and reports a second definition of a key, with the message's
//! `defined at` location the first definition's `path:line`. Definitions
//! come from `def`, `def self.x`/`def Const.x`, `alias`, `alias_method`,
//! `attr`/`attr_reader`/`attr_writer`/`attr_accessor`, `def_delegator(s)`
//! and, with `AllCops: ActiveSupportExtensionsEnabled`, the
//! `DelegatingMethods` (`delegate :a, to: :b`, with `prefix:`).
//!
//! The walk keeps the Prism ancestor stack; the Parser ancestors upstream
//! asks about (`class`, `module`, `sclass`, `casgn`, `block`, `def`/`defs`,
//! `if`/`case`/`case_match`, `rescue`/`ensure`) and a Parser node's direct
//! parent (for anonymous `Class.new`/`Module.new` blocks) are read off that
//! stack:
//!
//! * a call with a literal block, a lambda and a `super` with a block are
//!   Parser blocks; with `_1` (target Ruby >= 2.7) or `it` (>= 3.4) they
//!   are `numblock`/`itblock`, which `each_ancestor(:block)` skips;
//! * a `BeginNode` with `rescue` is a Parser `rescue` around everything but
//!   its `ensure` clause, which is inside the Parser `ensure`;
//! * a body of two or more statements is a Parser `begin` (not inside a
//!   keyword `begin` without `rescue`/`ensure`), and so is `( ... )`.
//!
//! State is per file: RuboCop gives each file a new cop instance, so the
//! cross-file parts (the self-alias trick, Active Support's redefinition
//! markers, `AllowedCrossFilePaths`) never change a result. The project
//! index (`AllCops: UseProjectIndex`) goes to the bridge.
//!
//! Quirk reproduced: `def Const.x` outside any `class`/`module`/`casgn`
//! naming `Const` keys the method on the `defs` node's own s-expression
//! (`lookup_constant` returns the node), which is also what the message
//! prints; [`sexp`] rebuilds it for common node kinds.

use crate::config::{CopConfig, Value};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, DefNode, Node, Visit};
use std::collections::{HashMap, HashSet};

use super::util::{
    BlockKind, block_kind, is_global_const, offense, parser_args, parser_sexp, send_range,
};

pub const COP_NAME: &str = "Lint/DuplicateMethods";
pub const COP: super::Cop = super::Cop {
    native: Some(&DuplicateMethods),
    status: super::Status::Ported,
    notes: "one pass over Prism with the Parser ancestors and parents rebuilt; 0 diffs: spec corpus (409), 10 real-world runs, scratch cases (anonymous Class/Module.new scope ids, sclass, rescue/ensure, numblock/itblock by target Ruby, delegate/DelegatingMethods, `def Const.x` s-expression keys); UseProjectIndex and non-array DelegatingMethods go to the bridge",
};

pub struct DuplicateMethods;

impl super::NativeCop for DuplicateMethods {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        let active_support = config
            .all_cops("ActiveSupportExtensionsEnabled")
            .is_some_and(Value::truthy);
        // `cop_config.fetch('DelegatingMethods', ['delegate']).include?(name)`,
        // only read with Active Support extensions on.
        let delegating = if !active_support {
            vec![]
        } else {
            match cop_config.get("DelegatingMethods") {
                None => vec!["delegate".to_string()],
                Some(Value::Array(items)) => items
                    .iter()
                    .filter_map(|v| match v {
                        Value::Str(s) => Some(s.to_string()),
                        _ => None,
                    })
                    .collect(),
                Some(_) => return Err("DelegatingMethods is not an array".into()),
            }
        };
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            active_support,
            delegating,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

struct Cfg {
    active_support: bool,
    delegating: Vec<String>,
    /// Target Ruby >= 2.7: `_1` blocks are `numblock`s.
    numblock: bool,
    /// Target Ruby >= 3.4: `it` blocks are `itblock`s.
    itblock: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let path = file.config.env().smart_path(&file.path.to_string_lossy());
        let mut w = Walker {
            cfg: self,
            src: file.source,
            path,
            stack: Vec::with_capacity(64),
            definitions: HashMap::new(),
            rescue_scope: HashSet::new(),
            ensure_scope: HashSet::new(),
            reported: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// A Parser node's direct parent, as far as `anon_block_scope_id` and
/// `anonymous_class_block` look at it.
enum Parent<'pr> {
    None,
    /// `any_block`: the receiver of its send (a `call`) and the method name.
    AnyBlock(Option<Node<'pr>>, Vec<u8>),
    /// `begin`, and whether its own parent is an `any_block`.
    Begin(bool),
    /// `send`/`csend`.
    Call(Option<Node<'pr>>, Vec<u8>),
    Casgn,
    Ivasgn,
    /// `def`/`defs` (receiver, name).
    Def(Option<Node<'pr>>, Vec<u8>),
    Lvasgn,
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Rescue,
    Ensure,
}

/// A Parser `const` namespace (`defined_module`'s first child).
enum Ns<'pr> {
    Cbase,
    Node(Node<'pr>),
}

struct Walker<'pr, 'a> {
    cfg: &'a Cfg,
    src: &'a SourceFile,
    path: String,
    /// Prism ancestors of the node being visited (and the node itself).
    stack: Vec<Node<'pr>>,
    /// `@definitions`: key => start of the defining node.
    definitions: HashMap<String, usize>,
    rescue_scope: HashSet<String>,
    ensure_scope: HashSet<String>,
    reported: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A name's bytes as text: [`crate::rstring::spell`]ed, so distinct
/// names stay distinct and the message can quote the bytes exactly.
fn lossy(b: &[u8]) -> String {
    crate::rstring::spell(b)
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start() && la.end() == lb.end()
}

/// Parser `Node#const_name` for a Prism constant (`None` for other nodes).
fn const_name(node: &Node<'_>) -> Option<String> {
    if let Some(c) = node.as_constant_read_node() {
        return Some(lossy(c.name().as_slice()));
    }
    let p = node.as_constant_path_node()?;
    let name = p.name().map(|n| lossy(n.as_slice())).unwrap_or_default();
    Some(match p.parent() {
        None => name,
        Some(ns) => format!("{}::{}", const_name(&ns).unwrap_or_default(), name),
    })
}

/// `(const _ :Name)`'s name, for a Prism constant.
fn const_short_name<'pr>(node: &Node<'pr>) -> Option<&'pr [u8]> {
    if let Some(c) = node.as_constant_read_node() {
        return Some(c.name().as_slice());
    }
    node.as_constant_path_node()?.name().map(|n| n.as_slice())
}

/// `defined_module` of a Prism constant (a class or module name, or a
/// constant write's target): namespace and name.
fn const_parts<'pr>(node: &Node<'pr>) -> Option<(Option<Ns<'pr>>, Vec<u8>)> {
    if let Some(c) = node.as_constant_read_node() {
        return Some((None, c.name().as_slice().to_vec()));
    }
    let p = node.as_constant_path_node()?;
    let name = p.name().map(|n| n.as_slice().to_vec()).unwrap_or_default();
    Some((Some(p.parent().map_or(Ns::Cbase, Ns::Node)), name))
}

/// `Node#const_name` of a namespace (`nil` for `cbase` and non-constants).
fn ns_const_name(ns: &Ns<'_>) -> Option<String> {
    match ns {
        Ns::Cbase => None,
        Ns::Node(n) => const_name(n),
    }
}

/// `qualified_name(enclosing, namespace, mod_name)`.
fn qualified_name(enclosing: Option<&str>, namespace: Option<&Ns<'_>>, mod_name: &str) -> String {
    if enclosing != Some("Object") {
        let enclosing = enclosing.unwrap_or("");
        match namespace {
            Some(ns) => format!(
                "{enclosing}::{}::{mod_name}",
                ns_const_name(ns).unwrap_or_default()
            ),
            None => format!("{enclosing}::{mod_name}"),
        }
    } else if let Some(ns) = namespace {
        format!("{}::{mod_name}", ns_const_name(ns).unwrap_or_default())
    } else {
        mod_name.to_string()
    }
}

/// `humanize_scope`: the first match of
/// `/(?:(?<name>.*)::)#<Class:\k<name>>|#<Class:(?<name>.*)>(?:::)?/`
/// becomes `name.`; a scope not ending with `.` gets `#`.
pub fn humanize_scope(scope: &str) -> String {
    let s = scope.as_bytes();
    let mut out: Option<String> = None;
    // Both alternatives need a literal `#<Class:`, so most scopes (plain
    // class and module names) skip the quadratic search below.
    let start = if scope.contains("#<Class:") {
        0
    } else {
        s.len() + 1
    };
    'start: for p in start..=s.len() {
        if !scope.is_char_boundary(p) {
            continue;
        }
        // `.*` stops at a newline.
        let line_end = s[p..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(s.len(), |i| p + i);
        // Alternative 1, greedy `.*` first.
        for e in (p..=line_end).rev() {
            let name = &s[p..e];
            let rest = &s[e..];
            let matched = rest
                .strip_prefix(b"::#<Class:")
                .and_then(|r| r.strip_prefix(name))
                .is_some_and(|r| r.first() == Some(&b'>'));
            if matched {
                let end = e + 10 + name.len() + 1;
                out = Some(format!("{}{}.{}", &scope[..p], &scope[p..e], &scope[end..]));
                break 'start;
            }
        }
        // Alternative 2.
        if s[p..].starts_with(b"#<Class:") {
            let inner = p + 8;
            if let Some(q) = (inner..line_end).rev().find(|&q| s[q] == b'>') {
                let mut end = q + 1;
                if s[end..].starts_with(b"::") {
                    end += 2;
                }
                out = Some(format!(
                    "{}{}.{}",
                    &scope[..p],
                    &scope[inner..q],
                    &scope[end..]
                ));
                break 'start;
            }
        }
    }
    let scope = out.unwrap_or_else(|| scope.to_string());
    if scope.ends_with('.') {
        scope
    } else {
        format!("{scope}#")
    }
}

/// A Parser `sym`'s or `str`'s value.
fn sym_value(node: &Node<'_>) -> Option<String> {
    node.as_symbol_node().map(|s| lossy(s.unescaped()))
}

impl<'pr> Walker<'pr, '_> {
    /// The Parser block kind of a Prism node, if it is a Parser block.
    fn block_kind_of(&self, node: &Node<'pr>) -> Option<BlockKind> {
        let kind = |k: BlockKind| match k {
            BlockKind::Numblock if !self.cfg.numblock => BlockKind::Block,
            BlockKind::Itblock if !self.cfg.itblock => BlockKind::Block,
            k => k,
        };
        let of_block = |b: Option<Node<'pr>>| {
            b.and_then(|b| b.as_block_node())
                .map(|b| kind(block_kind(&b)))
        };
        if let Some(c) = node.as_call_node() {
            return of_block(c.block());
        }
        if let Some(l) = node.as_lambda_node() {
            return Some(kind(match l.parameters() {
                Some(p) if p.as_numbered_parameters_node().is_some() => BlockKind::Numblock,
                Some(p) if p.as_it_parameters_node().is_some() => BlockKind::Itblock,
                _ => BlockKind::Block,
            }));
        }
        if let Some(s) = node.as_super_node() {
            return of_block(s.block());
        }
        if let Some(s) = node.as_forwarding_super_node() {
            return of_block(s.block().map(|b| b.as_node()));
        }
        None
    }

    fn is_plain_block(&self, node: &Node<'pr>) -> bool {
        self.block_kind_of(node) == Some(BlockKind::Block)
    }

    /// `(block (send (const _ {:Class :Module}) :new ...) ...)` (`Class`
    /// only with `class_only`).
    fn class_or_module_new_block(&self, node: &Node<'pr>, class_only: bool) -> bool {
        if !self.is_plain_block(node) {
            return false;
        }
        let Some(c) = node.as_call_node() else {
            return false;
        };
        !c.is_safe_navigation()
            && c.name().as_slice() == b"new"
            && c.receiver().is_some_and(|r| match const_short_name(&r) {
                Some(b"Class") => true,
                Some(b"Module") => !class_only,
                _ => false,
            })
    }

    /// `defined_module0` for a constant write's value: `Class.new` or
    /// `Module.new` on a global constant, or a `block` on one.
    fn casgn_defines_module(&self, value: &Node<'pr>) -> bool {
        let Some(c) = value.as_call_node() else {
            return false;
        };
        let literal = c.block().is_some_and(|b| b.as_block_node().is_some());
        if literal && !self.is_plain_block(value) {
            return false;
        }
        !c.is_safe_navigation()
            && c.name().as_slice() == b"new"
            && c.receiver()
                .is_some_and(|r| is_global_const(&r, &[b"Class".as_slice(), b"Module".as_slice()]))
    }

    /// `defined_module` of the Parser `class`/`module`/`casgn` at `k`.
    fn defined_module(&self, k: usize) -> Option<(Option<Ns<'pr>>, Vec<u8>)> {
        let node = &self.stack[k];
        if let Some(c) = node.as_class_node() {
            return const_parts(&c.constant_path());
        }
        if let Some(m) = node.as_module_node() {
            return const_parts(&m.constant_path());
        }
        if let Some(w) = node.as_constant_write_node() {
            return self
                .casgn_defines_module(&w.value())
                .then(|| (None, w.name().as_slice().to_vec()));
        }
        if let Some(w) = node.as_constant_path_write_node() {
            if !self.casgn_defines_module(&w.value()) {
                return None;
            }
            return const_parts(&w.target().as_node());
        }
        None
    }

    fn defined_module_name(&self, k: usize) -> Option<String> {
        let (ns, name) = self.defined_module(k)?;
        let name = lossy(&name);
        Some(match ns {
            Some(Ns::Node(n)) => format!("{}::{name}", const_name(&n).unwrap_or_default()),
            _ => name,
        })
    }

    /// `Node#parent_module_name` of the node at `upto` (its ancestors are
    /// `stack[..upto]`).
    fn parent_module_name(&self, upto: usize) -> Option<String> {
        let mut parts: Vec<String> = vec![];
        for k in (0..upto).rev() {
            let node = &self.stack[k];
            match node {
                Node::ClassNode { .. }
                | Node::ModuleNode { .. }
                | Node::ConstantWriteNode { .. }
                | Node::ConstantPathWriteNode { .. } => {
                    if let Some(name) = self.defined_module_name(k) {
                        parts.push(name);
                    }
                }
                Node::SingletonClassNode { .. } => {
                    let subject = node.as_singleton_class_node().unwrap().expression();
                    if let Some(name) = const_name(&subject) {
                        parts.push(format!("#<Class:{name}>"));
                    } else if subject.as_self_node().is_some() {
                        let inner = self.parent_module_name(k).unwrap_or_default();
                        parts.push(format!("#<Class:{inner}>"));
                    } else {
                        return None;
                    }
                }
                _ if self.is_plain_block(node) => {
                    let call = node.as_call_node();
                    if call
                        .as_ref()
                        .is_some_and(|c| c.name().as_slice() == b"class_eval")
                    {
                        match call.unwrap().receiver() {
                            None => {}
                            Some(r) => parts.push(const_name(&r)?),
                        }
                    } else if !self.new_class_or_module_block(k) {
                        return None;
                    }
                }
                _ => {}
            }
        }
        if parts.is_empty() {
            return Some("Object".into());
        }
        parts.reverse();
        Some(parts.join("::"))
    }

    /// `new_class_or_module_block?`: `^(casgn _ _ (block (send (const _
    /// {:Class :Module}) :new) ...))`.
    fn new_class_or_module_block(&self, k: usize) -> bool {
        let node = &self.stack[k];
        let Some(c) = node.as_call_node() else {
            return false;
        };
        self.class_or_module_new_block(node, false)
            && c.arguments().is_none()
            && matches!(self.parser_parent(k), Parent::Casgn)
    }

    /// The Parser parent of the node at `stack[k]`.
    fn parser_parent(&self, k: usize) -> Parent<'pr> {
        if k == 0 {
            return Parent::None;
        }
        let node = &self.stack[k];
        let p = &self.stack[k - 1];
        match p {
            Node::StatementsNode { .. } => {
                let n = p.as_statements_node().unwrap().body().len();
                let Some(owner) = k.checked_sub(2).map(|i| &self.stack[i]) else {
                    return Parent::Other;
                };
                let is = |body: Option<Node<'pr>>| body.is_some_and(|b| same(&b, p));
                if let Some(prog) = owner.as_program_node()
                    && is(Some(prog.statements().as_node()))
                {
                    return if n >= 2 {
                        Parent::Begin(false)
                    } else {
                        Parent::None
                    };
                }
                if let Some(b) = owner.as_block_node()
                    && is(b.body())
                {
                    if n >= 2 {
                        return Parent::Begin(true);
                    }
                    return self.block_parent_info(k - 3);
                }
                if let Some(l) = owner.as_lambda_node()
                    && is(l.body())
                {
                    if n >= 2 {
                        return Parent::Begin(true);
                    }
                    return Parent::AnyBlock(None, b"lambda".to_vec());
                }
                if let Some(d) = owner.as_def_node()
                    && is(d.body())
                {
                    if n >= 2 {
                        return Parent::Begin(false);
                    }
                    return Parent::Def(d.receiver(), d.name().as_slice().to_vec());
                }
                if let Some(b) = owner.as_begin_node()
                    && is(b.statements().map(|s| s.as_node()))
                {
                    let handled = b.rescue_clause().is_some() || b.ensure_clause().is_some();
                    return if handled && n >= 2 {
                        Parent::Begin(false)
                    } else {
                        Parent::Other
                    };
                }
                if let Some(par) = owner.as_parentheses_node()
                    && is(par.body())
                {
                    let gp = matches!(self.parser_parent(k - 2), Parent::AnyBlock(..));
                    return Parent::Begin(gp);
                }
                if owner.as_embedded_statements_node().is_some() {
                    return Parent::Begin(false);
                }
                if n >= 2 {
                    Parent::Begin(false)
                } else {
                    Parent::Other
                }
            }
            Node::ArgumentsNode { .. } => match k.checked_sub(2).map(|i| &self.stack[i]) {
                Some(Node::CallNode { .. }) => {
                    let c = self.stack[k - 2].as_call_node().unwrap();
                    Parent::Call(c.receiver(), c.name().as_slice().to_vec())
                }
                _ => Parent::Other,
            },
            Node::CallNode { .. } => {
                let c = p.as_call_node().unwrap();
                if c.receiver().is_some_and(|r| same(&r, node)) {
                    Parent::Call(c.receiver(), c.name().as_slice().to_vec())
                } else {
                    Parent::Other
                }
            }
            Node::LocalVariableWriteNode { .. } => Parent::Lvasgn,
            Node::InstanceVariableWriteNode { .. } => Parent::Ivasgn,
            Node::ConstantWriteNode { .. } | Node::ConstantPathWriteNode { .. } => Parent::Casgn,
            Node::DefNode { .. } => {
                let d = p.as_def_node().unwrap();
                Parent::Def(d.receiver(), d.name().as_slice().to_vec())
            }
            _ => Parent::Other,
        }
    }

    /// The Parser block that owns the `BlockNode` at `stack[i + 1]`.
    fn block_parent_info(&self, i: usize) -> Parent<'pr> {
        let owner = &self.stack[i];
        if let Some(c) = owner.as_call_node() {
            return Parent::AnyBlock(c.receiver(), c.name().as_slice().to_vec());
        }
        if owner.as_super_node().is_some() {
            return Parent::AnyBlock(None, b"super".to_vec());
        }
        Parent::AnyBlock(None, b"zsuper".to_vec())
    }

    fn inside_condition(&self, upto: usize) -> bool {
        self.stack[..upto].iter().any(|n| {
            matches!(
                n,
                Node::IfNode { .. }
                    | Node::UnlessNode { .. }
                    | Node::CaseNode { .. }
                    | Node::CaseMatchNode { .. }
            )
        })
    }

    fn sclasses(
        &self,
        upto: usize,
    ) -> impl Iterator<Item = ruby_prism::SingletonClassNode<'pr>> + '_ {
        self.stack[..upto]
            .iter()
            .rev()
            .filter_map(|n| n.as_singleton_class_node())
    }

    /// `anonymous_class_block`: the index of the anonymous `Class.new` /
    /// `Module.new` block.
    fn anonymous_class_block(&self, upto: usize) -> Option<usize> {
        let k = (0..upto)
            .rev()
            .find(|&k| self.is_plain_block(&self.stack[k]))?;
        if !self.class_or_module_new_block(&self.stack[k], false) {
            return None;
        }
        if matches!(self.parser_parent(k), Parent::Lvasgn) {
            return None;
        }
        if self
            .sclasses(upto)
            .any(|s| s.expression().as_self_node().is_none())
        {
            return None;
        }
        Some(k)
    }

    /// `anon_block_scope_id`.
    fn anon_block_scope_id(&self, k: usize) -> Option<String> {
        let parent = self.parser_parent(k);
        let is_call = matches!(parent, Parent::Call(..));
        let begin_outside_block = matches!(parent, Parent::Begin(false));
        let (receiver, method) = match parent {
            Parent::None | Parent::Lvasgn | Parent::Other => return None,
            Parent::AnyBlock(r, m) | Parent::Call(r, m) | Parent::Def(r, m) => (r, m),
            Parent::Begin(_) | Parent::Casgn | Parent::Ivasgn => (None, vec![]),
        };
        let anon = &self.stack[k];
        let receiver = if self.class_or_module_new_block(anon, true) && is_call {
            None
        } else {
            receiver.filter(|r| !self.class_or_module_new_block(r, false))
        };
        if let Some(r) = receiver {
            let loc = r.location();
            let text = &self.src.raw[loc.start() as usize..loc.end() as usize];
            return Some(format!("{}.{}", lossy(text), lossy(&method)));
        }
        if begin_outside_block {
            None
        } else {
            Some(format!("\0{}", anon.location().start()))
        }
    }

    fn nearest_scope(&self, upto: usize, start: usize) -> Option<Scope> {
        for n in self.stack[..upto].iter().rev() {
            if let Some(b) = n.as_begin_node() {
                if let Some(e) = b.ensure_clause()
                    && start >= e.location().start() as usize
                {
                    return Some(Scope::Ensure);
                }
                if b.rescue_clause().is_some() {
                    return Some(Scope::Rescue);
                }
                if b.ensure_clause().is_some() {
                    return Some(Scope::Ensure);
                }
            } else if n.as_rescue_modifier_node().is_some() {
                return Some(Scope::Rescue);
            }
        }
        None
    }

    fn line(&self, byte: usize) -> usize {
        super::util::line0(self.src, byte) + 1
    }

    /// `found_instance_method`.
    fn found_instance_method(&mut self, upto: usize, at: (usize, usize), start: usize, name: &str) {
        if let Some(scope) = self.parent_module_name(upto) {
            let m = format!("{}{name}", humanize_scope(&scope));
            self.found_method(upto, at, start, m, None);
        } else if let Some(k) = self.anonymous_class_block(upto) {
            let enclosing = self.parent_module_name(k);
            let base = qualified_name(enclosing.as_deref(), None, "Object");
            let scope = if self.sclasses(upto).next().is_some() {
                format!("#<Class:{base}>")
            } else {
                base
            };
            let m = format!("{}{name}", humanize_scope(&scope));
            let id = self.anon_block_scope_id(k);
            self.found_method(upto, at, start, m, id);
        } else {
            // `found_sclass_method`: a `send` subject.
            let m = self.sclasses(upto).next().and_then(|s| {
                let c = s.expression().as_call_node()?;
                let literal = c.block().is_some_and(|b| b.as_block_node().is_some());
                (!c.is_safe_navigation() && !literal)
                    .then(|| format!("{}.{name}", lossy(c.name().as_slice())))
            });
            if let Some(m) = m {
                self.found_method(upto, at, start, m, None);
            }
        }
    }

    /// `found_method`.
    fn found_method(
        &mut self,
        upto: usize,
        at: (usize, usize),
        start: usize,
        method_name: String,
        scope_id: Option<String>,
    ) {
        let ancestor_def = self.stack[..upto]
            .iter()
            .rev()
            .find_map(|n| n.as_def_node());
        let mut key = match ancestor_def {
            Some(d) => format!("{}.{method_name}", lossy(d.name().as_slice())),
            None => method_name.clone(),
        };
        if let Some(id) = scope_id {
            key.push('@');
            key.push_str(&id);
        }
        let scope = self.nearest_scope(upto, start);
        match self.definitions.get(&key) {
            None => {
                self.definitions.insert(key, start);
            }
            Some(&first) => {
                let set = match scope {
                    Some(Scope::Rescue) => Some(&mut self.rescue_scope),
                    Some(Scope::Ensure) => Some(&mut self.ensure_scope),
                    None => None,
                };
                if let Some(set) = set
                    && !set.contains(&key)
                {
                    set.insert(key.clone());
                    self.definitions.insert(key, start);
                    return;
                }
                if !self.reported.insert(at) {
                    return;
                }
                // The names' bytes, as upstream's `format` quotes them.
                let method = self.src.quote_bytes(&crate::rstring::unspell(&method_name));
                let message = format!(
                    "Method `{}` is defined at both {}:{} and {}:{}.",
                    method.text,
                    self.path,
                    self.line(first),
                    self.path,
                    self.line(start)
                );
                self.offenses.push(
                    offense(COP_NAME, Severity::Warning, message, at.0, at.1, None)
                        .with_message_state(method.state(crate::rstring::State::FORMATTED_BINARY)),
                );
            }
        }
    }

    fn def_range(d: &DefNode<'_>) -> (usize, usize) {
        (
            d.def_keyword_loc().start() as usize,
            d.name_loc().end() as usize,
        )
    }

    fn on_def(&mut self, d: &DefNode<'pr>) {
        let upto = self.stack.len() - 1;
        if self.inside_condition(upto) {
            return;
        }
        let at = Self::def_range(d);
        let start = d.location().start() as usize;
        let name = lossy(d.name().as_slice());
        let Some(mut receiver) = d.receiver() else {
            self.found_instance_method(upto, at, start, &name);
            return;
        };
        // `def (Foo).x` is a `defs` on `Foo`.
        if let Some(p) = receiver.as_parentheses_node() {
            let body = p.body();
            match body.as_ref().and_then(|b| b.as_statements_node()) {
                Some(s) if s.body().len() == 1 => receiver = s.body().iter().next().unwrap(),
                Some(_) => {}
                None => {
                    if let Some(b) = body {
                        receiver = b;
                    }
                }
            }
        }
        if let Some(short) = const_short_name(&receiver) {
            match self.lookup_constant(upto, short) {
                Some(q) => self.found_method(upto, at, start, format!("{q}.{name}"), None),
                None => {
                    let node = d.as_node();
                    let text = sexp::sexp(self.src, &node, 0);
                    self.found_method(upto, at, start, format!("{text}.{name}"), None);
                }
            }
        } else if receiver.as_self_node().is_some() {
            if let Some(enclosing) = self.parent_module_name(upto) {
                self.found_method(upto, at, start, format!("{enclosing}.{name}"), None);
            } else if let Some(k) = self.anonymous_class_block(upto) {
                let enclosing = self.parent_module_name(k);
                let scope = qualified_name(enclosing.as_deref(), None, "Object");
                let id = self.anon_block_scope_id(k);
                self.found_method(upto, at, start, format!("{scope}.{name}"), id);
            }
        }
    }

    /// `lookup_constant`: `None` where upstream returns the `defs` node.
    fn lookup_constant(&self, upto: usize, const_name_: &[u8]) -> Option<String> {
        for k in (0..upto).rev() {
            if !matches!(
                self.stack[k],
                Node::ClassNode { .. }
                    | Node::ModuleNode { .. }
                    | Node::ConstantWriteNode { .. }
                    | Node::ConstantPathWriteNode { .. }
            ) {
                continue;
            }
            let Some((mut namespace, mut mod_name)) = self.defined_module(k) else {
                continue;
            };
            loop {
                if mod_name == const_name_ {
                    let enclosing = self.parent_module_name(k);
                    return Some(qualified_name(
                        enclosing.as_deref(),
                        namespace.as_ref(),
                        &lossy(&mod_name),
                    ));
                }
                match namespace {
                    Some(Ns::Node(n)) => match const_parts(&n) {
                        Some((ns, name)) => {
                            namespace = ns;
                            mod_name = name;
                        }
                        None => break,
                    },
                    _ => break,
                }
            }
        }
        None
    }

    fn on_alias(&mut self, a: &ruby_prism::AliasMethodNode<'pr>) {
        let (Some(name), Some(original)) = (sym_value(&a.new_name()), sym_value(&a.old_name()))
        else {
            return;
        };
        if name == original {
            return;
        }
        let upto = self.stack.len() - 1;
        if self.inside_condition(upto) {
            return;
        }
        let loc = a.location();
        let at = (loc.start() as usize, loc.end() as usize);
        self.found_instance_method(upto, at, at.0, &name);
    }

    /// A Parser `sym` or `str` (`({sym str} $_)`) value.
    fn sym_or_str(&self, node: &Node<'pr>) -> Option<String> {
        if let Some(s) = sym_value(node) {
            return Some(s);
        }
        if let Some(s) = node.as_string_node() {
            let sexp = parser_sexp(&self.src.raw, node);
            return sexp.starts_with(b"(str").then(|| lossy(s.unescaped()));
        }
        None
    }

    fn on_send(&mut self, c: &CallNode<'pr>) {
        if c.receiver().is_some() || c.is_safe_navigation() {
            return;
        }
        let method = c.name().as_slice();
        let relevant = matches!(
            method,
            b"alias_method"
                | b"attr_reader"
                | b"attr_writer"
                | b"attr_accessor"
                | b"attr"
                | b"def_delegator"
                | b"def_instance_delegator"
                | b"def_delegators"
                | b"def_instance_delegators"
        ) || (self.cfg.active_support
            && self.cfg.delegating.iter().any(|d| d.as_bytes() == method));
        if !relevant {
            return;
        }
        let args = parser_args(c.arguments(), c.block());
        let upto = self.stack.len() - 1;
        let at = send_range(c);
        let start = at.0;
        // `alias_method?`
        if method == b"alias_method"
            && args.len() == 2
            && let (Some(name), Some(original)) = (sym_value(&args[0]), sym_value(&args[1]))
        {
            if name == original || self.inside_condition(upto) {
                return;
            }
            self.found_instance_method(upto, at, start, &name);
            return;
        }
        // `attribute_accessor?`
        let attr = matches!(
            method,
            b"attr_reader" | b"attr_writer" | b"attr_accessor" | b"attr"
        );
        if attr && !args.is_empty() {
            let (list, readable, writable): (&[Node<'pr>], bool, bool) = match method {
                b"attr" => {
                    let writable = args.len() == 2 && args[1].as_true_node().is_some();
                    (&args[..1], true, writable)
                }
                b"attr_reader" => (&args[..], true, false),
                b"attr_writer" => (&args[..], false, true),
                _ => (&args[..], true, true),
            };
            for arg in list {
                let Some(name) = sym_value(arg) else { continue };
                if readable {
                    self.found_instance_method(upto, at, start, &name);
                }
                if writable {
                    self.found_instance_method(upto, at, start, &format!("{name}="));
                }
            }
            return;
        }
        // `delegating_method?(node) && (names = delegate_args(node))`
        if self.cfg.active_support
            && self.cfg.delegating.iter().any(|d| d.as_bytes() == method)
            && let Some(names) = self.delegate_args(&args)
        {
            if self.inside_condition(upto) {
                return;
            }
            let prefix = self.delegate_prefix(args.last().unwrap());
            for name in names {
                let name = match &prefix {
                    Some(p) => format!("{p}_{name}"),
                    None => name,
                };
                self.found_instance_method(upto, at, start, &name);
            }
            return;
        }
        // `delegator?`
        if matches!(method, b"def_delegator" | b"def_instance_delegator")
            && (args.len() == 2 || args.len() == 3)
        {
            let values: Option<Vec<String>> = args.iter().map(|a| self.sym_or_str(a)).collect();
            if let Some(values) = values {
                if self.inside_condition(upto) {
                    return;
                }
                let name = values.last().unwrap().clone();
                self.found_instance_method(upto, at, start, &name);
                return;
            }
        }
        // `delegators?`
        if matches!(method, b"def_delegators" | b"def_instance_delegators") && args.len() >= 2 {
            let values: Option<Vec<String>> = args.iter().map(|a| self.sym_or_str(a)).collect();
            if let Some(values) = values {
                if self.inside_condition(upto) {
                    return;
                }
                for name in &values[1..] {
                    self.found_instance_method(upto, at, start, name);
                }
            }
        }
        // Active Support's redefinition markers only matter across files.
    }

    /// `delegate_args`: `(send nil? _ ({sym str} $_)+ (hash <(pair (sym
    /// :to) {sym str}) ...>))`.
    fn delegate_args(&self, args: &[Node<'pr>]) -> Option<Vec<String>> {
        let (last, names) = args.split_last()?;
        if names.is_empty() {
            return None;
        }
        let elements = hash_elements(last)?;
        let has_to = elements.iter().any(|e| {
            e.as_assoc_node().is_some_and(|p| {
                sym_value(&p.key()).is_some_and(|k| k == "to")
                    && self.sym_or_str(&p.value()).is_some()
            })
        });
        if !has_to {
            return None;
        }
        names.iter().map(|n| self.sym_or_str(n)).collect()
    }

    /// `delegate_prefix`.
    fn delegate_prefix(&self, kwargs: &Node<'pr>) -> Option<String> {
        let elements = hash_elements(kwargs)?;
        let value = |key: &str| {
            elements.iter().find_map(|e| {
                let p = e.as_assoc_node()?;
                sym_value(&p.key()).filter(|k| k == key).map(|_| p.value())
            })
        };
        let prefix = value("prefix")?;
        if prefix.as_true_node().is_some() {
            // The first `to:` pair; `delegate_args` saw a `sym`/`str` one.
            return value("to").and_then(|v| self.sym_or_str(&v));
        }
        self.sym_or_str(&prefix)
    }
}

/// A Parser `hash`'s children: a hash literal or keyword arguments.
fn hash_elements<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    if let Some(h) = node.as_keyword_hash_node() {
        return Some(h.elements().iter().collect());
    }
    node.as_hash_node().map(|h| h.elements().iter().collect())
}

impl<'pr> Visit<'pr> for Walker<'pr, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let n = node.as_node();
        let push = !self
            .stack
            .last()
            .is_some_and(|t| t.as_statements_node().is_some() && same(t, &n));
        if push {
            self.stack.push(n);
        }
        ruby_prism::visit_statements_node(self, node);
        if push {
            self.stack.pop();
        }
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        let n = node.as_node();
        let push = !self
            .stack
            .last()
            .is_some_and(|t| t.as_arguments_node().is_some() && same(t, &n));
        if push {
            self.stack.push(n);
        }
        ruby_prism::visit_arguments_node(self, node);
        if push {
            self.stack.pop();
        }
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_alias_method_node(&mut self, node: &ruby_prism::AliasMethodNode<'pr>) {
        self.on_alias(node);
        ruby_prism::visit_alias_method_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// `AST::Node#to_sexp` of the Parser node for common Prism node kinds.
pub mod sexp {
    use crate::source::SourceFile;
    use ruby_prism::Node;

    pub fn sexp(src: &SourceFile, node: &Node<'_>, indent: usize) -> String {
        let mut out = String::new();
        write(src, node, indent, &mut out);
        out
    }

    fn sym(name: &[u8]) -> String {
        let s = String::from_utf8_lossy(name);
        // `Symbol#inspect` prints identifiers, `@ivar`, `@@cvar`, `$gvar`
        // and method names (`foo?`, `foo!`, `foo=`) bare.
        let (sigil, rest) = if let Some(r) = s.strip_prefix("@@") {
            (true, r)
        } else if let Some(r) = s.strip_prefix('@').or_else(|| s.strip_prefix('$')) {
            (true, r)
        } else {
            (false, &*s)
        };
        let ident = |t: &str| {
            !t.is_empty()
                && !t.starts_with(|c: char| c.is_ascii_digit())
                && t.chars().all(|c| c.is_alphanumeric() || c == '_')
        };
        let plain = if sigil {
            ident(rest)
        } else {
            let body = rest
                .strip_suffix(['?', '!', '='])
                .filter(|b| !b.is_empty())
                .unwrap_or(rest);
            ident(body)
        };
        let op = matches!(
            &*s,
            "+" | "-"
                | "*"
                | "/"
                | "%"
                | "**"
                | "=="
                | "!="
                | "<"
                | ">"
                | "<="
                | ">="
                | "<=>"
                | "==="
                | "=~"
                | "!~"
                | "!"
                | "[]"
                | "[]="
                | "<<"
                | ">>"
                | "&"
                | "|"
                | "^"
                | "~"
                | "+@"
                | "-@"
        );
        if plain || op {
            format!(":{s}")
        } else {
            format!(":{}", string(name))
        }
    }

    fn string(value: &[u8]) -> String {
        let mut out = String::from("\"");
        let s = String::from_utf8_lossy(value);
        let mut chars = s.chars().peekable();
        while let Some(c) = chars.next() {
            match c {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\t' => out.push_str("\\t"),
                '\r' => out.push_str("\\r"),
                '\u{1b}' => out.push_str("\\e"),
                '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
                c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                    out.push_str(&format!("\\x{:02X}", c as u32))
                }
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }

    fn open(out: &mut String, indent: usize, ty: &str) {
        out.push_str(&"  ".repeat(indent));
        out.push('(');
        // `AST::Node#fancy_type`.
        out.push_str(&ty.replace('_', "-"));
    }

    fn child(src: &SourceFile, out: &mut String, indent: usize, node: Option<Node<'_>>) {
        match node {
            Some(n) => {
                out.push('\n');
                write(src, &n, indent, out);
            }
            None => out.push_str(" nil"),
        }
    }

    /// A body: `nil`, its only statement or a `begin` of its statements.
    fn body(src: &SourceFile, out: &mut String, indent: usize, node: Option<Node<'_>>) {
        match node {
            Some(n) if n.as_statements_node().is_some() => {
                let stmts: Vec<Node<'_>> = n.as_statements_node().unwrap().body().iter().collect();
                match stmts.len() {
                    0 => out.push_str(" nil"),
                    1 => child(src, out, indent, stmts.into_iter().next()),
                    _ => {
                        out.push('\n');
                        open(out, indent, "begin");
                        for s in stmts {
                            child(src, out, indent + 1, Some(s));
                        }
                        out.push(')');
                    }
                }
            }
            other => child(src, out, indent, other),
        }
    }

    fn text<'a>(src: &'a SourceFile, node: &Node<'_>) -> &'a [u8] {
        let l = node.location();
        &src.raw[l.start() as usize..l.end() as usize]
    }

    fn params(
        src: &SourceFile,
        out: &mut String,
        indent: usize,
        p: Option<ruby_prism::ParametersNode<'_>>,
    ) {
        out.push('\n');
        open(out, indent, "args");
        if let Some(p) = p {
            let i = indent + 1;
            for r in p.requireds().iter() {
                if let Some(a) = r.as_required_parameter_node() {
                    out.push('\n');
                    open(out, i, "arg");
                    out.push_str(&format!(" {})", sym(a.name().as_slice())));
                } else {
                    out.push('\n');
                    out.push_str(&"  ".repeat(i));
                    out.push_str(&String::from_utf8_lossy(text(src, &r)));
                }
            }
            for o in p.optionals().iter() {
                if let Some(a) = o.as_optional_parameter_node() {
                    out.push('\n');
                    open(out, i, "optarg");
                    out.push_str(&format!(" {}", sym(a.name().as_slice())));
                    child(src, out, i + 1, Some(a.value()));
                    out.push(')');
                }
            }
            if let Some(r) = p.rest()
                && let Some(a) = r.as_rest_parameter_node()
            {
                out.push('\n');
                open(out, i, "restarg");
                if let Some(n) = a.name() {
                    out.push_str(&format!(" {}", sym(n.as_slice())));
                }
                out.push(')');
            }
            for r in p.posts().iter() {
                if let Some(a) = r.as_required_parameter_node() {
                    out.push('\n');
                    open(out, i, "arg");
                    out.push_str(&format!(" {})", sym(a.name().as_slice())));
                }
            }
            for k in p.keywords().iter() {
                if let Some(a) = k.as_required_keyword_parameter_node() {
                    let n = a.name();
                    out.push('\n');
                    open(out, i, "kwarg");
                    out.push_str(&format!(" {})", sym(n.as_slice())));
                } else if let Some(a) = k.as_optional_keyword_parameter_node() {
                    out.push('\n');
                    open(out, i, "kwoptarg");
                    out.push_str(&format!(" {}", sym(a.name().as_slice())));
                    child(src, out, i + 1, Some(a.value()));
                    out.push(')');
                }
            }
            if let Some(k) = p.keyword_rest() {
                if let Some(a) = k.as_keyword_rest_parameter_node() {
                    out.push('\n');
                    open(out, i, "kwrestarg");
                    if let Some(n) = a.name() {
                        out.push_str(&format!(" {}", sym(n.as_slice())));
                    }
                    out.push(')');
                } else if k.as_forwarding_parameter_node().is_some() {
                    out.push('\n');
                    open(out, i, "forward_arg");
                    out.push(')');
                } else if k.as_no_keywords_parameter_node().is_some() {
                    out.push('\n');
                    open(out, i, "kwnilarg");
                    out.push(')');
                }
            }
            if let Some(b) = p.block() {
                out.push('\n');
                open(out, i, "blockarg");
                match b.as_block_parameter_node().and_then(|b| b.name()) {
                    Some(n) => out.push_str(&format!(" {}", sym(n.as_slice()))),
                    None => out.push_str(" nil"),
                }
                out.push(')');
            }
        }
        out.push(')');
    }

    fn write(src: &SourceFile, node: &Node<'_>, indent: usize, out: &mut String) {
        match node {
            Node::DefNode { .. } => {
                let d = node.as_def_node().unwrap();
                match d.receiver() {
                    Some(r) => {
                        open(out, indent, "defs");
                        child(src, out, indent + 1, Some(r));
                    }
                    None => open(out, indent, "def"),
                }
                out.push_str(&format!(" {}", sym(d.name().as_slice())));
                params(src, out, indent + 1, d.parameters());
                body(src, out, indent + 1, d.body());
                out.push(')');
            }
            Node::ConstantReadNode { .. } => {
                open(out, indent, "const");
                let n = node.as_constant_read_node().unwrap();
                out.push_str(&format!(" nil {})", sym(n.name().as_slice())));
            }
            Node::ConstantPathNode { .. } => {
                let n = node.as_constant_path_node().unwrap();
                open(out, indent, "const");
                match n.parent() {
                    Some(p) => child(src, out, indent + 1, Some(p)),
                    None => {
                        out.push('\n');
                        open(out, indent + 1, "cbase");
                        out.push(')');
                    }
                }
                let name = n.name().map(|n| n.as_slice().to_vec()).unwrap_or_default();
                out.push_str(&format!(" {})", sym(&name)));
            }
            Node::SelfNode { .. } => {
                open(out, indent, "self");
                out.push(')');
            }
            Node::NilNode { .. } => {
                open(out, indent, "nil");
                out.push(')');
            }
            Node::TrueNode { .. } => {
                open(out, indent, "true");
                out.push(')');
            }
            Node::FalseNode { .. } => {
                open(out, indent, "false");
                out.push(')');
            }
            Node::IntegerNode { .. } => {
                open(out, indent, "int");
                let t = String::from_utf8_lossy(text(src, node)).replace('_', "");
                out.push_str(&format!(" {t})"));
            }
            Node::SymbolNode { .. } => {
                open(out, indent, "sym");
                let s = node.as_symbol_node().unwrap();
                out.push_str(&format!(" {})", sym(s.unescaped())));
            }
            Node::StringNode { .. } => {
                open(out, indent, "str");
                let s = node.as_string_node().unwrap();
                out.push_str(&format!(" {})", string(s.unescaped())));
            }
            Node::LocalVariableReadNode { .. } => {
                open(out, indent, "lvar");
                let n = node.as_local_variable_read_node().unwrap();
                out.push_str(&format!(" {})", sym(n.name().as_slice())));
            }
            Node::InstanceVariableReadNode { .. } => {
                open(out, indent, "ivar");
                let n = node.as_instance_variable_read_node().unwrap();
                out.push_str(&format!(" {})", sym(n.name().as_slice())));
            }
            Node::InstanceVariableWriteNode { .. } => {
                open(out, indent, "ivasgn");
                let n = node.as_instance_variable_write_node().unwrap();
                out.push_str(&format!(" {}", sym(n.name().as_slice())));
                child(src, out, indent + 1, Some(n.value()));
                out.push(')');
            }
            Node::LocalVariableWriteNode { .. } => {
                open(out, indent, "lvasgn");
                let n = node.as_local_variable_write_node().unwrap();
                out.push_str(&format!(" {}", sym(n.name().as_slice())));
                child(src, out, indent + 1, Some(n.value()));
                out.push(')');
            }
            Node::ReturnNode { .. } => {
                open(out, indent, "return");
                let n = node.as_return_node().unwrap();
                if let Some(a) = n.arguments() {
                    for a in a.arguments().iter() {
                        child(src, out, indent + 1, Some(a));
                    }
                }
                out.push(')');
            }
            Node::CallNode { .. }
                if node
                    .as_call_node()
                    .is_some_and(|c| c.block().is_none() && c.message_loc().is_some()) =>
            {
                let c = node.as_call_node().unwrap();
                open(
                    out,
                    indent,
                    if c.is_safe_navigation() {
                        "csend"
                    } else {
                        "send"
                    },
                );
                child(src, out, indent + 1, c.receiver());
                out.push_str(&format!(" {}", sym(c.name().as_slice())));
                if let Some(a) = c.arguments() {
                    for a in a.arguments().iter() {
                        child(src, out, indent + 1, Some(a));
                    }
                }
                out.push(')');
            }
            _ => {
                // Not rebuilt: the source text stands in.
                out.push_str(&"  ".repeat(indent));
                out.push_str(&String::from_utf8_lossy(text(src, node)));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::humanize_scope;

    #[test]
    fn humanize() {
        assert_eq!(humanize_scope("A"), "A#");
        assert_eq!(humanize_scope("A::#<Class:A>"), "A.");
        assert_eq!(humanize_scope("#<Class:Object>"), "Object.");
        assert_eq!(humanize_scope("A::B::#<Class:A::B>"), "A::B.");
        assert_eq!(humanize_scope("A::#<Class:A>::B"), "A.::B#");
        assert_eq!(humanize_scope("#<Class:>"), ".");
    }
}
