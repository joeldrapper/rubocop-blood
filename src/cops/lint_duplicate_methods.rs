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
//! prints; [`sexp`] prints it from `Style/RedundantSelfAssignment`'s Parser
//! lowering (`parser_eq::lower`, by `ParserEngine` and target Ruby).
//!
//! Names are the source's bytes as Parser's UTF-8 buffer holds them
//! (`SourceFile::decode_bytes`), so a Latin-1 or Shift_JIS file's method
//! names print and compare as upstream's do; a quoted literal's escapes
//! keep their own bytes there (`\u00e9` UTF-8, `\xE9` a raw byte that
//! leaves the message broken UTF-8, as upstream's formatters find it). A call with a literal block
//! (`attr_reader :a do end`) has that block as a Parser ancestor of its own
//! `send`, so `parent_module_name` is nil and it defines nothing.

use super::nodes::{Id, Kind, NodeIndex};
use crate::config::{CopConfig, Value};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, DefNode, Node};
use std::collections::{HashMap, HashSet};

use super::lint_symbol_conversion::segment_value;
use super::style_redundant_self_assignment::parser_eq;

use super::util::{
    BlockKind, block_kind, is_global_const, offense, parser_args, parser_sexp, send_range,
};

pub const COP_NAME: &str = "Lint/DuplicateMethods";
pub const COP: super::Cop = super::Cop {
    native: Some(&DuplicateMethods),
    status: super::Status::Verified,
    notes: "one pass over Prism with the Parser ancestors and parents rebuilt; `def Const.x` s-expression keys from the shared Parser lowering; names transcoded like Parser's UTF-8 buffer (raw bytes in binary sources); UseProjectIndex and non-array DelegatingMethods go to the bridge. Verified 0 diffs: spec corpus (328 offenses), 5 repos own and default config, 8 option variants (ActiveSupportExtensionsEnabled, DelegatingMethods custom/empty/without AS, AllowedCrossFilePaths, TargetRubyVersion 3.4, parser_prism 3.3), stdlib and installed gems, every corpus file doubled (rails, discourse, mastodon, stdlib, gems; about 142k offenses each at 2.7, 3.4, 3.4 with AS and parser_prism 3.3), and edge files at 2.7, 3.3 (both engines) and 3.4 (alias/alias_method, attr_*, def_delegator(s), delegate to:/prefix:, visibility wrappers, self. and class << self, reopened and :: nested scopes, if/unless/case/rescue/ensure, anonymous Class/Module.new scope ids, numblock/itblock, ~@/!@ names, CRLF, BOM, Latin-1, Shift_JIS, CP1252 and EUC-JP names as transcoded UTF-8, binary-source names as raw bytes, US-ASCII and UTF-8 locales)",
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
            engine: parser_eq::Engine::from_config(config),
            delegating,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

struct Cfg {
    active_support: bool,
    /// How upstream parses, for the `defs` s-expression.
    engine: parser_eq::Engine,
    delegating: Vec<String>,
    /// Target Ruby >= 2.7: `_1` blocks are `numblock`s.
    numblock: bool,
    /// Target Ruby >= 3.4: `it` blocks are `itblock`s.
    itblock: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let path = file.config.env().smart_path(&file.path.to_string_lossy());
        let nodes = file.nodes();
        let mut w = Walker {
            cfg: self,
            src: file.source,
            path,
            nodes,
            id: 0,
            stack: Vec::with_capacity(64),
            definitions: HashMap::new(),
            rescue_scope: HashSet::new(),
            ensure_scope: HashSet::new(),
            reported: HashSet::new(),
            offenses: vec![],
        };
        for id in nodes.ids_of_any(&[Kind::DefNode, Kind::AliasMethodNode, Kind::CallNode]) {
            w.id = id;
            let node = nodes.node(id);
            if let Some(d) = node.as_def_node() {
                w.on_def(&d);
            } else if let Some(a) = node.as_alias_method_node() {
                w.on_alias(&a);
            } else if let Some(c) = node.as_call_node() {
                w.on_send(&c);
            }
        }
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
    nodes: &'a NodeIndex<'pr>,
    /// The node being visited.
    id: Id,
    /// Prism ancestors of the node being visited (and the node itself), as
    /// the old walk's stack held them: see [`Walker::load_stack`].
    stack: Vec<&'a Node<'pr>>,
    /// `@definitions`: key => start of the defining node.
    definitions: HashMap<String, usize>,
    rescue_scope: HashSet<String>,
    ensure_scope: HashSet<String>,
    reported: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A name's bytes as text, the way upstream holds them: transcoded to
/// UTF-8 when Parser's buffer re-encodes the source (Latin-1, Shift_JIS,
/// ...), else [`crate::rstring::spell`]ed, so distinct names stay distinct
/// and the message can quote a binary source's bytes exactly.
fn lossy(src: &SourceFile, b: &[u8]) -> String {
    if src.encoding().transcodes() {
        src.decode_bytes(b).into_owned()
    } else {
        crate::rstring::spell(b)
    }
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start() && la.end() == lb.end()
}

/// Parser `Node#const_name` for a Prism constant (`None` for other nodes).
fn const_name(src: &SourceFile, node: &Node<'_>) -> Option<String> {
    if let Some(c) = node.as_constant_read_node() {
        return Some(lossy(src, c.name().as_slice()));
    }
    let p = node.as_constant_path_node()?;
    let name = p
        .name()
        .map(|n| lossy(src, n.as_slice()))
        .unwrap_or_default();
    Some(match p.parent() {
        None => name,
        Some(ns) => format!("{}::{}", const_name(src, &ns).unwrap_or_default(), name),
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
fn ns_const_name(src: &SourceFile, ns: &Ns<'_>) -> Option<String> {
    match ns {
        Ns::Cbase => None,
        Ns::Node(n) => const_name(src, n),
    }
}

/// `qualified_name(enclosing, namespace, mod_name)`.
fn qualified_name(
    src: &SourceFile,
    enclosing: Option<&str>,
    namespace: Option<&Ns<'_>>,
    mod_name: &str,
) -> String {
    if enclosing != Some("Object") {
        let enclosing = enclosing.unwrap_or("");
        match namespace {
            Some(ns) => format!(
                "{enclosing}::{}::{mod_name}",
                ns_const_name(src, ns).unwrap_or_default()
            ),
            None => format!("{enclosing}::{mod_name}"),
        }
    } else if let Some(ns) = namespace {
        format!("{}::{mod_name}", ns_const_name(src, ns).unwrap_or_default())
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

/// The bytes Parser gives a `str`/`sym` literal whose Prism value is
/// `unescaped` and whose source text is `content`. In a transcoded source
/// Parser unescapes the buffer's UTF-8 text: literal characters arrive
/// transcoded, while escape output (`\u00e9`'s UTF-8, `\xE9`'s raw byte)
/// stays as it is ([`segment_value`]).
fn literal_value(src: &SourceFile, unescaped: &[u8], content: &[u8]) -> Vec<u8> {
    if src.encoding().transcodes() && !unescaped.is_ascii() {
        if content == unescaped {
            return src.decode_bytes(content).into_owned().into_bytes();
        }
        if let Some(v) = segment_value(src, content, unescaped) {
            return v;
        }
        return String::from_utf8_lossy(unescaped).into_owned().into_bytes();
    }
    unescaped.to_vec()
}

fn loc_bytes<'a>(src: &'a SourceFile, l: &ruby_prism::Location<'_>) -> &'a [u8] {
    &src.raw[l.start() as usize..l.end() as usize]
}

/// A Parser `sym`'s value, [`crate::rstring::spell`]ed.
fn sym_value(src: &SourceFile, node: &Node<'_>) -> Option<String> {
    let s = node.as_symbol_node()?;
    let v = literal_value(src, s.unescaped(), loc_bytes(src, &s.content_loc()));
    Some(crate::rstring::spell(&v))
}

impl<'pr> Walker<'pr, '_> {
    /// Fills `stack` for the node `id` with what the old walk's stack held
    /// on reaching it: the branch nodes its `visit_branch_node_enter` saw
    /// (the node itself included) plus every `StatementsNode` and
    /// `ArgumentsNode`, which it also pushed when reached through a typed
    /// field; outermost first.
    fn load_stack(&mut self) {
        let nodes = self.nodes;
        let id = self.id;
        self.stack.clear();
        if nodes.entered(id) {
            self.stack.push(nodes.node(id));
        }
        self.stack.extend(
            nodes
                .ancestors(id)
                .filter(|&a| {
                    nodes.entered(a)
                        || matches!(nodes.kind(a), Kind::StatementsNode | Kind::ArgumentsNode)
                })
                .map(|a| nodes.node(a)),
        );
        self.stack.reverse();
    }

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
        let name = lossy(self.src, &name);
        Some(match ns {
            Some(Ns::Node(n)) => {
                format!("{}::{name}", const_name(self.src, &n).unwrap_or_default())
            }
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
                    if let Some(name) = const_name(self.src, &subject) {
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
                            Some(r) => parts.push(const_name(self.src, &r)?),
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
                    return Parent::Def(d.receiver(), d.name_loc().as_slice().to_vec());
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
                Parent::Def(d.receiver(), d.name_loc().as_slice().to_vec())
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
            return Some(format!(
                "{}.{}",
                lossy(self.src, text),
                lossy(self.src, &method)
            ));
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
            let base = qualified_name(self.src, enclosing.as_deref(), None, "Object");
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
                    .then(|| format!("{}.{name}", lossy(self.src, c.name().as_slice())))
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
            Some(d) => format!("{}.{method_name}", lossy(self.src, d.name_loc().as_slice())),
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
                // The names' bytes, as upstream's `format` quotes them: a
                // binary source's bytes as #181 has them; elsewhere UTF-8 text,
                // which an escape (`"\xE9"`) can leave broken, as upstream's
                // formatters then find it.
                let bytes = crate::rstring::unspell(&method_name);
                let method = if self.src.encoding().is_binary() {
                    self.src.quote_bytes(&bytes)
                } else {
                    crate::source::Quote {
                        text: crate::rstring::spell(&bytes),
                        binary: false,
                    }
                };
                let broken =
                    !self.src.encoding().is_binary() && std::str::from_utf8(&bytes).is_err();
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
                        .with_message_state(if broken {
                            Some(crate::rstring::State {
                                enc: crate::rstring::Enc::Utf8,
                                cr: None,
                            })
                        } else {
                            method.state(crate::rstring::State::FORMATTED_BINARY)
                        }),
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
        self.load_stack();
        let upto = self.stack.len() - 1;
        if self.inside_condition(upto) {
            return;
        }
        let at = Self::def_range(d);
        let start = d.location().start() as usize;
        let name = lossy(self.src, d.name_loc().as_slice());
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
                    use std::os::unix::ffi::OsStrExt;
                    let o = parser_eq::Options {
                        source: &self.src.raw,
                        path: self.src.path.as_os_str().as_bytes(),
                        engine: self.cfg.engine,
                        forwarding: 0,
                    };
                    let whitequark = matches!(self.cfg.engine, parser_eq::Engine::Whitequark(_));
                    let text = sexp::sexp(self.src, &o, &d.as_node(), whitequark);
                    self.found_method(upto, at, start, format!("{text}.{name}"), None);
                }
            }
        } else if receiver.as_self_node().is_some() {
            if let Some(enclosing) = self.parent_module_name(upto) {
                self.found_method(upto, at, start, format!("{enclosing}.{name}"), None);
            } else if let Some(k) = self.anonymous_class_block(upto) {
                let enclosing = self.parent_module_name(k);
                let scope = qualified_name(self.src, enclosing.as_deref(), None, "Object");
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
                        self.src,
                        enclosing.as_deref(),
                        namespace.as_ref(),
                        &lossy(self.src, &mod_name),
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
        let (Some(name), Some(original)) = (
            self.alias_name(&a.new_name()),
            self.alias_name(&a.old_name()),
        ) else {
            return;
        };
        if name == original {
            return;
        }
        self.load_stack();
        let upto = self.stack.len() - 1;
        if self.inside_condition(upto) {
            return;
        }
        let loc = a.location();
        let at = (loc.start() as usize, loc.end() as usize);
        self.found_instance_method(upto, at, at.0, &name);
    }

    /// An `alias` operand's `sym` value. The Parser gem keeps a bare
    /// `~@`/`!@` as written; Prism (and its translation) names it `~`/`!`.
    fn alias_name(&self, node: &Node<'pr>) -> Option<String> {
        let s = node.as_symbol_node()?;
        if matches!(self.cfg.engine, parser_eq::Engine::Whitequark(_)) && s.opening_loc().is_none()
        {
            return Some(lossy(self.src, s.content_loc().as_slice()));
        }
        sym_value(self.src, node)
    }

    /// A Parser `sym` or `str` (`({sym str} $_)`) value.
    fn sym_or_str(&self, node: &Node<'pr>) -> Option<String> {
        if let Some(s) = sym_value(self.src, node) {
            return Some(s);
        }
        if let Some(s) = node.as_string_node() {
            let sexp = parser_sexp(&self.src.raw, node);
            return sexp.starts_with(b"(str").then(|| {
                let v = literal_value(
                    self.src,
                    s.unescaped(),
                    loc_bytes(self.src, &s.content_loc()),
                );
                crate::rstring::spell(&v)
            });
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
        // The call itself is on the stack: with a literal block it is the
        // Parser `block` around its own `send`, which upstream sees as an
        // ancestor (a `block` there makes `parent_module_name` nil).
        self.load_stack();
        let upto = self.stack.len();
        let at = send_range(c);
        let start = at.0;
        // `alias_method?`
        if method == b"alias_method"
            && args.len() == 2
            && let (Some(name), Some(original)) =
                (sym_value(self.src, &args[0]), sym_value(self.src, &args[1]))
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
                let Some(name) = sym_value(self.src, arg) else {
                    continue;
                };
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
                sym_value(self.src, &p.key()).is_some_and(|k| k == "to")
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
                sym_value(self.src, &p.key())
                    .filter(|k| k == key)
                    .map(|_| p.value())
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

/// `AST::Node#to_s` (`to_sexp`) of the Parser node, from
/// `Style/RedundantSelfAssignment`'s Parser lowering, with `inspect` for
/// the leaves (escaping non-ASCII unless `Encoding.default_external` is
/// UTF-8, the way `Symbol#inspect` and `String#inspect` do).
pub mod sexp {
    use crate::cops::style_redundant_self_assignment::parser_eq::{self, Num, Val};
    use crate::cops::style_string_literals::ValueEncoding;
    use crate::cops::util::ruby_inspect::{
        binary_inspect, sym_inspect, utf8_external, utf8_inspect,
    };
    use crate::source::SourceFile;
    use ruby_prism::{Node, Visit};
    use std::collections::HashMap;

    /// What `inspect` needs besides a value: the source, and what each
    /// `str`/`sym` literal under the node holds in Parser (by Prism value):
    /// its bytes and whether a `\u` escape forced them to UTF-8 (which the
    /// Parser gem, unlike Prism's translation, keeps in a binary source).
    struct Ctx<'a> {
        src: &'a SourceFile,
        values: HashMap<Vec<u8>, (Vec<u8>, bool)>,
        whitequark: bool,
    }

    struct Collect<'a> {
        src: &'a SourceFile,
        values: HashMap<Vec<u8>, (Vec<u8>, bool)>,
    }

    impl Collect<'_> {
        fn add(&mut self, unescaped: &[u8], content: &ruby_prism::Location<'_>, forced: bool) {
            if unescaped.is_ascii() {
                return;
            }
            let v = super::literal_value(self.src, unescaped, super::loc_bytes(self.src, content));
            self.values.entry(unescaped.to_vec()).or_insert((v, forced));
        }
    }

    impl<'pr> Visit<'pr> for Collect<'_> {
        fn visit_string_node(&mut self, n: &ruby_prism::StringNode<'pr>) {
            self.add(n.unescaped(), &n.content_loc(), n.is_forced_utf8_encoding());
        }
        fn visit_symbol_node(&mut self, n: &ruby_prism::SymbolNode<'pr>) {
            self.add(n.unescaped(), &n.content_loc(), n.is_forced_utf8_encoding());
        }
    }

    pub fn sexp(
        src: &SourceFile,
        o: &parser_eq::Options<'_>,
        node: &Node<'_>,
        whitequark: bool,
    ) -> String {
        let mut c = Collect {
            src,
            values: HashMap::new(),
        };
        c.visit(node);
        let ctx = Ctx {
            src,
            values: c.values,
            whitequark,
        };
        let v = parser_eq::lower(o, node);
        let mut out = String::new();
        write(&ctx, &v, 0, &mut out);
        out
    }

    fn write(ctx: &Ctx<'_>, v: &Val, indent: usize, out: &mut String) {
        match v {
            Val::Node(p) => {
                out.push_str(&"  ".repeat(indent));
                out.push('(');
                // `fancy_type`.
                out.push_str(&p.ty.replace('_', "-"));
                for c in &p.children {
                    if let Val::Node(_) = c {
                        out.push('\n');
                        write(ctx, c, indent + 1, out);
                    } else {
                        out.push(' ');
                        inspect(ctx, c, out);
                    }
                }
                out.push(')');
            }
            other => inspect(ctx, other, out),
        }
    }

    /// A value's bytes as Parser holds them, and whether they are a binary
    /// string: a literal's own value when one under the node has these
    /// Prism bytes, else UTF-8 (transcoded from another source encoding)
    /// or, in a binary source, raw.
    fn decoded<'a>(ctx: &'a Ctx<'_>, b: &'a [u8]) -> (std::borrow::Cow<'a, [u8]>, bool) {
        let enc = ctx.src.encoding();
        if let Some((v, forced)) = ctx.values.get(b) {
            let binary = enc.is_binary() && !(*forced && ctx.whitequark);
            return (std::borrow::Cow::Borrowed(v.as_slice()), binary);
        }
        if enc.is_binary() {
            (std::borrow::Cow::Borrowed(b), true)
        } else if !enc.transcodes() {
            // UTF-8: invalid bytes stay, for `inspect` to print as `\xNN`.
            (std::borrow::Cow::Borrowed(b), false)
        } else {
            match ctx.src.decode_bytes(b) {
                std::borrow::Cow::Borrowed(s) => (std::borrow::Cow::Borrowed(s.as_bytes()), false),
                std::borrow::Cow::Owned(s) => (std::borrow::Cow::Owned(s.into_bytes()), false),
            }
        }
    }

    fn inspect(ctx: &Ctx<'_>, v: &Val, out: &mut String) {
        let float = crate::config::value::ruby_float_to_s;
        match v {
            Val::Nil => out.push_str("nil"),
            Val::Node(_) => write(ctx, v, 0, out),
            Val::Sym(s) => {
                let (b, binary) = decoded(ctx, s);
                let enc = if binary {
                    ValueEncoding::Binary
                } else {
                    ValueEncoding::Utf8
                };
                out.push_str(&String::from_utf8_lossy(&sym_inspect(&b, enc)));
            }
            Val::Str(s) => {
                let (b, binary) = decoded(ctx, s);
                if binary {
                    out.push_str(&binary_inspect(&b));
                } else {
                    out.push_str(&utf8_inspect(&b, utf8_external()));
                }
            }
            Val::Int(i) => out.push_str(&i.to_string()),
            Val::Float(f) => out.push_str(&float(*f)),
            Val::Rational(n, d) => out.push_str(&format!("({n}/{d})")),
            Val::Complex(im) => {
                let (neg, body) = match im {
                    Num::Int(i) => {
                        let s = i.to_string();
                        match s.strip_prefix('-') {
                            Some(r) => (true, r.to_string()),
                            None => (false, s),
                        }
                    }
                    Num::Float(f) => (f.is_sign_negative(), float(f.abs())),
                    Num::Rational(n, d) => {
                        let s = n.to_string();
                        let (neg, n) = match s.strip_prefix('-') {
                            Some(r) => (true, r.to_string()),
                            None => (false, s),
                        };
                        (neg, format!("({n}/{d})*"))
                    }
                };
                let sign = if neg { '-' } else { '+' };
                out.push_str(&format!("(0{sign}{body}i)"));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};

    /// The messages for `src` under `.rubocop.yml` `options` (which must
    /// configure natively, or the runner would bridge the cop).
    fn messages(i: usize, options: &str, src: &str) -> Vec<String> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-duplicate-methods-{}-{i}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  NewCops: disable\n{options}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop = DuplicateMethods
            .configure(&config.for_badge_owned(COP_NAME), &config)
            .unwrap_or_else(|e| panic!("variant {i} bridged: {e}"));
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let out = cop
            .investigate(&file)
            .into_iter()
            .map(|o| o.message)
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        out
    }

    #[test]
    fn configures_natively() {
        let src = "class A\n  def a; end\n  def a; end\n  def b; end\n  delegate :b, to: :c\n  def x; end\n  expose :x, to: :c\nend\n";
        let a = "Method `A#a` is defined at both t.rb:2 and t.rb:3.";
        let b = "Method `A#b` is defined at both t.rb:4 and t.rb:5.";
        let x = "Method `A#x` is defined at both t.rb:6 and t.rb:7.";
        let variants: [(&str, &[&str]); 9] = [
            ("", &[a]),
            ("  TargetRubyVersion: 3.4\n", &[a]),
            (
                "  TargetRubyVersion: 3.3\n  ParserEngine: parser_prism\n",
                &[a],
            ),
            ("  ActiveSupportExtensionsEnabled: true\n", &[a, b]),
            (
                "  ActiveSupportExtensionsEnabled: true\nLint/DuplicateMethods:\n  DelegatingMethods: [delegate, expose]\n",
                &[a, b, x],
            ),
            (
                "  ActiveSupportExtensionsEnabled: true\nLint/DuplicateMethods:\n  DelegatingMethods: []\n",
                &[a],
            ),
            (
                "Lint/DuplicateMethods:\n  DelegatingMethods: [expose]\n",
                &[a],
            ),
            (
                "Lint/DuplicateMethods:\n  AllowedCrossFilePaths: ['**/*']\n",
                &[a],
            ),
            ("  UseProjectIndex: false\n", &[a]),
        ];
        for (i, (options, want)) in variants.iter().enumerate() {
            assert_eq!(messages(i, options, src), *want, "variant {i}");
        }
    }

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
