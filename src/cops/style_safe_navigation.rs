//! `Style/SafeNavigation`, on a Parser-shaped view of Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks, `on_if` and `on_and`, that
//! walk receivers down from a branch and parents up from them (to the root,
//! for `each_ancestor(:send)` / `(:call)` / `(:block)`), so the file is first
//! turned into a small tree with the Parser shape of everything those walks
//! see:
//!
//! * a call with a literal block is a `block` (`numblock`/`itblock` when the
//!   target Ruby has them) whose first child is the `send`/`csend`, whose
//!   range ends before the block; `-> {}`, `super {}` and `super() {}` are
//!   blocks whose first child is no call;
//! * `(...)` and `#{...}` are `begin`; statement lists, `else`, arguments
//!   and the call of `/(?<x>.)/ =~ y` (a `match_with_lvasgn`) are
//!   transparent; `a.b, c = ...` and `a[i], c = ...` targets are sends;
//! * an `if`/`unless` that is an `in` guard is no `if`.
//!
//! Node equality (`==` in `matching_nodes?`, and the `left_args ==
//! right_args` of `matching_call_nodes?`) is Parser's structural `==`,
//! answered by lowering Prism nodes to the Parser AST (`Style/RedundantSelfAssignment`'s
//! [`parser_eq`], which gives the whole tree, unlike `util::parser_eq`);
//! `and_inside_begin?` searches the same lowering.
//!
//! Quirks reproduced: `collect_and_clauses` sorts the clauses and operators
//! of every `and` below the node that has no `block` ancestor (anywhere up
//! to the root), so nested `and`s in arguments shift the pairs (a pair with
//! an operator range on either side never matches; ties keep their input
//! order, as Ruby's sort did on every case tried); `chain_length` and
//! `unsafe_method_used?` walk to the root when the chain is a `begin`, a
//! block or a `csend` (any `send` ancestor then counts, and makes the code
//! unsafe when `Lint/SafeNavigationChain` is disabled); `nil_methods` is
//! `nil.methods` of the Ruby 3.3 process that runs upstream. A pair whose
//! "operator" is a node raises `NoMethodError` in
//! `range_with_surrounding_space`; a correction that clobbers raises
//! `Parser::ClobberingError`; both are reported as cop errors.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Location, Node};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub const COP_NAME: &str = "Style/SafeNavigation";

const MSG: &str = "Use safe navigation (`&.`) instead of checking if an object exists before \
                   calling the method.";

use super::style_redundant_self_assignment::parser_eq;
use super::util::operator_method;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SafeNavigation),
    notes: "0 diffs: spec corpus (10 configs, plus -a/-A), full corpus src+default and --only, \
            difftest --only -a/-A on the corpus; copdiff variants on the corpus \
            (ConvertCodeThatCanStartToReturnNil true, AllowedMethods [] and extended, \
            MaxChainLength 0/1/5, Convert+Max 3+Lint/SafeNavigationChain off, Ruby 3.4); \
            adversarial fixtures (JSON edits and -a/-A output) at Ruby 2.2/2.7/3.4 and every \
            option variant at both 2.7 (Parser) and 3.4 (Prism):`&&`/`and`/ternary/if/unless/!nil?/!= nil forms, comments \
            between operands, existing `&.`, setters and op-assigns, `[]`, negations, \
            block/numblock/itblock, heredoc args, `in` guards, nested `and`s, CRLF, \
            ISO-8859-1, Shift_JIS, invalid UTF-8. Quirks: mixed `and` clause lists, root-wide \
            ancestor walks, comment moves. Not reproduced: Ruby sort_by tie order (input \
            order kept).",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SafeNavigation;

#[derive(Debug, Clone)]
pub struct Config {
    convert_nil: bool,
    max_chain: f64,
    nil_methods: HashSet<Vec<u8>>,
    /// `config.cop_enabled?('Lint/SafeNavigationChain')`.
    chain_cop: bool,
    numblock: bool,
    itblock: bool,
    engine: parser_eq::Engine,
}

impl super::NativeCop for SafeNavigation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        let max_chain = match cop_config.get("MaxChainLength") {
            None => 2.0,
            Some(Value::Int(i)) => *i as f64,
            Some(Value::Float(f)) if !f.is_nan() => *f,
            Some(v) => return Err(format!("MaxChainLength {}", v.inspect())),
        };
        let nil_methods = super::util::nil_methods(cop_config, config)?;
        let target = config.target_ruby_version();
        Ok(Box::new(Config {
            convert_nil: cop_config
                .get("ConvertCodeThatCanStartToReturnNil")
                .is_some_and(Value::truthy),
            max_chain,
            nil_methods,
            chain_cop: config.cop_enabled_in_config("Lint/SafeNavigationChain"),
            numblock: target >= 2.7,
            itblock: config.it_block(),
            engine: parser_eq::Engine::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        // `on_if` and `on_and` are all the cop has: nothing to build for
        // without an `if` or an `and`.
        if nodes.ids_of(Kind::AndNode).is_empty()
            && nodes.ids_of(Kind::IfNode).is_empty()
            && nodes.ids_of(Kind::UnlessNode).is_empty()
        {
            return vec![];
        }
        let mut b = Builder {
            nodes: vec![],
            stack: vec![],
            fwd: vec![],
            pending: HashMap::new(),
            guards: HashSet::new(),
            numblock: self.numblock,
            itblock: self.itblock,
        };
        // Replay the old walk's enter and leave hooks: every node the
        // visitor entered, in preorder, left when its subtree ends.
        let mut open: Vec<u32> = vec![];
        for (id, node) in nodes.iter() {
            while open.last().is_some_and(|&end| end <= id) {
                open.pop();
                b.leave();
            }
            if nodes.entered(id) {
                b.enter(node);
                open.push(nodes.subtree(id).end);
            }
        }
        for _ in open {
            b.leave();
        }
        if !b.nodes.iter().any(|n| matches!(n.kind, K::If | K::And)) {
            return vec![];
        }
        let path = file.path.to_string_lossy().into_owned();
        let lines = file.source.line_index();
        let mut comments = HashMap::new();
        for c in file.parse.comments() {
            let (s, mut e) = lr(c.location());
            // Prism's `# ...` ends after the CR of a CRLF; Parser's before.
            let raw = &file.source.raw;
            if e > s && raw[e - 1] == b'\r' && raw.get(e) == Some(&b'\n') {
                e -= 1;
            }
            comments.insert(lines.line_of(s), (s, e));
        }
        let mut cop = Cop {
            cfg: self,
            file,
            t: &b.nodes,
            src: &file.source.raw,
            path: path.as_bytes(),
            comments,
            vals: RefCell::new(HashMap::new()),
            begin_and: RefCell::new(HashMap::new()),
            buffer: std::cell::OnceCell::new(),
            seen: HashSet::new(),
            offenses: vec![],
        };
        for id in 0..b.nodes.len() {
            match b.nodes[id].kind {
                K::If => cop.on_if(id),
                K::And => cop.on_and(id),
                _ => {}
            }
        }
        cop.offenses
    }
}

// ---------------------------------------------------------------------------
// The Parser-shaped tree.

type Id = usize;
const NONE: Id = usize::MAX;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum K {
    Send,
    Csend,
    Block,
    Numblock,
    Itblock,
    Begin,
    And,
    Or,
    If,
    Nil,
    Other,
}

fn is_call(k: K) -> bool {
    matches!(k, K::Send | K::Csend)
}

fn is_any_block(k: K) -> bool {
    matches!(k, K::Block | K::Numblock | K::Itblock)
}

struct PN<'pr> {
    kind: K,
    start: usize,
    end: usize,
    parent: Id,
    children: Vec<Id>,
    /// The Prism node this Parser node is (for a call with a literal block,
    /// the `block`); `None` for the `send` of such a call.
    prism: Option<&'pr Node<'pr>>,
    /// The call of a `send`/`csend`.
    call: Option<CallNode<'pr>>,
    /// Sends: an explicit receiver (the first child).
    has_recv: bool,
    /// Sends: arguments in Parser's sense (`&blk` counts).
    has_args: bool,
    name: &'pr [u8],
    /// Sends: `loc.dot`.
    dot: Option<(usize, usize)>,
    /// Sends: `loc.operator` (a setter).
    setter: bool,
    /// Blocks: the `send`/`csend` child, if the block is on a call.
    send: Id,
    /// The enclosing method's anonymous parameters (for the lowering).
    fwd: u8,
}

fn lr(l: Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// Where a call's `send` ends when Prism's range includes its block.
fn call_end_without_block(c: &CallNode<'_>) -> usize {
    let mut end = c.location().start() as usize;
    for r in [c.closing_loc(), c.message_loc(), c.call_operator_loc()]
        .into_iter()
        .flatten()
    {
        end = end.max(r.end() as usize);
    }
    if let Some(a) = c.arguments() {
        end = end.max(a.location().end() as usize);
    }
    if let Some(r) = c.receiver() {
        end = end.max(r.location().end() as usize);
    }
    end
}

struct Builder<'pr> {
    nodes: Vec<PN<'pr>>,
    stack: Vec<Id>,
    fwd: Vec<u8>,
    /// `BlockNode` start offset => the `block` node made for its call.
    pending: HashMap<usize, Id>,
    /// `in` guards (`IfNode`/`UnlessNode` ranges).
    guards: HashSet<(usize, usize)>,
    numblock: bool,
    itblock: bool,
}

impl<'pr> Builder<'pr> {
    fn top(&self) -> Id {
        *self.stack.last().unwrap_or(&NONE)
    }

    fn cur_fwd(&self) -> u8 {
        *self.fwd.last().unwrap_or(&0)
    }

    fn add(&mut self, kind: K, s: usize, e: usize, prism: Option<&'pr Node<'pr>>) -> Id {
        let parent = self.top();
        let id = self.nodes.len();
        self.nodes.push(PN {
            kind,
            start: s,
            end: e,
            parent,
            children: vec![],
            prism,
            call: None,
            has_recv: false,
            has_args: false,
            name: b"",
            dot: None,
            setter: false,
            send: NONE,
            fwd: self.cur_fwd(),
        });
        if parent != NONE {
            self.nodes[parent].children.push(id);
        }
        id
    }

    fn block_kind(&self, params: Option<Node<'_>>) -> K {
        match params {
            Some(Node::NumberedParametersNode { .. }) if self.numblock => K::Numblock,
            Some(Node::ItParametersNode { .. }) if self.itblock => K::Itblock,
            _ => K::Block,
        }
    }

    fn enter_call(&mut self, node: &'pr Node<'pr>, c: CallNode<'pr>, s: usize, e: usize) -> Id {
        let kind = if c.is_safe_navigation() {
            K::Csend
        } else {
            K::Send
        };
        let id = match c.block().and_then(|b| b.as_block_node()) {
            Some(bn) => {
                let bk = self.block_kind(bn.parameters());
                let b = self.add(bk, s, e, Some(node));
                self.pending.insert(bn.location().start() as usize, b);
                self.stack.push(b);
                let id = self.add(kind, s, call_end_without_block(&c), None);
                self.stack.pop();
                self.nodes[b].send = id;
                id
            }
            None => self.add(kind, s, e, Some(node)),
        };
        let n = &mut self.nodes[id];
        n.has_recv = c.receiver().is_some();
        n.has_args = c.arguments().is_some()
            || c.block()
                .is_some_and(|b| b.as_block_argument_node().is_some());
        n.name = c.name().as_slice();
        n.dot = c.call_operator_loc().map(lr);
        n.setter = c.equal_loc().is_some();
        n.call = Some(c);
        id
    }

    /// `super` with a literal block: a `block` around the `super`.
    fn enter_super(
        &mut self,
        node: &'pr Node<'pr>,
        block: Option<Node<'pr>>,
        s: usize,
        e: usize,
    ) -> Id {
        match block.and_then(|b| b.as_block_node()) {
            Some(bn) => {
                let bk = self.block_kind(bn.parameters());
                let b = self.add(bk, s, e, Some(node));
                self.pending.insert(bn.location().start() as usize, b);
                self.stack.push(b);
                let x = self.add(K::Other, s, s, None);
                self.stack.pop();
                x
            }
            None => self.add(K::Other, s, e, Some(node)),
        }
    }

    fn enter(&mut self, node: &'pr Node<'pr>) {
        let (s, e) = lr(node.location());
        let mut fwd = self.cur_fwd();
        let id = match node {
            Node::ProgramNode { .. }
            | Node::StatementsNode { .. }
            | Node::ElseNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::ImplicitNode { .. } => self.top(),
            Node::CallNode { .. } => {
                let c = node.as_call_node().unwrap();
                self.enter_call(node, c, s, e)
            }
            Node::BlockNode { .. } => match self.pending.remove(&s) {
                Some(b) => b,
                None => self.add(K::Other, s, e, Some(node)),
            },
            Node::LambdaNode { .. } => {
                let l = node.as_lambda_node().unwrap();
                let bk = self.block_kind(l.parameters());
                self.add(bk, s, e, Some(node))
            }
            Node::SuperNode { .. } => {
                let sn = node.as_super_node().unwrap();
                self.enter_super(node, sn.block(), s, e)
            }
            Node::ForwardingSuperNode { .. } => {
                let sn = node.as_forwarding_super_node().unwrap();
                // Its block is visited without an enter: the block's
                // contents land in this node.
                let k = match sn.block() {
                    Some(bn) => self.block_kind(bn.parameters()),
                    None => K::Other,
                };
                self.add(k, s, e, Some(node))
            }
            Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. } => {
                self.add(K::Begin, s, e, Some(node))
            }
            Node::AndNode { .. } => self.add(K::And, s, e, Some(node)),
            Node::OrNode { .. } => self.add(K::Or, s, e, Some(node)),
            Node::NilNode { .. } => self.add(K::Nil, s, e, Some(node)),
            Node::IfNode { .. } | Node::UnlessNode { .. } => {
                let k = if self.guards.contains(&(s, e)) {
                    K::Other
                } else {
                    K::If
                };
                self.add(k, s, e, Some(node))
            }
            Node::InNode { .. } => {
                let p = node.as_in_node().unwrap().pattern();
                if matches!(p, Node::IfNode { .. } | Node::UnlessNode { .. }) {
                    self.guards.insert(lr(p.location()));
                }
                self.add(K::Other, s, e, Some(node))
            }
            Node::CallTargetNode { .. } => {
                let c = node.as_call_target_node().unwrap();
                let k = if c.is_safe_navigation() {
                    K::Csend
                } else {
                    K::Send
                };
                let id = self.add(k, s, e, Some(node));
                let n = &mut self.nodes[id];
                n.has_recv = true;
                n.has_args = false;
                n.name = c.name().as_slice();
                n.dot = Some(lr(c.call_operator_loc()));
                id
            }
            Node::IndexTargetNode { .. } => {
                let c = node.as_index_target_node().unwrap();
                let id = self.add(K::Send, s, e, Some(node));
                let n = &mut self.nodes[id];
                n.has_recv = true;
                n.has_args = c.arguments().is_some() || c.block().is_some();
                n.name = b"[]=";
                id
            }
            Node::DefNode { .. } => {
                fwd = parser_eq::def_forwarding(node.as_def_node().unwrap().parameters());
                self.add(K::Other, s, e, Some(node))
            }
            Node::ClassNode { .. } | Node::ModuleNode { .. } | Node::SingletonClassNode { .. } => {
                fwd = 0;
                self.add(K::Other, s, e, Some(node))
            }
            _ => self.add(K::Other, s, e, Some(node)),
        };
        self.stack.push(id);
        self.fwd.push(fwd);
    }

    fn leave(&mut self) {
        self.stack.pop();
        self.fwd.pop();
    }
}

// ---------------------------------------------------------------------------
// The cop.

/// An element of `collect_and_clauses`: a clause node or an operator range.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Item {
    N(Id),
    Op(usize, usize),
}

/// A branch of an `if` as Parser has it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Branch {
    None,
    One(Id),
    /// Several statements: a `begin`.
    Multi(usize, usize),
}

/// Why a callback stopped where upstream raises.
struct Raised {
    class: &'static str,
    message: String,
}

struct Cop<'a, 'f, 'pr> {
    cfg: &'a Config,
    file: &'a super::FileContext<'f>,
    t: &'a [PN<'pr>],
    src: &'a [u8],
    path: &'a [u8],
    /// `processed_source.comment_index`: 0-based line => comment range.
    comments: HashMap<usize, (usize, usize)>,
    vals: RefCell<HashMap<Id, Rc<parser_eq::Val>>>,
    begin_and: RefCell<HashMap<Id, bool>>,
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// rubocop-ast's class for a Parser node type (`NODE_MAP`), for error
/// messages.
fn node_class(ty: Option<&str>) -> &'static str {
    match ty.unwrap_or("") {
        "and" => "AndNode",
        "and_asgn" => "AndAsgnNode",
        "alias" => "AliasNode",
        "args" => "ArgsNode",
        "array" => "ArrayNode",
        "lvasgn" | "ivasgn" | "cvasgn" | "gvasgn" => "AsgnNode",
        "block" | "numblock" | "itblock" => "BlockNode",
        "break" => "BreakNode",
        "case_match" => "CaseMatchNode",
        "casgn" => "CasgnNode",
        "case" => "CaseNode",
        "class" => "ClassNode",
        "complex" => "ComplexNode",
        "const" => "ConstNode",
        "def" | "defs" => "DefNode",
        "defined?" => "DefinedNode",
        "dstr" => "DstrNode",
        "ensure" => "EnsureNode",
        "for" => "ForNode",
        "float" => "FloatNode",
        "hash" | "kwargs" => "HashNode",
        "if" => "IfNode",
        "in_pattern" => "InPatternNode",
        "int" => "IntNode",
        "irange" | "erange" => "RangeNode",
        "kwbegin" => "KeywordBeginNode",
        "kwsplat" | "forwarded_kwrestarg" => "KeywordSplatNode",
        "lambda" => "LambdaNode",
        "masgn" => "MasgnNode",
        "mlhs" => "MlhsNode",
        "module" => "ModuleNode",
        "next" => "NextNode",
        "op_asgn" => "OpAsgnNode",
        "or_asgn" => "OrAsgnNode",
        "or" => "OrNode",
        "pair" => "PairNode",
        "rational" => "RationalNode",
        "regexp" => "RegexpNode",
        "rescue" => "RescueNode",
        "resbody" => "ResbodyNode",
        "return" => "ReturnNode",
        "csend" => "CsendNode",
        "send" => "SendNode",
        "str" | "xstr" => "StrNode",
        "sclass" => "SelfClassNode",
        "super" | "zsuper" => "SuperNode",
        "sym" => "SymbolNode",
        "until" | "until_post" => "UntilNode",
        "lvar" | "ivar" | "cvar" | "gvar" => "VarNode",
        "when" => "WhenNode",
        "while" | "while_post" => "WhileNode",
        "yield" => "YieldNode",
        _ => "Node",
    }
}

impl<'a, 'pr> Cop<'a, '_, 'pr> {
    fn n(&self, id: Id) -> &PN<'pr> {
        &self.t[id]
    }

    fn parent(&self, id: Id) -> Id {
        self.t[id].parent
    }

    fn options(&self, id: Id) -> parser_eq::Options<'a> {
        parser_eq::Options {
            source: self.src,
            path: self.path,
            engine: self.cfg.engine,
            forwarding: self.t[id].fwd,
        }
    }

    /// The Parser AST of a node.
    fn val(&self, id: Id) -> Rc<parser_eq::Val> {
        if let Some(v) = self.vals.borrow().get(&id) {
            return v.clone();
        }
        let n = &self.t[id];
        let v = match (&n.prism, &n.call) {
            (Some(p), _) => parser_eq::lower(&self.options(id), p),
            (None, Some(c)) => match parser_eq::lower(&self.options(id), &c.as_node()) {
                parser_eq::Val::Node(b) if !b.children.is_empty() => b.children[0].clone(),
                v => v,
            },
            (None, None) => parser_eq::Val::Nil,
        };
        let v = Rc::new(v);
        self.vals.borrow_mut().insert(id, v.clone());
        v
    }

    /// `Node#source`, as Parser's buffer holds it.
    fn source(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.buffer.get_or_init(|| self.file.source.buffer_source()) {
            None => self.src[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        }
    }

    fn line(&self, byte: usize) -> usize {
        self.file.source.line_index().line_of(byte)
    }

    fn dot_is(&self, id: Id, text: &[u8]) -> bool {
        self.t[id].dot.is_some_and(|(s, e)| &self.src[s..e] == text)
    }

    // -- matchers --------------------------------------------------------

    /// `(send $_ {names})`: `Some(capture)` when it matches.
    fn send_unary(&self, id: Id, names: &[&[u8]]) -> Option<Option<Id>> {
        let n = self.n(id);
        if n.kind != K::Send || n.has_args || !names.contains(&n.name) {
            return None;
        }
        Some(n.has_recv.then(|| n.children[0]))
    }

    /// `(send (send $_ :nil?) :!)`.
    fn not_nil(&self, id: Id) -> Option<Option<Id>> {
        let r = self.send_unary(id, &[b"!"])??;
        self.send_unary(r, &[b"nil?"])
    }

    /// `node.receiver` (`MethodDispatchNode#receiver`, or `{(send $_ ...)
    /// (any_block (call $_ ...) ...)}`).
    fn receiver(&self, id: Id) -> Option<Id> {
        let n = self.n(id);
        match n.kind {
            K::Send | K::Csend => n.has_recv.then(|| n.children[0]),
            K::Block | K::Numblock | K::Itblock if n.send != NONE => self.receiver(n.send),
            _ => None,
        }
    }

    /// `matching_nodes?(left, right)` on lowered nodes.
    fn val_match(a: &parser_eq::Val, b: &parser_eq::Val) -> bool {
        use parser_eq::Val;
        if a == b {
            return true;
        }
        match (a, b) {
            (Val::Node(x), Val::Node(y))
                if matches!(x.ty, "send" | "csend") && matches!(y.ty, "send" | "csend") =>
            {
                x.children.len() >= 2
                    && y.children.len() >= 2
                    && x.children[1] == y.children[1]
                    && Self::val_match(&x.children[0], &y.children[0])
                    && x.children[2..] == y.children[2..]
            }
            _ => false,
        }
    }

    /// `matching_nodes?(left, right)`; `right` may be an operator range
    /// (never equal to a node).
    fn matching(&self, left: Option<Id>, right: Option<Item>) -> bool {
        match (left, right) {
            (None, None) => true,
            (Some(a), Some(Item::N(b))) => Self::val_match(&self.val(a), &self.val(b)),
            _ => false,
        }
    }

    /// `find_matching_receiver_invocation(method_chain, checked_variable)`.
    fn find_matching(&self, chain: Option<Id>, var: Option<Item>) -> Option<Id> {
        let mut cur = chain?;
        loop {
            let r = self.receiver(cur);
            if self.matching(r, var) {
                return r;
            }
            cur = r?;
        }
    }

    // -- offending_node? -------------------------------------------------

    fn method_called(&self, id: Id) -> bool {
        let p = self.parent(id);
        p != NONE && self.t[p].kind == K::Send
    }

    fn negated(&self, mut id: Id) -> bool {
        while self.method_called(id) {
            id = self.parent(id);
        }
        let n = self.n(id);
        n.kind == K::Send && n.name == b"!"
    }

    fn unsafe_method(&self, ternary: bool, id: Id) -> bool {
        if self.negated(id) {
            return true;
        }
        if ternary {
            return false;
        }
        self.t[id].setter || (!self.dot_is(id, b".") && !self.dot_is(id, b"&."))
    }

    fn unsafe_method_used(&self, ternary: bool, chain: Id, method: Id) -> bool {
        if self.unsafe_method(ternary, method) {
            return true;
        }
        let mut a = self.parent(method);
        while a != NONE {
            if self.t[a].kind == K::Send {
                if !self.cfg.chain_cop
                    || self.unsafe_method(ternary, a)
                    || self.cfg.nil_methods.contains(self.t[a].name)
                {
                    return true;
                }
                if a == chain {
                    return false;
                }
            }
            a = self.parent(a);
        }
        false
    }

    fn chain_length(&self, chain: Id, method: Id) -> usize {
        let mut total = 0;
        let mut a = self.parent(method);
        while a != NONE {
            if is_call(self.t[a].kind) {
                total += 1;
                if a == chain {
                    break;
                }
            }
            a = self.parent(a);
        }
        total
    }

    /// `offending_node?(node, lhs_receiver, rhs, rhs_receiver)`; `unless`
    /// and `ternary` describe `node`.
    fn offending(
        &self,
        unless: bool,
        ternary: bool,
        lhs: Option<Item>,
        rhs: Option<Id>,
        rhs_recv: Option<Id>,
    ) -> bool {
        if !self.matching(rhs_recv, lhs) {
            return false;
        }
        let (Some(rr), Some(rhs), Some(Item::N(lhs))) = (rhs_recv, rhs, lhs) else {
            return false;
        };
        if unless && !self.method_called(lhs) {
            return false;
        }
        if self.chain_length(rhs, rr) as f64 > self.cfg.max_chain {
            return false;
        }
        if self.unsafe_method_used(ternary, rhs, self.parent(rr)) {
            return false;
        }
        let r = self.n(rhs);
        !(r.kind == K::Send && r.name == b"empty?")
    }

    // -- on_if -----------------------------------------------------------

    fn branch(
        &self,
        id: Id,
        stmts: Option<ruby_prism::StatementsNode<'_>>,
        at: &mut usize,
    ) -> Branch {
        let Some(st) = stmts else { return Branch::None };
        let count = st.body().iter().count();
        let first = *at;
        *at += count;
        match count {
            0 => Branch::None,
            1 => Branch::One(self.t[id].children[first]),
            _ => {
                let (s, e) = lr(st.location());
                Branch::Multi(s, e)
            }
        }
    }

    fn on_if(&mut self, id: Id) {
        let node = self.t[id].prism.as_ref().unwrap();
        let (cond, c1, c2, ternary, unless);
        if let Some(n) = node.as_if_node() {
            // `else?` (an `else` or `elsif`; a ternary has no `else` loc)
            // and `elsif?`.
            ternary = n.if_keyword_loc().is_none();
            if (n.subsequent().is_some() && !ternary)
                || n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif")
            {
                return;
            }
            let mut at = 1;
            c1 = self.branch(id, n.statements(), &mut at);
            c2 = match n.subsequent() {
                Some(Node::ElseNode { .. }) => {
                    let el = n.subsequent().unwrap().as_else_node().unwrap();
                    self.branch(id, el.statements(), &mut at)
                }
                Some(_) => Branch::One(self.t[id].children[at]),
                None => Branch::None,
            };
            unless = false;
        } else {
            let n = node.as_unless_node().unwrap();
            if n.else_clause().is_some() {
                return;
            }
            ternary = false;
            unless = true;
            let mut at = 1;
            c1 = Branch::None;
            c2 = self.branch(id, n.statements(), &mut at);
        }
        cond = self.t[id].children[0];
        let is_nil = |b: Branch| matches!(b, Branch::One(x) if self.t[x].kind == K::Nil);
        // The candidate patterns: (checked variable, method chain).
        let parts: Option<(Option<Id>, Branch)> = if ternary {
            if let Some(cap) = self.send_unary(cond, &[b"nil?", b"!"])
                && is_nil(c1)
            {
                Some((cap, c2))
            } else if let Some(cap) = self.not_nil(cond)
                && is_nil(c2)
            {
                Some((cap, c1))
            } else if is_nil(c2) {
                Some((Some(cond), c1))
            } else {
                None
            }
        } else if c1 == Branch::None {
            let cap = self
                .send_unary(cond, &[b"nil?", b"!"])
                .unwrap_or(Some(cond));
            Some((cap, c2))
        } else if c2 == Branch::None {
            Some((self.not_nil(cond).unwrap_or(Some(cond)), c1))
        } else {
            None
        };
        let (var, chain) = parts.unwrap_or((None, Branch::None));
        let chain = match chain {
            Branch::One(x) => Some(x),
            _ => None,
        };
        let var = var.map(Item::N);
        let receiver = self.find_matching(chain, var);
        if !self.offending(unless, ternary, var, chain, receiver) {
            return;
        }
        let (Some(receiver), Some(chain), Some(Item::N(var))) = (receiver, chain, var) else {
            return;
        };
        // `extract_if_body` is the chain here.
        let body = chain;
        let method_call = self.parent(receiver);
        if self.dotless_operator_call(method_call) || self.dot_is(method_call, b"::") {
            return;
        }
        let n = self.n(id);
        let (ns, ne) = (n.start, n.end);
        let (bs, be) = (self.t[body].start, self.t[body].end);
        let mut c = Corrector::new(self.src.len());
        let built = (|| -> Result<(), crate::corrector::CorrectorError> {
            c.remove(ns, bs)?;
            c.remove(be, ne)?;
            if self.t[var].kind == K::Csend {
                let text = self.source(self.t[var].start, self.t[var].end);
                c.replace(self.t[receiver].start, self.t[receiver].end, text)?;
            }
            if !self.dot_is(method_call, b"&.")
                && let Some((ds, de)) = self.t[method_call].dot
            {
                c.insert_before(ds, de, b"&".to_vec())?;
            }
            self.handle_comments(&mut c, id, body)?;
            self.add_safe_nav(&mut c, method_call, body)
        })();
        self.report(id, (ns, ne), built.map(|_| Some(c)));
    }

    fn dotless_operator_method(&self, id: Id) -> bool {
        let n = self.n(id);
        if n.dot.is_some() {
            return false;
        }
        n.name == b"[]" || n.name == b"[]=" || operator_method(n.name)
    }

    fn dotless_operator_call(&self, mut id: Id) -> bool {
        if self.dotless_operator_method(id) {
            return true;
        }
        while self.method_called(id) {
            id = self.parent(id);
        }
        self.dotless_operator_method(id)
    }

    // -- corrections -----------------------------------------------------

    /// `node.child_nodes` of an `if` or `and`, as line ranges.
    fn child_lines(&self, id: Id) -> Vec<(usize, usize)> {
        let n = self.n(id);
        let node = n.prism.as_ref().unwrap();
        let lines = |s: usize, e: usize| (self.line(s), self.line(e));
        let of = |x: Id| lines(self.t[x].start, self.t[x].end);
        let mut out = vec![of(n.children[0])];
        match node {
            Node::AndNode { .. } => out.push(of(n.children[1])),
            Node::IfNode { .. } => {
                let i = node.as_if_node().unwrap();
                let mut at = 1;
                for b in [
                    self.branch(id, i.statements(), &mut at),
                    match i.subsequent() {
                        Some(Node::ElseNode { .. }) => {
                            let el = i.subsequent().unwrap().as_else_node().unwrap();
                            self.branch(id, el.statements(), &mut at)
                        }
                        Some(_) => Branch::One(n.children[at]),
                        None => Branch::None,
                    },
                ] {
                    match b {
                        Branch::One(x) => out.push(of(x)),
                        Branch::Multi(s, e) => out.push(lines(s, e)),
                        Branch::None => {}
                    }
                }
            }
            _ => {
                let u = node.as_unless_node().unwrap();
                let mut at = 1;
                match self.branch(id, u.statements(), &mut at) {
                    Branch::One(x) => out.push(of(x)),
                    Branch::Multi(s, e) => out.push(lines(s, e)),
                    Branch::None => {}
                }
            }
        }
        out
    }

    /// `handle_comments(corrector, node, method_call)`.
    fn handle_comments(
        &self,
        c: &mut Corrector,
        node: Id,
        before: Id,
    ) -> Result<(), crate::corrector::CorrectorError> {
        let n = self.n(node);
        let mut begin = self.line(n.start);
        let end = self.line(n.end);
        let mut ranges = vec![];
        for (first, last) in self.child_lines(node) {
            ranges.push((begin, first));
            begin = last;
        }
        ranges.push((begin, end));
        let mut texts: Vec<Vec<u8>> = vec![];
        for (a, b) in ranges {
            for l in a..b {
                if let Some(&(s, e)) = self.comments.get(&l) {
                    texts.push(self.source(s, e));
                }
            }
        }
        if texts.is_empty() {
            return Ok(());
        }
        let mut text = texts.join(&b"\n"[..]);
        text.push(b'\n');
        let b = self.n(before);
        c.insert_before(b.start, b.end, text)
    }

    /// `add_safe_nav_to_all_methods_in_chain(corrector, start_method,
    /// method_chain)`.
    fn add_safe_nav(
        &self,
        c: &mut Corrector,
        start: Id,
        chain: Id,
    ) -> Result<(), crate::corrector::CorrectorError> {
        let mut a = self.parent(start);
        while a != NONE {
            let k = self.t[a].kind;
            if !is_call(k) && !is_any_block(k) {
                break;
            }
            if k == K::Send && !operator_method(self.t[a].name) {
                if let Some((ds, de)) = self.t[a].dot {
                    c.insert_before(ds, de, b"&".to_vec())?;
                }
                if a == chain {
                    break;
                }
            }
            a = self.parent(a);
        }
        Ok(())
    }

    /// `report_offense`'s `add_offense`: `corrector` is `None` when the
    /// block corrects nothing, `Err` when it raises.
    fn report(
        &mut self,
        node: Id,
        range: (usize, usize),
        corrector: Result<Option<Corrector>, crate::corrector::CorrectorError>,
    ) -> bool {
        if !self.seen.insert(range) {
            return true;
        }
        let enabled = self.file.enabled_lines(COP_NAME, range.0, range.1);
        let corrector = match corrector {
            Ok(c) => c.filter(|c| !c.is_empty()),
            Err(_) if enabled => {
                self.raise(
                    node,
                    Raised {
                        class: "Parser::ClobberingError",
                        message: "Parser::Source::TreeRewriter detected clobbering".into(),
                    },
                );
                return false;
            }
            Err(_) => None,
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: range.0,
            end: range.1,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
        true
    }

    fn raise(&self, node: Id, e: Raised) {
        let (line, col) = self.file.source.line_index().line_col(self.t[node].start);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(col as u64),
            class: e.class.into(),
            message: e.message,
        });
    }

    // -- on_and ----------------------------------------------------------

    /// `and_inside_begin?`: a `begin` whose first child is an `and`, at or
    /// below the node.
    fn and_inside_begin(&self, id: Id) -> bool {
        if let Some(&b) = self.begin_and.borrow().get(&id) {
            return b;
        }
        fn search(v: &parser_eq::Val) -> bool {
            let parser_eq::Val::Node(p) = v else {
                return false;
            };
            (p.ty == "begin" && p.children.first().and_then(|c| c.ty()) == Some("and"))
                || p.children.iter().any(search)
        }
        let b = search(&self.val(id));
        self.begin_and.borrow_mut().insert(id, b);
        b
    }

    fn and_parts(&self, id: Id, out: &mut Vec<Item>) {
        let n = self.n(id);
        let op = node_and_op(n.prism.as_ref().unwrap());
        out.push(Item::Op(op.0, op.1));
        let (lhs, rhs) = (n.children[0], n.children[1]);
        if !self.and_inside_begin(rhs) {
            out.push(Item::N(rhs));
        }
        if self.t[lhs].kind != K::And && !self.and_inside_begin(lhs) {
            out.push(Item::N(lhs));
        }
    }

    fn has_block_ancestor(&self, id: Id) -> bool {
        let mut a = self.parent(id);
        while a != NONE {
            if self.t[a].kind == K::Block {
                return true;
            }
            a = self.parent(a);
        }
        false
    }

    fn collect_and_clauses(&self, id: Id) -> Vec<Item> {
        let mut items = vec![];
        self.and_parts(id, &mut items);
        let mut stack: Vec<Id> = self.t[id].children.iter().rev().copied().collect();
        while let Some(d) = stack.pop() {
            if self.t[d].kind == K::And && !self.has_block_ancestor(d) {
                self.and_parts(d, &mut items);
            }
            stack.extend(self.t[d].children.iter().rev());
        }
        items.sort_by_key(|it| match *it {
            Item::N(x) => self.t[x].start,
            Item::Op(s, _) => s,
        });
        items
    }

    /// `strip_begin(node)`: `{ (begin $!begin) $!(begin) }`.
    fn strip_begin(&self, id: Id) -> Option<Id> {
        let n = self.n(id);
        if n.kind == K::Begin {
            if n.children.len() == 1 && self.t[n.children[0]].kind != K::Begin {
                return Some(n.children[0]);
            }
            if n.children.is_empty() {
                return None;
            }
        }
        Some(id)
    }

    /// `range_with_surrounding_space(range:, side: :right)`.
    fn space_right(&self, begin: usize, end: usize) -> (usize, usize) {
        let s = self.src;
        let mut e = end;
        while e < s.len() && matches!(s[e], b' ' | b'\t') {
            e += 1;
        }
        loop {
            if e < s.len() && s[e] == b'\n' {
                e += 1;
            } else if e + 1 < s.len() && s[e] == b'\r' && s[e + 1] == b'\n' {
                e += 2;
            } else {
                break;
            }
        }
        (begin, e)
    }

    /// `and_with_rhs_or?(node)`: `(and _ {or (begin or)})`.
    fn and_with_rhs_or(&self, id: Id) -> bool {
        let rhs = self.n(self.t[id].children[1]);
        rhs.kind == K::Or
            || (rhs.kind == K::Begin
                && rhs.children.len() == 1
                && self.t[rhs.children[0]].kind == K::Or)
    }

    fn on_and(&mut self, id: Id) {
        let items = self.collect_and_clauses(id);
        let slices: Vec<&[Item]> = items.chunks(2).collect();
        let mut ignored = false;
        for w in slices.windows(2) {
            let (lhs, lhs_op, rhs) = (w[0][0], w[0][1], w[1][0]);
            let lhs_nn = match lhs {
                Item::N(x) => self.not_nil(x).flatten(),
                Item::Op(..) => None,
            };
            let lhs_receiver = match lhs_nn {
                Some(x) => Item::N(x),
                None => lhs,
            };
            let rhs_node = match rhs {
                Item::N(x) => Some(x),
                Item::Op(..) => None,
            };
            let rhs_receiver = self.find_matching(
                rhs_node.and_then(|r| self.strip_begin(r)),
                Some(lhs_receiver),
            );
            if !self.cfg.convert_nil && lhs_nn.is_some() {
                continue;
            }
            if !self.offending(false, false, Some(lhs_receiver), rhs_node, rhs_receiver) {
                continue;
            }
            let (Item::N(lhs), Some(rhs), Some(rhs_receiver), Item::N(lhs_receiver)) =
                (lhs, rhs_node, rhs_receiver, lhs_receiver)
            else {
                continue;
            };
            let (ls, le) = (self.t[lhs].start, self.t[lhs].end);
            let rem1 = self.space_right(ls, le);
            let rem2 = match lhs_op {
                Item::Op(s, e) => self.space_right(s, e),
                Item::N(x) => {
                    let ty = self.val(x).ty();
                    self.raise(
                        id,
                        Raised {
                            class: "NoMethodError",
                            message: format!(
                                "undefined method `begin_pos' for an instance of RuboCop::AST::{}",
                                node_class(ty)
                            ),
                        },
                    );
                    return;
                }
            };
            let range = (ls, self.t[rhs].end);
            let corrector = if ignored || self.and_with_rhs_or(id) {
                Ok(None)
            } else {
                let mut c = Corrector::new(self.src.len());
                let built = (|| -> Result<(), crate::corrector::CorrectorError> {
                    c.remove(rem1.0, rem1.1)?;
                    c.remove(rem2.0, rem2.1)?;
                    let text = self.source(self.t[lhs_receiver].start, self.t[lhs_receiver].end);
                    c.replace(self.t[rhs_receiver].start, self.t[rhs_receiver].end, text)?;
                    self.handle_comments(&mut c, id, rhs)?;
                    self.add_safe_nav(&mut c, rhs_receiver, rhs)
                })();
                built.map(|_| Some(c))
            };
            if !self.report(id, range, corrector) {
                return;
            }
            ignored = true;
        }
    }
}

fn node_and_op(node: &Node<'_>) -> (usize, usize) {
    lr(node.as_and_node().unwrap().operator_loc())
}
