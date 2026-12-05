//! `Lint/RedundantSafeNavigation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks:
//!
//! * `on_csend`: with `InferNonNilReceiver`, `Lint::Utils::NilReceiverChecker`
//!   walks the Parser tree around the receiver (parents, left siblings and a
//!   few kinds of children) for a `send` on an equal receiver whose method is
//!   not a nil method; if one is found the `&.` is reported with
//!   `MSG_NON_NIL`. Otherwise `&.` is reported unless the receiver may be
//!   nil: a camel-case constant, `self` or a non-`nil` literal never is; a
//!   call of `to_s`/`to_i`/`to_f`/`to_a`/`to_h` never is; any other receiver
//!   only offends for an `AllowedMethods` method whose `csend` is a
//!   condition, an `and`/`or` operand or the receiver of `!` (and not for
//!   `respond_to?(<nil method>)`).
//! * `on_or`: `foo&.to_h || {}` and friends (`MSG_LITERAL`).
//!
//! The checker needs Parser's parents, child order and sibling positions, so
//! the file's Prism tree is rebuilt as a Parser-shaped tree (`Tree`), each
//! node keeping the Prism node it stands for. Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = CallNode (`&.` = `is_safe_navigation`); its children
//!   are the receiver and the arguments, a `&blk` BlockArgumentNode last. A
//!   call with a literal BlockNode is a `block` (`numblock`/`itblock`) whose
//!   children are the call (as a `send`), the parameters and the body.
//!   `super`/`zsuper` with a block and LambdaNode (`->`) are `block`s too.
//!   Operator- and multiple-assignment targets (`a&.b += 1`, `a&.b, c = ...`:
//!   Call*WriteNode, CallTargetNode, Index*Node) hold a Parser `send`/`csend`
//!   rebuilt from the Prism node (`op_asgn (csend a :b) ...`).
//! * `begin` = a StatementsNode of more than one statement (one statement is
//!   that statement), a ParenthesesNode, an EmbeddedStatementsNode (`#{}`).
//!   A BeginNode with `begin` is a `kwbegin` of its statements, or of the
//!   `rescue`/`ensure` it holds; one without it (an implicit `def`/block
//!   body) is that `rescue`/`ensure` itself. `rescue` = (body, resbodies,
//!   else), `ensure` = (body, ensure body; `branch` the latter), RescueNode
//!   = `resbody`, RescueModifierNode = `rescue` of (expression, `resbody`).
//! * `if` = IfNode (ternary, modifier, `elsif` chained as the `else` branch;
//!   `elsif?` = an `elsif` keyword); UnlessNode = `if` with the branches
//!   swapped (its body is the `else_branch`).
//! * `case`/`when`, `case_match`/`in_pattern` (an `else` without a body is an
//!   `empty_else` node), `while`/`until` (`*_post` for `begin...end while`).
//! * `pair` = AssocNode (`{x:}`'s ImplicitNode is its value), `masgn` =
//!   (`mlhs`, value), `lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/`casgn` = the
//!   variable and constant writes (their `expression` the value), `def`,
//!   `defs`, `class`, `module`, `sclass` the scope nodes.
//! * Other nodes keep their Prism children in Prism's (source) order;
//!   ArgumentsNode is spliced into its parent.
//! * Node equality (`==`) is `util::parser_sexp`; a ruby < 3.4 `it` (Prism's
//!   ItLocalVariableReadNode) compares as `(send nil :it)`. `binding_name`
//!   is a local variable, `it` (either parse) or a bare `it` call.
//! * `NIL_METHODS` is `nil.methods` when the cop's file loads (Ruby 3.3.6,
//!   with the json and psych RuboCop loads); plugins load later and do not
//!   change it.

use super::mixins::allowed_methods::AllowedMethods;
use super::util::{offense, parser_sexp, signed_numeric};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, Visit};
use std::cell::OnceCell;
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/RedundantSafeNavigation";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantSafeNavigation),
    notes: "AllowedMethods, InferNonNilReceiver on/off, AdditionalNilMethods, Ruby 3.4 `it`, -a/-A",
};

const MSG: &str = "Redundant safe navigation detected, use `.` instead.";
const MSG_LITERAL: &str = "Redundant safe navigation with default literal detected.";
const MSG_NON_NIL: &str = "Redundant safe navigation on non-nil receiver (detected by analyzing \
                           previous code/method invocations).";

/// `nil.methods` when the cop is loaded (both `NIL_METHODS` constants; the
/// checker's adds `!`, already in it).
const NIL_METHODS: &str = "\
    ! != !~ & <=> == === =~ ^ __id__ __send__ class clone define_singleton_method display \
    dup enum_for eql? equal? extend freeze frozen? hash inspect instance_eval instance_exec \
    instance_of? instance_variable_defined? instance_variable_get instance_variable_set \
    instance_variables is_a? itself kind_of? method methods nil? object_id private_methods \
    protected_methods public_method public_methods public_send rationalize \
    remove_instance_variable respond_to? send singleton_class singleton_method \
    singleton_methods tap then to_a to_c to_enum to_f to_h to_i to_json to_r to_s to_yaml \
    yield_self |";

const GUARANTEED_INSTANCE_METHODS: &[&[u8]] = &[b"to_s", b"to_i", b"to_f", b"to_a", b"to_h"];

fn nil_method(name: &[u8]) -> bool {
    NIL_METHODS.split_whitespace().any(|m| m.as_bytes() == name)
}

pub struct RedundantSafeNavigation;

struct Cfg {
    allowed: AllowedMethods,
    infer: bool,
    additional_nil_methods: HashSet<Vec<u8>>,
    ruby34: bool,
    prism_engine: bool,
    whitequark: bool,
}

impl super::NativeCop for RedundantSafeNavigation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allowed = AllowedMethods::from_config(cop_config)?;
        let infer = cop_config
            .get("InferNonNilReceiver")
            .is_some_and(Value::truthy);
        let mut additional_nil_methods = HashSet::new();
        if infer {
            // `Array(cop_config.fetch('AdditionalNilMethods', []).map(&:to_sym))`.
            match cop_config.get("AdditionalNilMethods") {
                None => {}
                Some(Value::Array(items)) => {
                    for v in items.iter() {
                        match v {
                            Value::Str(s) | Value::Sym(s) => {
                                additional_nil_methods.insert(s.as_bytes().to_vec());
                            }
                            other => {
                                return Err(format!("AdditionalNilMethods: {}", other.inspect()));
                            }
                        }
                    }
                }
                Some(Value::Hash(h)) if h.is_empty() => {}
                Some(other) => return Err(format!("AdditionalNilMethods: {}", other.inspect())),
            }
        }
        Ok(Box::new(Cfg {
            allowed,
            infer,
            additional_nil_methods,
            ruby34: config.target_ruby_version() >= 3.4,
            prism_engine: config.parser_engine() == "parser_prism",
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw;
        // Every offense needs a `&.`.
        if !src.windows(2).any(|w| w == b"&.") {
            return vec![];
        }
        let mut b = Builder {
            nodes: vec![],
            ruby34: self.ruby34,
        };
        let root = b.program(file.parse.node());
        let tree = Tree {
            src,
            sexps: (0..b.nodes.len()).map(|_| OnceCell::new()).collect(),
            nodes: b.nodes,
            ruby34: self.ruby34,
        };
        let _ = root;
        let mut out = vec![];
        let mut seen = HashSet::new();
        for i in 0..tree.nodes.len() {
            match &tree.nodes[i].kind {
                Kind::Send { csend: true, .. } => self.on_csend(&tree, i, &mut out, &mut seen),
                Kind::Logic { or: true, .. } => self.on_or(&tree, i, &mut out, &mut seen),
                _ => {}
            }
        }
        out
    }
}

fn edit(begin: usize, end: usize, text: &str) -> Edit {
    Edit {
        begin,
        end,
        replacement: text.as_bytes().to_vec(),
        replacement_json: None,
    }
}

impl Cfg {
    fn add(
        &self,
        out: &mut Vec<Offense>,
        seen: &mut HashSet<(usize, usize)>,
        msg: &str,
        range: (usize, usize),
        edits: Vec<Edit>,
    ) {
        if seen.insert(range) {
            out.push(offense(
                COP_NAME,
                Severity::Warning,
                msg.to_string(),
                range.0,
                range.1,
                Some(edits),
            ));
        }
    }

    fn on_csend(
        &self,
        t: &Tree<'_, '_>,
        i: usize,
        out: &mut Vec<Offense>,
        seen: &mut HashSet<(usize, usize)>,
    ) {
        let Kind::Send {
            recv: Some(recv),
            dot: Some(dot),
            ..
        } = &t.nodes[i].kind
        else {
            return;
        };
        let (recv, dot) = (*recv, *dot);
        if self.infer {
            let mut checker = Checker::new(t, recv, &self.additional_nil_methods);
            if checker.cant_be_nil() {
                self.add(out, seen, MSG_NON_NIL, dot, vec![edit(dot.0, dot.1, ".")]);
                return;
            }
        }
        if self.guarded_by_nil_receiver(t, i, recv) {
            return;
        }
        self.add(out, seen, MSG, dot, vec![edit(dot.0, dot.1, ".")]);
    }

    fn guarded_by_nil_receiver(&self, t: &Tree<'_, '_>, node: usize, recv: usize) -> bool {
        if assume_receiver_instance_exists(t, recv) {
            return false;
        }
        let guaranteed = guaranteed_instance(t, recv);
        if !guaranteed && !self.check(t, node) {
            return true;
        }
        respond_to_nil_method(t, node) && !guaranteed
    }

    fn check(&self, t: &Tree<'_, '_>, node: usize) -> bool {
        let Kind::Send { name, .. } = &t.nodes[node].kind else {
            return false;
        };
        let Ok(name) = std::str::from_utf8(name) else {
            return false;
        };
        if !self.allowed.allowed_method(name) {
            return false;
        }
        let Some(parent) = t.nodes[node].parent else {
            return false;
        };
        let condition = match &t.nodes[parent].kind {
            Kind::If { cond, .. } => Some(*cond),
            Kind::Case { cond, .. } | Kind::Loop { cond, .. } => *cond,
            _ => None,
        };
        if matches!(
            t.nodes[parent].kind,
            Kind::If { .. } | Kind::Case { .. } | Kind::Loop { .. }
        ) && condition.is_some_and(|c| t.eq(c, node))
        {
            return true;
        }
        match &t.nodes[parent].kind {
            Kind::Logic { .. } => true,
            Kind::Send {
                csend: false,
                recv: Some(_),
                name,
                ..
            } => name == b"!",
            _ => false,
        }
    }

    fn on_or(
        &self,
        t: &Tree<'_, '_>,
        i: usize,
        out: &mut Vec<Offense>,
        seen: &mut HashSet<(usize, usize)>,
    ) {
        let Some(or) = t.nodes[i].node.as_ref().and_then(|n| n.as_or_node()) else {
            return;
        };
        let Some((dot, lhs_end)) = conversion_with_default(&or, self.prism_engine, self.whitequark)
        else {
            return;
        };
        let or_end = or.location().end() as usize;
        self.add(
            out,
            seen,
            MSG_LITERAL,
            (dot.0, or_end),
            vec![edit(dot.0, dot.1, "."), edit(lhs_end, or_end, "")],
        );
    }
}

/// `conversion_with_default?`: the `&.` of the captured `csend` and the end
/// of the `or`'s lhs. Under parser_whitequark a spaced sign folds into the
/// default literal (`- 0` is `(int 0)`, `- 0.0` is `(float -0.0)`, which is
/// `== 0.0`), where Prism has a `-@`/`+@` CallNode (`util::signed_numeric`).
fn conversion_with_default(
    or: &ruby_prism::OrNode<'_>,
    prism_engine: bool,
    whitequark: bool,
) -> Option<((usize, usize), usize)> {
    let lhs = or.left();
    let call = lhs.as_call_node()?;
    if !call.is_safe_navigation() || call.arguments().is_some() {
        return None;
    }
    let block = call.block();
    if block
        .as_ref()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return None;
    }
    let name = call.name().as_slice();
    let rhs = or.right();
    let rhs = match rhs.as_call_node().filter(|_| whitequark) {
        Some(sign) => signed_numeric(&sign).unwrap_or(rhs),
        None => rhs,
    };
    let ok = match name {
        b"to_h" => rhs
            .as_hash_node()
            .is_some_and(|h| h.elements().iter().next().is_none()),
        _ if block.is_some() => false,
        b"to_a" => rhs
            .as_array_node()
            .is_some_and(|a| a.elements().iter().next().is_none()),
        b"to_i" => rhs.as_integer_node().is_some_and(|n| {
            let v = n.value();
            let (neg, digits) = v.to_u32_digits();
            let _ = neg;
            digits.iter().all(|&d| d == 0)
        }),
        b"to_f" => rhs.as_float_node().is_some_and(|f| f.value() == 0.0),
        b"to_s" => rhs
            .as_string_node()
            .is_some_and(|s| empty_str(&s, prism_engine)),
        _ => false,
    };
    if !ok {
        return None;
    }
    let dot = call.call_operator_loc()?;
    Some((
        (dot.start() as usize, dot.end() as usize),
        lhs.location().end() as usize,
    ))
}

/// `(str empty?)`: an empty `str`. An empty heredoc or `%` literal is an
/// empty `dstr` in Parser, and so is `"\<newline>"` under `parser_prism`.
fn empty_str(s: &ruby_prism::StringNode<'_>, prism_engine: bool) -> bool {
    if !s.unescaped().is_empty() {
        return false;
    }
    let quoted = s
        .opening_loc()
        .is_some_and(|o| matches!(o.as_slice().first(), Some(b'\'' | b'"')));
    quoted && !(prism_engine && s.content_loc().as_slice().contains(&b'\n'))
}

/// `assume_receiver_instance_exists?`.
fn assume_receiver_instance_exists(t: &Tree<'_, '_>, recv: usize) -> bool {
    let Some(node) = &t.nodes[recv].node else {
        return false;
    };
    let short_name = if let Some(c) = node.as_constant_read_node() {
        Some(c.name().as_slice().to_vec())
    } else {
        node.as_constant_path_node()
            .map(|c| c.name().map_or(vec![], |n| n.as_slice().to_vec()))
    };
    if short_name.is_some_and(|name| !snake_case(&name)) {
        return true;
    }
    node.as_self_node().is_some() || truthy_literal(node)
}

/// `SNAKE_CASE = /\A[[:digit:][:upper:]_]+\z/`.
fn snake_case(name: &[u8]) -> bool {
    let Ok(s) = std::str::from_utf8(name) else {
        return false;
    };
    !s.is_empty()
        && s.chars()
            .all(|c| c == '_' || crate::unicode::is_digit(c) || crate::unicode::is_upper(c))
}

/// `literal? && !nil_type?`: rubocop-ast's literal types but `nil`.
fn truthy_literal(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::XStringNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::RegularExpressionNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::RangeNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::RationalNode { .. }
            | Node::SourceFileNode { .. }
            | Node::SourceLineNode { .. }
    )
}

/// `guaranteed_instance?`: a `send` (the call of a block) of a conversion
/// method.
fn guaranteed_instance(t: &Tree<'_, '_>, recv: usize) -> bool {
    let node = match &t.nodes[recv].kind {
        Kind::Block { send, .. } => *send,
        _ => recv,
    };
    match &t.nodes[node].kind {
        Kind::Send {
            csend: false, name, ..
        } => GUARANTEED_INSTANCE_METHODS.contains(&name.as_slice()),
        _ => false,
    }
}

/// `(csend _ :respond_to? (sym %NIL_METHODS))`.
fn respond_to_nil_method(t: &Tree<'_, '_>, node: usize) -> bool {
    let Kind::Send { name, .. } = &t.nodes[node].kind else {
        return false;
    };
    if name != b"respond_to?" {
        return false;
    }
    let args = t.args(node);
    if args.len() != 1 {
        return false;
    }
    t.nodes[args[0]]
        .node
        .as_ref()
        .and_then(|n| n.as_symbol_node())
        .is_some_and(|s| nil_method(s.unescaped()))
}

// ---------------------------------------------------------------------------
// The Parser-shaped tree.

#[derive(Debug)]
enum Kind {
    /// `send`/`csend`; `recv` is the first child when present.
    Send {
        csend: bool,
        recv: Option<usize>,
        name: Vec<u8>,
        dot: Option<(usize, usize)>,
    },
    /// `block`/`numblock`/`itblock`: the names its arguments bind and
    /// whether `arguments` is empty.
    Block {
        send: usize,
        body: Option<usize>,
        names: Vec<Vec<u8>>,
        args_empty: bool,
    },
    Begin,
    If {
        cond: usize,
        els: Option<usize>,
        elsif: bool,
        unless: bool,
    },
    /// `case` (`matching`: `case_match`).
    Case {
        cond: Option<usize>,
        matching: bool,
    },
    When {
        nconds: usize,
    },
    /// `while`/`until`/`while_post`/`until_post`.
    Loop {
        cond: Option<usize>,
    },
    /// `and`/`or`.
    Logic {
        or: bool,
        lhs: usize,
    },
    Pair {
        key: usize,
        value: usize,
    },
    /// `lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/`casgn`.
    Asgn {
        expr: Option<usize>,
    },
    /// `def`/`defs`/`class`/`module`/`sclass`.
    Scope,
    Resbody,
    Ensure {
        branch: Option<usize>,
    },
    Other,
}

struct PNode<'pr> {
    kind: Kind,
    /// The Prism node this Parser node stands for (`None` for nodes Parser
    /// adds: the `send` of a block or of an assignment target).
    node: Option<Node<'pr>>,
    parent: Option<usize>,
    kids: Vec<usize>,
    /// `binding_name`.
    bname: Option<Vec<u8>>,
}

struct Tree<'a, 'pr> {
    src: &'a [u8],
    nodes: Vec<PNode<'pr>>,
    sexps: Vec<OnceCell<Vec<u8>>>,
    ruby34: bool,
}

impl Tree<'_, '_> {
    /// Parser `==`.
    fn eq(&self, a: usize, b: usize) -> bool {
        a == b || self.sexp(a) == self.sexp(b)
    }

    fn sexp(&self, i: usize) -> &[u8] {
        self.sexps[i].get_or_init(|| {
            let n = &self.nodes[i];
            match &n.node {
                Some(node) if node.as_statements_node().is_none() => {
                    let s = parser_sexp(self.src, node);
                    if self.ruby34 {
                        s
                    } else {
                        replace_all(&s, b"(? 2:it)", b"(send nil 2:it)")
                    }
                }
                Some(_) => {
                    let mut s = b"(begin".to_vec();
                    for &k in &n.kids {
                        s.push(b' ');
                        s.extend_from_slice(self.sexp(k));
                    }
                    s.push(b')');
                    s
                }
                None => format!("(#{i})").into_bytes(),
            }
        })
    }

    /// A `send`'s arguments.
    fn args(&self, i: usize) -> &[usize] {
        match &self.nodes[i].kind {
            Kind::Send { recv: Some(_), .. } => &self.nodes[i].kids[1..],
            _ => &self.nodes[i].kids,
        }
    }

    fn parent(&self, i: usize) -> Option<usize> {
        self.nodes[i].parent
    }

    fn left_siblings(&self, i: usize) -> &[usize] {
        let Some(p) = self.nodes[i].parent else {
            return &[];
        };
        let kids = &self.nodes[p].kids;
        let idx = kids.iter().position(|&k| k == i).unwrap_or(0);
        &kids[..idx]
    }

    fn is_if(&self, i: usize) -> bool {
        matches!(self.nodes[i].kind, Kind::If { .. })
    }

    fn elsif(&self, i: usize) -> bool {
        matches!(self.nodes[i].kind, Kind::If { elsif: true, .. })
    }

    /// `else_branch?`.
    fn else_branch(&self, i: usize) -> bool {
        match self.parent(i).map(|p| &self.nodes[p].kind) {
            Some(Kind::If { els: Some(e), .. }) => self.eq(*e, i),
            _ => false,
        }
    }
}

fn replace_all(s: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        if s[i..].starts_with(from) {
            out.extend_from_slice(to);
            i += from.len();
        } else {
            out.push(s[i]);
            i += 1;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// `Lint::Utils::NilReceiverChecker`.

struct Checker<'t, 'a, 'pr> {
    t: &'t Tree<'a, 'pr>,
    receiver: usize,
    additional: &'t HashSet<Vec<u8>>,
    checked: HashSet<usize>,
    binding_name: Option<Vec<u8>>,
    binding_scope: Option<usize>,
}

impl<'t, 'a, 'pr> Checker<'t, 'a, 'pr> {
    fn new(t: &'t Tree<'a, 'pr>, receiver: usize, additional: &'t HashSet<Vec<u8>>) -> Self {
        let mut c = Checker {
            t,
            receiver,
            additional,
            checked: HashSet::new(),
            binding_name: t.nodes[receiver].bname.clone(),
            binding_scope: None,
        };
        if c.binding_name.is_some() {
            c.binding_scope = c.binding_scope_of(receiver);
        }
        c
    }

    fn cant_be_nil(&mut self) -> bool {
        self.sole_condition_of_parent_if(self.receiver) || {
            let p = self.t.parent(self.receiver);
            self.cbn(p)
        }
    }

    /// `_cant_be_nil?`.
    fn cbn(&mut self, node: Option<usize>) -> bool {
        let Some(n) = node else {
            return false;
        };
        if !self.checked.insert(n) {
            return false;
        }
        let t = self.t;
        let hit = match &t.nodes[n].kind {
            Kind::Scope => return false,
            Kind::Send {
                csend: false,
                recv,
                name,
                ..
            } => {
                if let Some(r) = *recv
                    && t.eq(r, self.receiver)
                    && self.same_binding_as_receiver(r)
                {
                    return !nil_method(name) && !self.additional.contains(name);
                }
                t.args(n).iter().any(|&a| self.cbn(Some(a))) || self.cbn(*recv)
            }
            Kind::Begin => self.cbn(t.nodes[n].kids.first().copied()),
            Kind::If { cond, .. } => self.cbn(Some(*cond)),
            Kind::Case {
                cond,
                matching: false,
            } => self.cbn(*cond),
            Kind::Logic { lhs, .. } => self.cbn(Some(*lhs)),
            Kind::Pair { key, value } => self.cbn(Some(*key)) || self.cbn(Some(*value)),
            Kind::When { nconds } => t.nodes[n].kids[..*nconds]
                .iter()
                .any(|&c| self.cbn(Some(c))),
            Kind::Asgn { expr } => self.cbn(*expr),
            _ => false,
        };
        if hit {
            return true;
        }
        if self.sequentially_reached(n) {
            for &s in t.left_siblings(n).iter().rev() {
                if self.cbn(Some(s)) {
                    return true;
                }
            }
        }
        self.cbn(t.parent(n))
    }

    fn sole_condition_of_parent_if(&self, node: usize) -> bool {
        let t = self.t;
        let mut child = node;
        let mut parent = t.parent(node);
        while let Some(mut p) = parent {
            if let Kind::If { cond, unless, .. } = &t.nodes[p].kind {
                if !*unless && child != *cond && self.non_nil_condition(*cond, node) {
                    return true;
                }
                if t.elsif(p) {
                    p = self.find_top_if(p);
                }
            } else if t.else_branch(p) {
                p = t.parent(p).expect("else branch has a parent");
            }
            child = p;
            parent = t.parent(p);
        }
        false
    }

    fn non_nil_condition(&self, condition: usize, node: usize) -> bool {
        let t = self.t;
        if t.eq(condition, node) && self.same_binding_as_receiver(condition) {
            return true;
        }
        if !matches!(t.nodes[condition].kind, Kind::Send { csend: true, .. }) {
            return false;
        }
        match self.csend_root_receiver(condition) {
            Some(root) => t.eq(root, node) && self.same_binding_as_receiver(root),
            None => false,
        }
    }

    fn same_binding_as_receiver(&self, occurrence: usize) -> bool {
        if self.binding_name.is_none() {
            return true;
        }
        self.binding_scope_of(occurrence) == self.binding_scope
    }

    fn binding_scope_of(&self, occurrence: usize) -> Option<usize> {
        let t = self.t;
        let mut node = occurrence;
        while let Some(p) = t.parent(node) {
            match &t.nodes[p].kind {
                Kind::Block {
                    body,
                    names,
                    args_empty,
                    ..
                } => {
                    if *body == Some(node) && self.block_binds_name(names, *args_empty) {
                        return Some(p);
                    }
                }
                Kind::Scope => return Some(p),
                _ => {}
            }
            node = p;
        }
        None
    }

    fn block_binds_name(&self, names: &[Vec<u8>], args_empty: bool) -> bool {
        let Some(name) = &self.binding_name else {
            return false;
        };
        names.iter().any(|n| n == name) || (name == b"it" && args_empty)
    }

    fn sequentially_reached(&self, node: usize) -> bool {
        let t = self.t;
        if matches!(t.nodes[node].kind, Kind::Resbody) {
            return false;
        }
        if let Some(p) = t.parent(node)
            && let Kind::Ensure { branch } = &t.nodes[p].kind
            && *branch == Some(node)
        {
            return false;
        }
        !t.else_branch(node) || (t.is_if(node) && !t.elsif(node))
    }

    fn find_top_if(&self, mut node: usize) -> usize {
        while self.t.elsif(node) {
            match self.t.parent(node) {
                Some(p) => node = p,
                None => break,
            }
        }
        node
    }

    fn csend_root_receiver(&self, node: usize) -> Option<usize> {
        let t = self.t;
        let Kind::Send { recv, .. } = &t.nodes[node].kind else {
            return None;
        };
        let mut receiver = (*recv)?;
        while let Kind::Send { recv: Some(r), .. } = &t.nodes[receiver].kind {
            receiver = *r;
        }
        Some(receiver)
    }
}

// ---------------------------------------------------------------------------
// Building the tree from Prism.

struct Builder<'pr> {
    nodes: Vec<PNode<'pr>>,
    ruby34: bool,
}

/// The direct child nodes of a Prism node, in Prism's order.
struct Kids<'pr> {
    depth: usize,
    out: Vec<Node<'pr>>,
}

impl<'pr> Visit<'pr> for Kids<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(node);
        }
        self.depth += 1;
    }

    fn visit_branch_node_leave(&mut self) {
        self.depth -= 1;
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(node);
        }
    }
}

fn prism_kids<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    let mut k = Kids {
        depth: 0,
        out: vec![],
    };
    k.visit(node);
    k.out
}

/// Parameter names of a block's parameters (`argument_list`).
struct ParamNames(Vec<Vec<u8>>);

impl<'pr> Visit<'pr> for ParamNames {
    fn visit_required_parameter_node(&mut self, n: &ruby_prism::RequiredParameterNode<'pr>) {
        self.0.push(n.name().as_slice().to_vec());
    }
    fn visit_optional_parameter_node(&mut self, n: &ruby_prism::OptionalParameterNode<'pr>) {
        self.0.push(n.name().as_slice().to_vec());
        ruby_prism::visit_optional_parameter_node(self, n);
    }
    fn visit_rest_parameter_node(&mut self, n: &ruby_prism::RestParameterNode<'pr>) {
        if let Some(name) = n.name() {
            self.0.push(name.as_slice().to_vec());
        }
    }
    fn visit_required_keyword_parameter_node(
        &mut self,
        n: &ruby_prism::RequiredKeywordParameterNode<'pr>,
    ) {
        self.0.push(n.name().as_slice().to_vec());
    }
    fn visit_optional_keyword_parameter_node(
        &mut self,
        n: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.0.push(n.name().as_slice().to_vec());
        ruby_prism::visit_optional_keyword_parameter_node(self, n);
    }
    fn visit_keyword_rest_parameter_node(&mut self, n: &ruby_prism::KeywordRestParameterNode<'pr>) {
        if let Some(name) = n.name() {
            self.0.push(name.as_slice().to_vec());
        }
    }
    fn visit_block_parameter_node(&mut self, n: &ruby_prism::BlockParameterNode<'pr>) {
        if let Some(name) = n.name() {
            self.0.push(name.as_slice().to_vec());
        }
    }
    fn visit_block_local_variable_node(&mut self, n: &ruby_prism::BlockLocalVariableNode<'pr>) {
        self.0.push(n.name().as_slice().to_vec());
    }
}

fn opt_loc(l: Option<ruby_prism::Location<'_>>) -> Option<(usize, usize)> {
    l.map(|l| (l.start() as usize, l.end() as usize))
}

/// A body slot (`statements`) as an optional node.
fn stmts_node<'pr>(s: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    s.map(|s| s.as_node())
}

impl<'pr> Builder<'pr> {
    fn push(&mut self, kind: Kind, node: Option<Node<'pr>>, kids: Vec<usize>) -> usize {
        let i = self.nodes.len();
        for &k in &kids {
            self.nodes[k].parent = Some(i);
        }
        self.nodes.push(PNode {
            kind,
            node,
            parent: None,
            kids,
            bname: None,
        });
        i
    }

    fn other(&mut self, node: Option<Node<'pr>>, kids: Vec<usize>) -> usize {
        self.push(Kind::Other, node, kids)
    }

    fn program(&mut self, node: Node<'pr>) -> Option<usize> {
        let p = node.as_program_node()?;
        self.body(Some(p.statements().as_node()))
    }

    /// A body slot: `nil`, its one statement, or a `begin`.
    fn body(&mut self, node: Option<Node<'pr>>) -> Option<usize> {
        let node = node?;
        let Some(stmts) = node.as_statements_node() else {
            return self.conv(node);
        };
        let mut body: Vec<Node<'pr>> = stmts.body().iter().collect();
        match body.len() {
            0 => None,
            1 => self.conv(body.pop().expect("one statement")),
            _ => {
                let kids = self.all(body);
                Some(self.push(Kind::Begin, Some(node), kids))
            }
        }
    }

    fn all(&mut self, nodes: impl IntoIterator<Item = Node<'pr>>) -> Vec<usize> {
        let mut v = vec![];
        for n in nodes {
            self.conv_into(n, &mut v);
        }
        v
    }

    fn opt(&mut self, node: Option<Node<'pr>>, v: &mut Vec<usize>) -> Option<usize> {
        let node = node?;
        let before = v.len();
        self.conv_into(node, v);
        (v.len() > before).then(|| v[v.len() - 1])
    }

    /// Converts `node` as a child, splicing nodes Parser does not have.
    fn conv_into(&mut self, node: Node<'pr>, v: &mut Vec<usize>) {
        if let Some(a) = node.as_arguments_node() {
            for arg in &a.arguments() {
                self.conv_into(arg, v);
            }
            return;
        }
        if let Some(i) = self.conv(node) {
            v.push(i);
        }
    }

    /// The statements of a `kwbegin` or a `begin` (spliced).
    fn stmts(&mut self, s: Option<ruby_prism::StatementsNode<'pr>>) -> Vec<usize> {
        match s {
            Some(s) => self.all(s.body().iter()),
            None => vec![],
        }
    }

    fn conv(&mut self, node: Node<'pr>) -> Option<usize> {
        if node.as_statements_node().is_some() {
            return self.body(Some(node));
        }
        if let Some(c) = node.as_call_node() {
            return Some(self.call(&c));
        }
        if let Some(p) = node.as_parentheses_node() {
            let kids = match p.body() {
                Some(b) => match b.as_statements_node() {
                    Some(s) => self.stmts(Some(s)),
                    None => self.conv(b).into_iter().collect(),
                },
                None => vec![],
            };
            return Some(self.push(Kind::Begin, Some(node), kids));
        }
        if let Some(e) = node.as_embedded_statements_node() {
            let kids = self.stmts(e.statements());
            return Some(self.push(Kind::Begin, Some(node), kids));
        }
        if let Some(e) = node.as_embedded_variable_node() {
            return self.conv(e.variable());
        }
        if let Some(i) = node.as_implicit_node() {
            return self.conv(i.value());
        }
        if let Some(s) = node.as_shareable_constant_node() {
            return self.conv(s.write());
        }
        if let Some(b) = node.as_begin_node() {
            return Some(self.begin(&b));
        }
        if let Some(i) = node.as_if_node() {
            let mut kids = vec![];
            let cond = self.opt(Some(i.predicate()), &mut kids)?;
            kids.extend(self.body(stmts_node(i.statements())));
            let els = match i.subsequent() {
                Some(s) => match s.as_else_node() {
                    Some(e) => self.body(stmts_node(e.statements())),
                    None => self.conv(s),
                },
                None => None,
            };
            kids.extend(els);
            let elsif = i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif");
            return Some(self.push(
                Kind::If {
                    cond,
                    els,
                    elsif,
                    unless: false,
                },
                Some(node),
                kids,
            ));
        }
        if let Some(u) = node.as_unless_node() {
            let mut kids = vec![];
            let cond = self.opt(Some(u.predicate()), &mut kids)?;
            let then = u
                .else_clause()
                .and_then(|e| self.body(stmts_node(e.statements())));
            kids.extend(then);
            let els = self.body(stmts_node(u.statements()));
            kids.extend(els);
            return Some(self.push(
                Kind::If {
                    cond,
                    els,
                    elsif: false,
                    unless: true,
                },
                Some(node),
                kids,
            ));
        }
        if let Some(c) = node.as_case_node() {
            let mut kids = vec![];
            let cond = self.opt(c.predicate(), &mut kids);
            for w in &c.conditions() {
                kids.extend(self.conv(w));
            }
            if let Some(e) = c.else_clause() {
                kids.extend(self.body(stmts_node(e.statements())));
            }
            return Some(self.push(
                Kind::Case {
                    cond,
                    matching: false,
                },
                Some(node),
                kids,
            ));
        }
        if let Some(c) = node.as_case_match_node() {
            let mut kids = vec![];
            let cond = self.opt(c.predicate(), &mut kids);
            for w in &c.conditions() {
                kids.extend(self.conv(w));
            }
            if let Some(e) = c.else_clause() {
                match e.statements() {
                    Some(s) => kids.extend(self.body(Some(s.as_node()))),
                    // `empty_else`
                    None => kids.push(self.other(Some(e.as_node()), vec![])),
                }
            }
            return Some(self.push(
                Kind::Case {
                    cond,
                    matching: true,
                },
                Some(node),
                kids,
            ));
        }
        if let Some(w) = node.as_when_node() {
            let mut kids = self.all(w.conditions().iter());
            let nconds = kids.len();
            kids.extend(self.body(stmts_node(w.statements())));
            return Some(self.push(Kind::When { nconds }, Some(node), kids));
        }
        if let Some(i) = node.as_in_node() {
            let pattern = i.pattern();
            let mut kids = vec![];
            // `in pat if guard`: (in_pattern pat (if_guard guard) body).
            let guard = match (pattern.as_if_node(), pattern.as_unless_node()) {
                (Some(g), _) => Some((g.statements(), g.predicate())),
                (_, Some(g)) => Some((g.statements(), g.predicate())),
                _ => None,
            };
            match guard {
                Some((stmts, pred)) => {
                    kids.extend(self.body(stmts_node(stmts)));
                    let g = self.conv(pred).into_iter().collect();
                    kids.push(self.other(None, g));
                }
                None => kids.extend(self.conv(pattern)),
            }
            kids.extend(self.body(stmts_node(i.statements())));
            return Some(self.other(Some(node), kids));
        }
        if let Some(w) = node.as_while_node() {
            let (pred, stmts) = (w.predicate(), w.statements());
            return Some(self.loop_node(node, pred, stmts));
        }
        if let Some(w) = node.as_until_node() {
            let (pred, stmts) = (w.predicate(), w.statements());
            return Some(self.loop_node(node, pred, stmts));
        }
        if let Some(a) = node.as_and_node() {
            let kids = self.all([a.left(), a.right()]);
            let lhs = *kids.first()?;
            return Some(self.push(Kind::Logic { or: false, lhs }, Some(node), kids));
        }
        if let Some(o) = node.as_or_node() {
            let kids = self.all([o.left(), o.right()]);
            let lhs = *kids.first()?;
            return Some(self.push(Kind::Logic { or: true, lhs }, Some(node), kids));
        }
        if let Some(a) = node.as_assoc_node() {
            let kids = self.all([a.key(), a.value()]);
            if kids.len() != 2 {
                return Some(self.other(Some(node), kids));
            }
            let (key, value) = (kids[0], kids[1]);
            return Some(self.push(Kind::Pair { key, value }, Some(node), kids));
        }
        if let Some(r) = node.as_rescue_modifier_node() {
            let mut kids = vec![];
            kids.extend(self.conv(r.expression()));
            let rb = self.conv(r.rescue_expression()).into_iter().collect();
            kids.push(self.push(Kind::Resbody, None, rb));
            return Some(self.other(Some(node), kids));
        }
        let value = node
            .as_local_variable_write_node()
            .map(|w| w.value())
            .or_else(|| node.as_instance_variable_write_node().map(|w| w.value()))
            .or_else(|| node.as_class_variable_write_node().map(|w| w.value()))
            .or_else(|| node.as_global_variable_write_node().map(|w| w.value()))
            .or_else(|| node.as_constant_write_node().map(|w| w.value()));
        if let Some(value) = value {
            let mut kids = vec![];
            let expr = self.opt(Some(value), &mut kids);
            return Some(self.push(Kind::Asgn { expr }, Some(node), kids));
        }
        if let Some(w) = node.as_constant_path_write_node() {
            let mut kids = vec![];
            self.opt(w.target().parent(), &mut kids);
            let expr = self.opt(Some(w.value()), &mut kids);
            return Some(self.push(Kind::Asgn { expr }, Some(node), kids));
        }
        if node.as_local_variable_target_node().is_some()
            || node.as_instance_variable_target_node().is_some()
            || node.as_class_variable_target_node().is_some()
            || node.as_global_variable_target_node().is_some()
            || node.as_constant_target_node().is_some()
        {
            return Some(self.push(Kind::Asgn { expr: None }, Some(node), vec![]));
        }
        if let Some(w) = node.as_call_operator_write_node() {
            let send = self.target_send(
                w.receiver(),
                None,
                None,
                w.is_safe_navigation(),
                w.read_name().as_slice(),
                w.call_operator_loc(),
            );
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_call_or_write_node() {
            let send = self.target_send(
                w.receiver(),
                None,
                None,
                w.is_safe_navigation(),
                w.read_name().as_slice(),
                w.call_operator_loc(),
            );
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_call_and_write_node() {
            let send = self.target_send(
                w.receiver(),
                None,
                None,
                w.is_safe_navigation(),
                w.read_name().as_slice(),
                w.call_operator_loc(),
            );
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_index_operator_write_node() {
            let send = self.target_send(
                w.receiver(),
                w.arguments(),
                w.block(),
                w.is_safe_navigation(),
                b"[]",
                w.call_operator_loc(),
            );
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_index_or_write_node() {
            let send = self.target_send(
                w.receiver(),
                w.arguments(),
                w.block(),
                w.is_safe_navigation(),
                b"[]",
                w.call_operator_loc(),
            );
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_index_and_write_node() {
            let send = self.target_send(
                w.receiver(),
                w.arguments(),
                w.block(),
                w.is_safe_navigation(),
                b"[]",
                w.call_operator_loc(),
            );
            return Some(self.op_asgn(node, send, w.value()));
        }
        if let Some(w) = node.as_call_target_node() {
            return Some(self.target_send(
                Some(w.receiver()),
                None,
                None,
                w.is_safe_navigation(),
                w.name().as_slice(),
                Some(w.call_operator_loc()),
            ));
        }
        if let Some(w) = node.as_index_target_node() {
            return Some(self.target_send(
                Some(w.receiver()),
                w.arguments(),
                w.block(),
                w.is_safe_navigation(),
                b"[]=",
                None,
            ));
        }
        if let Some(m) = node.as_multi_write_node() {
            let mut targets = self.all(m.lefts().iter());
            if let Some(r) = m.rest()
                && r.as_implicit_rest_node().is_none()
            {
                self.conv_into(r, &mut targets);
            }
            for r in &m.rights() {
                self.conv_into(r, &mut targets);
            }
            let mlhs = self.other(None, targets);
            let mut kids = vec![mlhs];
            kids.extend(self.conv(m.value()));
            return Some(self.other(Some(node), kids));
        }
        if let Some(m) = node.as_match_write_node() {
            let call = m.call();
            let mut kids = vec![];
            self.opt(call.receiver(), &mut kids);
            if let Some(a) = call.arguments() {
                self.conv_into(a.as_node(), &mut kids);
            }
            return Some(self.other(Some(node), kids));
        }
        if let Some(l) = node.as_lambda_node() {
            let send = self.other(None, vec![]);
            let (names, args_empty) = self.binds(l.parameters().as_ref());
            let mut kids = vec![send];
            self.opt(l.parameters(), &mut kids);
            let body = self.body(l.body());
            kids.extend(body);
            return Some(self.push(
                Kind::Block {
                    send,
                    body,
                    names,
                    args_empty,
                },
                Some(node),
                kids,
            ));
        }
        if let Some(s) = node.as_super_node() {
            let mut kids = vec![];
            if let Some(a) = s.arguments() {
                self.conv_into(a.as_node(), &mut kids);
            }
            if let Some(b) = s.block().filter(|b| b.as_block_argument_node().is_some()) {
                self.conv_into(b, &mut kids);
            }
            return Some(match s.block().and_then(|b| b.as_block_node()) {
                Some(b) => {
                    let sup = self.other(None, kids);
                    self.block_of(node, sup, &b)
                }
                None => self.other(Some(node), kids),
            });
        }
        if let Some(s) = node.as_forwarding_super_node() {
            return Some(match s.block() {
                Some(b) => {
                    let sup = self.other(None, vec![]);
                    self.block_of(node, sup, &b)
                }
                None => self.other(Some(node), vec![]),
            });
        }
        if let Some(d) = node.as_def_node() {
            let mut kids = vec![];
            self.opt(d.receiver(), &mut kids);
            self.opt(d.parameters().map(|p| p.as_node()), &mut kids);
            kids.extend(self.body(d.body()));
            return Some(self.push(Kind::Scope, Some(node), kids));
        }
        if let Some(c) = node.as_class_node() {
            let mut kids = vec![];
            self.opt(Some(c.constant_path()), &mut kids);
            self.opt(c.superclass(), &mut kids);
            kids.extend(self.body(c.body()));
            return Some(self.push(Kind::Scope, Some(node), kids));
        }
        if let Some(m) = node.as_module_node() {
            let mut kids = vec![];
            self.opt(Some(m.constant_path()), &mut kids);
            kids.extend(self.body(m.body()));
            return Some(self.push(Kind::Scope, Some(node), kids));
        }
        if let Some(s) = node.as_singleton_class_node() {
            let mut kids = vec![];
            self.opt(Some(s.expression()), &mut kids);
            kids.extend(self.body(s.body()));
            return Some(self.push(Kind::Scope, Some(node), kids));
        }
        if let Some(r) = node.as_rescue_node() {
            return Some(self.resbody(&r));
        }
        let bname = if let Some(l) = node.as_local_variable_read_node() {
            Some(l.name().as_slice().to_vec())
        } else if node.as_it_local_variable_read_node().is_some() {
            Some(b"it".to_vec())
        } else {
            None
        };
        if bname.is_some() {
            let i = self.other(Some(node), vec![]);
            self.nodes[i].bname = bname;
            return Some(i);
        }
        // Everything else keeps Prism's children.
        let kids_nodes = prism_kids(&node);
        let kids = self.all(kids_nodes);
        Some(self.other(Some(node), kids))
    }

    fn loop_node(
        &mut self,
        n: Node<'pr>,
        pred: Node<'pr>,
        stmts: Option<ruby_prism::StatementsNode<'pr>>,
    ) -> usize {
        let mut kids = vec![];
        let cond = self.opt(Some(pred), &mut kids);
        kids.extend(self.body(stmts_node(stmts)));
        self.push(Kind::Loop { cond }, Some(n), kids)
    }

    /// `op_asgn`/`or_asgn`/`and_asgn` of a call target and a value.
    fn op_asgn(&mut self, n: Node<'pr>, send: usize, value: Node<'pr>) -> usize {
        let mut kids = vec![send];
        kids.extend(self.conv(value));
        self.other(Some(n), kids)
    }

    /// The `send`/`csend` Parser makes of an assignment target.
    fn target_send(
        &mut self,
        receiver: Option<Node<'pr>>,
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        block: Option<ruby_prism::BlockArgumentNode<'pr>>,
        csend: bool,
        name: &[u8],
        dot: Option<ruby_prism::Location<'pr>>,
    ) -> usize {
        let mut kids = vec![];
        let recv = self.opt(receiver, &mut kids);
        if let Some(a) = args {
            self.conv_into(a.as_node(), &mut kids);
        }
        if let Some(b) = block {
            self.conv_into(b.as_node(), &mut kids);
        }
        self.push(
            Kind::Send {
                csend,
                recv,
                name: name.to_vec(),
                dot: opt_loc(dot),
            },
            None,
            kids,
        )
    }

    fn call(&mut self, c: &ruby_prism::CallNode<'pr>) -> usize {
        let mut kids = vec![];
        let recv = self.opt(c.receiver(), &mut kids);
        if let Some(a) = c.arguments() {
            self.conv_into(a.as_node(), &mut kids);
        }
        if let Some(b) = c.block().filter(|b| b.as_block_argument_node().is_some()) {
            self.conv_into(b, &mut kids);
        }
        let literal = c.block().and_then(|b| b.as_block_node());
        let bname = (recv.is_none()
            && kids.is_empty()
            && literal.is_none()
            && c.name().as_slice() == b"it")
            .then(|| b"it".to_vec());
        let send = self.push(
            Kind::Send {
                csend: c.is_safe_navigation(),
                recv,
                name: c.name().as_slice().to_vec(),
                dot: opt_loc(c.call_operator_loc()),
            },
            if literal.is_some() {
                None
            } else {
                Some(c.as_node())
            },
            kids,
        );
        self.nodes[send].bname = bname;
        match literal {
            Some(b) => self.block_of(c.as_node(), send, &b),
            None => send,
        }
    }

    /// A call (`send`, `super`, `zsuper`) with its literal block.
    fn block_of(&mut self, n: Node<'pr>, send: usize, b: &ruby_prism::BlockNode<'pr>) -> usize {
        let (names, args_empty) = self.binds(b.parameters().as_ref());
        let mut kids = vec![send];
        self.opt(b.parameters(), &mut kids);
        let body = self.body(b.body());
        kids.extend(body);
        self.push(
            Kind::Block {
                send,
                body,
                names,
                args_empty,
            },
            Some(n),
            kids,
        )
    }

    /// The names a block's parameters bind, and whether `arguments` is
    /// empty.
    fn binds(&self, params: Option<&Node<'pr>>) -> (Vec<Vec<u8>>, bool) {
        let Some(p) = params else {
            return (vec![], true);
        };
        if let Some(np) = p.as_numbered_parameters_node() {
            let names = (1..=np.maximum())
                .map(|i| format!("_{i}").into_bytes())
                .collect();
            (names, true)
        } else if p.as_it_parameters_node().is_some() {
            if self.ruby34 {
                (vec![b"it".to_vec()], true)
            } else {
                (vec![], true)
            }
        } else if let Some(bp) = p.as_block_parameters_node() {
            let mut v = ParamNames(vec![]);
            v.visit(p);
            let empty = bp.locals().iter().next().is_none()
                && bp
                    .parameters()
                    .is_none_or(|ps| prism_kids(&ps.as_node()).is_empty());
            (v.0, empty)
        } else {
            (vec![], true)
        }
    }

    /// A BeginNode: a `kwbegin`, or (implicit) its `rescue`/`ensure`.
    fn begin(&mut self, b: &ruby_prism::BeginNode<'pr>) -> usize {
        let explicit = b.begin_keyword_loc().is_some();
        let compound =
            b.rescue_clause().is_some() || b.ensure_clause().is_some() || b.else_clause().is_some();
        if explicit && !compound {
            let kids = self.stmts(b.statements());
            return self.other(Some(b.as_node()), kids);
        }
        let mut inner = self.body(stmts_node(b.statements()));
        if b.rescue_clause().is_some() || b.else_clause().is_some() {
            let mut kids: Vec<usize> = inner.into_iter().collect();
            let mut r = b.rescue_clause();
            while let Some(rc) = r {
                kids.push(self.resbody(&rc));
                r = rc.subsequent();
            }
            if let Some(e) = b.else_clause() {
                kids.extend(self.body(stmts_node(e.statements())));
            }
            inner = Some(self.other(None, kids));
        }
        if let Some(e) = b.ensure_clause() {
            let mut kids: Vec<usize> = inner.into_iter().collect();
            let branch = self.body(stmts_node(e.statements()));
            kids.extend(branch);
            inner = Some(self.push(Kind::Ensure { branch }, None, kids));
        }
        let inner = inner.expect("a compound begin has a rescue or an ensure");
        if explicit {
            self.other(Some(b.as_node()), vec![inner])
        } else {
            if self.nodes[inner].node.is_none() {
                self.nodes[inner].node = Some(b.as_node());
            }
            inner
        }
    }

    fn resbody(&mut self, r: &ruby_prism::RescueNode<'pr>) -> usize {
        let mut kids = vec![];
        let excs = self.all(r.exceptions().iter());
        if !excs.is_empty() {
            kids.push(self.other(None, excs));
        }
        self.opt(r.reference(), &mut kids);
        kids.extend(self.body(stmts_node(r.statements())));
        self.push(Kind::Resbody, None, kids)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether `src`'s first statement, an `or`, is `conversion_with_default?`.
    fn conversion(src: &str, whitequark: bool) -> bool {
        let parse = ruby_prism::parse(src.as_bytes());
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let stmt = program.statements().body().iter().next().unwrap();
        conversion_with_default(&stmt.as_or_node().unwrap(), !whitequark, whitequark).is_some()
    }

    #[test]
    fn spaced_signed_defaults_fold_under_whitequark() {
        for src in [
            "x&.to_i || - 0",
            "x&.to_i || + 0",
            "x&.to_f || - 0.0",
            "x&.to_f || + 0.0",
        ] {
            assert!(conversion(src, true), "{src}");
            assert!(!conversion(src, false), "{src}");
        }
        assert!(conversion("x&.to_i || -0", false));
        assert!(!conversion("x&.to_i || - 1", true));
        assert!(!conversion("x&.to_i || - -0", true));
    }

    #[test]
    fn snake_case_constants() {
        assert!(snake_case(b"FOO_BAR1"));
        assert!(!snake_case(b"Foo"));
    }
}
