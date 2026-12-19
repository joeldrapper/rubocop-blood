//! `Style/InverseMethods`, matched on Prism's AST.
//!
//! Upstream checks every Parser `!` send (`on_send`, `!x`, `not x`, `x.!`)
//! whose receiver is a call with a receiver, a block on such a call (no
//! arguments), or a `begin` holding one such call, and every block on a
//! receiver call without arguments (`on_block`) whose body (or the last
//! statement of a `begin` body) is a negation (`!x`) or a `!=`/`!~` send.
//!
//! What Prism hides is the Parser parent, which `negated?` and
//! `keep_parentheses?` ask about. The walker records, for every node it
//! enters, which role it plays in its Parser parent ([`Ctx`]): receiver or
//! argument of a send, or the single body statement of a block or `def`
//! whose method is `!` (all of which `respond_to?(:method?)`), so both
//! questions are answered from the stack.
//!
//! The correction is built with [`Corrector`] exactly as upstream calls it;
//! the shapes where upstream's calls clobber (`(a == b).!`, `foo.any?.!`)
//! raise `Parser::ClobberingError` there, which is reproduced as a cop
//! error with no offense.

use super::util::parser_args;
use crate::config::value::{Hash, Value};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/InverseMethods";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&InverseMethods),
    notes: "zero diffs: spec corpus, rubocop spec suite, 5 repos src/default, -a/-A on the repos and the spec mini corpus; InverseMethods/InverseBlocks default, custom and extra pairs, colliding pairs (invert wins), string keys, string/integer/float/nil/true values, Safe/SafeAutoCorrect, on rails/discourse/mastodon; adversarial inputs at 2.7 and 3.4 (`!`/`not`/`.!`, numblock/`it`, `&.`, comparisons and camel-case constants, parenthesized and multi-statement bodies, `next`, nested and doubly negated blocks, `def !`, match_with_lvasgn, heredocs, CRLF, BOM, Latin-1, Shift_JIS, binary, directives, `__END__`); clobbering corrections (`(a == b).!`, `foo.any?.!`) reproduced as cop errors; `call`/`[]`/`[]=` keys and regexp/array/hash values go to the bridge",
};

const CLASS_COMPARISON_METHODS: &[&[u8]] = &[b"<=", b">=", b"<", b">"];
const SAFE_NAVIGATION_INCOMPATIBLE_METHODS: &[&[u8]] =
    &[b"<=", b">=", b"<", b">", b"any?", b"none?"];
const EQUALITY_METHODS: &[&[u8]] = &[b"==", b"!=", b"=~", b"!~", b"<=", b">=", b"<", b">"];
/// `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

pub struct InverseMethods;

struct Configured {
    /// `cop_config['InverseMethods'].merge(... .invert)`, by symbol key
    /// (only symbols can equal a method name), values as `to_s`.
    methods: HashMap<Vec<u8>, String>,
    blocks: HashMap<Vec<u8>, String>,
    correction_safe: bool,
    /// The Parser gem below 3.3 (`parser_whitequark`), whose `match_op`
    /// also takes a regexp interpolating only string literals as static.
    static_interpolation: bool,
}

/// `hash.merge(hash.invert)`, keeping the symbol keys.
fn with_inverse(
    cop_config: &crate::config::CopConfig,
    key: &str,
) -> Result<HashMap<Vec<u8>, String>, String> {
    let Some(hash) = cop_config.get(key).and_then(Value::as_hash) else {
        return Err(format!("unsupported {key}"));
    };
    let hash: &Hash = hash;
    let mut map = HashMap::new();
    let mut put = |k: &Value, v: &Value| -> Result<(), String> {
        if let Value::Sym(name) = k {
            // Selector-less or bracketed calls (`foo.()`, `foo[1]`) would need
            // shapes this port does not reproduce.
            if matches!(name.as_str(), "call" | "[]" | "[]=") {
                return Err(format!("unsupported {key} method {name}"));
            }
            if matches!(v, Value::Regexp(_) | Value::Array(_) | Value::Hash(_)) {
                return Err(format!("unsupported {key} value {}", v.inspect()));
            }
            map.insert(name.as_bytes().to_vec(), v.to_s());
        }
        Ok(())
    };
    for (k, v) in hash {
        put(k, v)?;
    }
    for (k, v) in hash {
        put(v, k)?;
    }
    Ok(map)
}

impl super::NativeCop for InverseMethods {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            methods: with_inverse(cop_config, "InverseMethods")?,
            blocks: with_inverse(cop_config, "InverseBlocks")?,
            correction_safe: truthy("Safe") && truthy("SafeAutoCorrect"),
            static_interpolation: config.parser_engine() == "parser_whitequark"
                && config.target_ruby_version() < 3.3,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if !may_offend(self, file.nodes()) {
            return vec![];
        }
        let enabled = |line0: usize| file.enabled_line(COP_NAME, line0);
        let (offenses, errors) = check(self, file.source, &file.parse.node(), &enabled);
        for e in errors {
            file.cop_error(e);
        }
        offenses
    }
}

/// Whether any call passes the checks `on_send` and `on_block` make before
/// they look at the call's context: a file without one has no offense and
/// no error, so its walk (whose context stack is intricate) is skipped.
fn may_offend(cfg: &Configured, nodes: &super::nodes::NodeIndex<'_>) -> bool {
    let candidate =
        |c: &CallNode<'_>| c.receiver().is_some() && cfg.methods.contains_key(c.name().as_slice());
    nodes.calls().any(|(_, c)| {
        let name = c.name().as_slice();
        if name == b"!"
            && let Some(recv) = c.receiver()
        {
            if let Some(m) = recv.as_call_node() {
                if candidate(&m) {
                    return true;
                }
            } else if let Some(children) = paren_children(&recv)
                && let [only] = children.as_slice()
                && let Some(m) = only.as_call_node()
                && candidate(&m)
            {
                return true;
            }
        }
        c.receiver().is_some()
            && c.arguments().is_none()
            && cfg.blocks.contains_key(name)
            && super::util::literal_block(&c).is_some()
    })
}

/// The cop's offenses on `root`, and the cop errors upstream raises;
/// `enabled` is `enabled_line?` for a 0-based line.
fn check(
    cfg: &Configured,
    source: &crate::source::SourceFile,
    root: &Node<'_>,
    enabled: &dyn Fn(usize) -> bool,
) -> (Vec<Offense>, Vec<super::CopError>) {
    let mut w = Walker {
        source,
        enabled,
        cfg,
        pending: None,
        stack: vec![],
        ignored: vec![],
        seen: HashSet::new(),
        offenses: vec![],
        errors: vec![],
    };
    w.visit(root);
    (w.offenses, w.errors)
}

/// The role of a node in its Parser parent, as far as this cop asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ctx {
    Other,
    /// The receiver of a send; `bang`: the send is `!`; `blk`: it carries a
    /// literal block (so the send's own parent is a `!` block).
    Receiver {
        bang: bool,
        blk: bool,
    },
    /// An argument of a send; `binary`: `binary_operator?(send)`.
    Arg {
        bang: bool,
        blk: bool,
        binary: bool,
    },
    /// The only body statement of a block or `def` whose method is `!`.
    BangBody,
}

impl Ctx {
    /// `negated?(node)`: the Parser parent is a node whose method is `!`.
    fn negated(self) -> bool {
        match self {
            Ctx::Receiver { bang, .. } | Ctx::Arg { bang, .. } => bang,
            Ctx::BangBody => true,
            Ctx::Other => false,
        }
    }

    /// `negated?(node.parent)` given `negated?(node)`, with `parent` the
    /// context of the Prism node holding this one.
    fn parent_negated(self, parent: Ctx) -> bool {
        match self {
            Ctx::Receiver { bang: true, blk }
            | Ctx::Arg {
                bang: true, blk, ..
            } => blk || parent.negated(),
            Ctx::BangBody => parent.negated(),
            _ => false,
        }
    }

    /// `(parent = node.parent)&.call_type? && (binary_operator?(parent) ||
    /// parent.receiver.equal?(node))`.
    fn keeps_parentheses(self) -> bool {
        match self {
            Ctx::Receiver { .. } => true,
            Ctx::Arg { binary, .. } => binary,
            _ => false,
        }
    }
}

struct Walker<'a> {
    source: &'a crate::source::SourceFile,
    enabled: &'a dyn Fn(usize) -> bool,
    cfg: &'a Configured,
    /// The context of the next node entered.
    pending: Option<Ctx>,
    /// The context of every entered node.
    stack: Vec<Ctx>,
    /// `ignore_node`d ranges.
    ignored: Vec<(usize, usize)>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
    errors: Vec<super::CopError>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn loc_range(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn is_parenthesized(call: &CallNode<'_>) -> bool {
    call.opening_loc().is_some_and(|l| l.as_slice() == b"(")
}

/// The Parser `begin` children of a parenthesized expression.
fn paren_children<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let p = node.as_parentheses_node()?;
    Some(match p.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    })
}

/// The Parser body of a block or `def`: one statement, a `begin` of
/// several, or something else (`rescue`/`ensure`).
enum Body<'pr> {
    None,
    Single(Node<'pr>),
    Begin(Vec<Node<'pr>>),
    Other,
}

fn parser_body<'pr>(body: Option<Node<'pr>>) -> Body<'pr> {
    let Some(b) = body else {
        return Body::None;
    };
    if let Some(s) = b.as_statements_node() {
        let stmts: Vec<_> = s.body().iter().collect();
        return match stmts.len() {
            0 => Body::None,
            1 => Body::Single(stmts.into_iter().next().unwrap()),
            _ => Body::Begin(stmts),
        };
    }
    if b.as_begin_node().is_some() {
        return Body::Other;
    }
    Body::Single(b)
}

/// `node.const_type? && CAMEL_CASE.match?(node.source)`.
fn camel_case_constant(node: &Node<'_>) -> bool {
    if node.as_constant_read_node().is_none() && node.as_constant_path_node().is_none() {
        return false;
    }
    let src = node.location().as_slice();
    src.windows(2)
        .any(|w| w[0].is_ascii_uppercase() && w[1].is_ascii_lowercase())
}

/// `(call ... :!)`: a negation without arguments.
fn is_bang_negation<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let c = node.as_call_node()?;
    (c.name().as_slice() == b"!" && c.arguments().is_none() && c.block().is_none()).then_some(c)
}

/// `(send (...) {:!= :!~} ...)`.
fn is_negated_comparison<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let c = node.as_call_node()?;
    (c.receiver().is_some()
        && !c.is_safe_navigation()
        && matches!(c.name().as_slice(), b"!=" | b"!~")
        && super::util::literal_block(&c).is_none())
    .then_some(c)
}

fn negation<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    is_bang_negation(node).or_else(|| is_negated_comparison(node))
}

struct HasNext(bool);

impl<'pr> Visit<'pr> for HasNext {
    fn visit_next_node(&mut self, _node: &ruby_prism::NextNode<'pr>) {
        self.0 = true;
    }
}

/// Whether `call` is Parser's `match_with_lvasgn` rather than a send:
/// `match_op` builds one for `recv =~ arg` with a static regexp literal
/// receiver, named captures or not.
fn is_match_op(call: &CallNode<'_>, static_interpolation: bool) -> bool {
    call.name().as_slice() == b"=~"
        && call.call_operator_loc().is_none()
        && call
            .receiver()
            .is_some_and(|r| super::util::static_regexp(&r, static_interpolation))
}

enum Candidate {
    Plain,
    Block,
    Paren,
}

impl<'pr> Walker<'_> {
    fn ctx(&self) -> Ctx {
        self.stack.last().copied().unwrap_or(Ctx::Other)
    }

    fn parent_ctx(&self) -> Ctx {
        let n = self.stack.len();
        if n >= 2 {
            self.stack[n - 2]
        } else {
            Ctx::Other
        }
    }

    fn visit_with(&mut self, ctx: Ctx, node: &Node<'pr>) {
        self.pending = Some(ctx);
        self.visit(node);
        self.pending = None;
    }

    fn is_ignored(&self, (b, e): (usize, usize)) -> bool {
        self.ignored.iter().any(|&(ib, ie)| ib <= b && ie >= e)
    }

    fn add(
        &mut self,
        message: String,
        (begin, end): (usize, usize),
        correction: Result<Corrector, ()>,
        error_at: usize,
    ) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        let src = self.source;
        let line0 = super::util::line0(src, begin);
        let enabled = (self.enabled)(line0);
        let corrector = match correction {
            Ok(c) => Some(c),
            Err(()) if enabled => {
                self.errors.push(super::CopError {
                    cop: COP_NAME,
                    line: Some(super::util::line0(src, error_at) as u64 + 1),
                    column: Some(super::util::column(src, error_at) as u64),
                    class: "Parser::ClobberingError".into(),
                    message: "Parser::Source::TreeRewriter detected clobbering".into(),
                });
                return;
            }
            Err(()) => None,
        };
        let edits = corrector.as_ref().map(|_| vec![]);
        let mut o =
            super::util::offense(COP_NAME, Severity::Convention, message, begin, end, edits);
        o.corrector = corrector;
        o.correction_safe = self.cfg.correction_safe;
        self.offenses.push(o);
    }

    fn on_send(&mut self, node: &CallNode<'pr>, ctx: Ctx) {
        let Some(recv) = node.receiver() else {
            return;
        };
        let (method_call, kind) = if let Some(c) = recv.as_call_node() {
            if c.receiver().is_none() || is_match_op(&c, self.cfg.static_interpolation) {
                return;
            }
            if super::util::literal_block(&c).is_some() {
                if c.arguments().is_some() {
                    return;
                }
                (c, Candidate::Block)
            } else {
                (c, Candidate::Plain)
            }
        } else if let Some(children) = paren_children(&recv) {
            let [only] = children.as_slice() else {
                return;
            };
            let Some(c) = only.as_call_node() else {
                return;
            };
            if c.receiver().is_none()
                || super::util::literal_block(&c).is_some()
                || is_match_op(&c, self.cfg.static_interpolation)
            {
                return;
            }
            (c, Candidate::Paren)
        } else {
            return;
        };
        let method = method_call.name().as_slice();
        let Some(inverse) = self.cfg.methods.get(method) else {
            return;
        };
        // `negated?(node)`: a `!` send with a literal block has a `!` block
        // as its parent.
        if ctx.negated() || super::util::literal_block(node).is_some() {
            return;
        }
        if method_call.is_safe_navigation()
            && SAFE_NAVIGATION_INCOMPATIBLE_METHODS.contains(&method)
        {
            return;
        }
        let node_range = super::util::send_range(node);
        if self.is_ignored(node_range) {
            return;
        }
        if CLASS_COMPARISON_METHODS.contains(&method) {
            let lhs = method_call.receiver().unwrap();
            let rhs = parser_args(method_call.arguments(), method_call.block());
            let rhs_const =
                !matches!(kind, Candidate::Block) && rhs.len() == 1 && camel_case_constant(&rhs[0]);
            if camel_case_constant(&lhs) || rhs_const {
                return;
            }
        }
        let message = format!(
            "Use `{inverse}` instead of inverting `{}`.",
            String::from_utf8_lossy(method)
        );
        let correction =
            self.correct_inverse_method(node, &recv, &method_call, &kind, ctx, inverse);
        self.add(message, node_range, correction, node_range.0);
    }

    fn correct_inverse_method(
        &self,
        node: &CallNode<'pr>,
        recv: &Node<'pr>,
        method_call: &CallNode<'pr>,
        kind: &Candidate,
        ctx: Ctx,
        inverse: &str,
    ) -> Result<Corrector, ()> {
        let mut c = Corrector::new(self.source.raw.len());
        let selector = loc_range(&node.message_loc().ok_or(())?);
        let mc = super::util::send_range(method_call);
        let nr = super::util::send_range(node);
        let method = method_call.name().as_slice();
        let paren_recv = recv.as_parentheses_node().is_some();
        let keep = (paren_recv || is_parenthesized(node))
            && OPERATOR_METHODS.contains(&method)
            && ctx.keeps_parentheses();
        if !keep {
            let (a, b) = (selector.0, mc.0);
            c.remove(a.min(b), a.max(b)).map_err(|_| ())?;
            if EQUALITY_METHODS.contains(&method) || matches!(kind, Candidate::Paren) {
                let (a, b) = (mc.1, nr.1);
                c.remove(a.min(b), a.max(b)).map_err(|_| ())?;
            }
        } else if is_parenthesized(node) {
            c.remove(selector.0, selector.1).map_err(|_| ())?;
        } else {
            let rb = range(recv).0;
            c.remove(selector.0.min(rb), selector.1.max(rb))
                .map_err(|_| ())?;
        }
        let msel = loc_range(&method_call.message_loc().ok_or(())?);
        c.replace(msel.0, msel.1, inverse.as_bytes().to_vec())
            .map_err(|_| ())?;
        Ok(c)
    }

    fn on_block(&mut self, node: &CallNode<'pr>, block: &ruby_prism::BlockNode<'pr>, ctx: Ctx) {
        if node.receiver().is_none() || node.arguments().is_some() {
            return;
        }
        let neg = match parser_body(block.body()) {
            Body::Single(s) => match paren_children(&s) {
                Some(children) => children.last().and_then(negation),
                None => negation(&s),
            },
            Body::Begin(stmts) => stmts.last().and_then(negation),
            Body::None | Body::Other => None,
        };
        let Some(neg) = neg else {
            return;
        };
        let method = node.name().as_slice();
        let Some(inverse) = self.cfg.blocks.get(method) else {
            return;
        };
        if ctx.negated() && ctx.parent_negated(self.parent_ctx()) {
            return;
        }
        let mut has_next = HasNext(false);
        has_next.visit(&node.as_node());
        if has_next.0 {
            return;
        }
        self.ignored.push(super::util::send_range(&neg));
        let message = format!(
            "Use `{inverse}` instead of inverting `{}`.",
            String::from_utf8_lossy(method)
        );
        let correction = self.correct_inverse_block(node, &neg, inverse);
        let r = range(&node.as_node());
        self.add(message, r, correction, r.0);
    }

    fn correct_inverse_block(
        &self,
        node: &CallNode<'pr>,
        neg: &CallNode<'pr>,
        inverse: &str,
    ) -> Result<Corrector, ()> {
        let mut c = Corrector::new(self.source.raw.len());
        let msel = loc_range(&node.message_loc().ok_or(())?);
        c.replace(msel.0, msel.1, inverse.as_bytes().to_vec())
            .map_err(|_| ())?;
        let sel = loc_range(&neg.message_loc().ok_or(())?);
        let text = &self.source.raw[sel.0..sel.1];
        if text == b"!=" || text == b"!~" {
            let mut t = text.to_vec();
            t[0] = b'=';
            c.replace(sel.0, sel.1, t).map_err(|_| ())?;
        } else {
            if let Some(dot) = neg.call_operator_loc() {
                let end = super::util::send_range(neg).1;
                c.remove(dot.start() as usize, end).map_err(|_| ())?;
            }
            c.remove(sel.0, sel.1).map_err(|_| ())?;
        }
        Ok(c)
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_branch_node_enter(&mut self, _node: Node<'pr>) {
        let ctx = self.pending.take().unwrap_or(Ctx::Other);
        self.stack.push(ctx);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_leaf_node_enter(&mut self, _node: Node<'pr>) {
        let ctx = self.pending.take().unwrap_or(Ctx::Other);
        self.stack.push(ctx);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if is_match_op(node, self.cfg.static_interpolation) {
            // `match_with_lvasgn`: not a send, so its operands are no
            // receiver or argument of one.
            if let Some(r) = node.receiver() {
                self.visit(&r);
            }
            if let Some(args) = node.arguments() {
                for a in &args.arguments() {
                    self.visit(&a);
                }
            }
            return;
        }
        let ctx = self.ctx();
        let name = node.name().as_slice();
        let bang = name == b"!";
        let block = super::util::literal_block(node);
        // Parser visits the block before its send.
        if let Some(b) = &block {
            self.on_block(node, b, ctx);
        }
        if bang {
            self.on_send(node, ctx);
        }
        let blk = block.is_some();
        if let Some(r) = node.receiver() {
            self.visit_with(Ctx::Receiver { bang, blk }, &r);
        }
        if let Some(args) = node.arguments() {
            let binary = OPERATOR_METHODS.contains(&name)
                && node.call_operator_loc().is_none()
                && name != b"[]"
                && name != b"[]=";
            for a in &args.arguments() {
                self.visit_with(Ctx::Arg { bang, blk, binary }, &a);
            }
        }
        match (node.block(), block) {
            (_, Some(b)) => {
                if let Some(p) = b.parameters() {
                    self.visit(&p);
                }
                match parser_body(b.body()) {
                    Body::Single(s) if bang => self.visit_with(Ctx::BangBody, &s),
                    _ => {
                        if let Some(body) = b.body() {
                            self.visit(&body);
                        }
                    }
                }
            }
            (Some(arg), None) => self.visit(&arg),
            (None, None) => {}
        }
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if node.name().as_slice() != b"!" {
            return ruby_prism::visit_def_node(self, node);
        }
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(p) = node.parameters() {
            self.visit_parameters_node(&p);
        }
        match parser_body(node.body()) {
            Body::Single(s) => self.visit_with(Ctx::BangBody, &s),
            _ => {
                if let Some(body) = node.body() {
                    self.visit(&body);
                }
            }
        }
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `match_with_lvasgn` in Parser: its call is not a send.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        if let Some(args) = call.arguments() {
            for a in &args.arguments() {
                self.visit(&a);
            }
        }
        for t in &node.targets() {
            self.visit(&t);
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if node.receiver().is_some() {
            self.pending = Some(Ctx::Receiver {
                bang: false,
                blk: false,
            });
        }
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if node.receiver().is_some() {
            self.pending = Some(Ctx::Receiver {
                bang: false,
                blk: false,
            });
        }
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if node.receiver().is_some() {
            self.pending = Some(Ctx::Receiver {
                bang: false,
                blk: false,
            });
        }
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        if node.receiver().is_some() {
            self.pending = Some(Ctx::Receiver {
                bang: false,
                blk: false,
            });
        }
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        if node.receiver().is_some() {
            self.pending = Some(Ctx::Receiver {
                bang: false,
                blk: false,
            });
        }
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        if node.receiver().is_some() {
            self.pending = Some(Ctx::Receiver {
                bang: false,
                blk: false,
            });
        }
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.pending = Some(Ctx::Receiver {
            bang: false,
            blk: false,
        });
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        self.pending = Some(Ctx::Receiver {
            bang: false,
            blk: false,
        });
        ruby_prism::visit_index_target_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceFile;

    fn cop() -> Configured {
        let pairs = |p: &[(&str, &str)]| -> HashMap<Vec<u8>, String> {
            let mut m = HashMap::new();
            for (k, v) in p {
                m.insert(k.as_bytes().to_vec(), v.to_string());
                m.insert(v.as_bytes().to_vec(), k.to_string());
            }
            m
        };
        Configured {
            methods: pairs(&[
                ("any?", "none?"),
                ("even?", "odd?"),
                ("==", "!="),
                ("=~", "!~"),
                ("<", ">="),
                (">", "<="),
            ]),
            blocks: pairs(&[("select", "reject"), ("select!", "reject!")]),
            correction_safe: false,
            static_interpolation: false,
        }
    }

    type Found = Vec<(String, String, Vec<(usize, usize, String)>)>;

    fn run(src: &str) -> (Found, usize) {
        let source =
            SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let (mut offs, errors) = check(&cop(), &source, &parse.node(), &|_| true);
        offs.sort_by_key(|o| o.begin);
        let errors = errors.len();
        let offs = offs
            .into_iter()
            .map(|o| {
                (
                    src[o.begin..o.end].to_string(),
                    o.message,
                    o.corrector
                        .iter()
                        .flat_map(|c| c.as_replacements())
                        .map(|(b, e, t)| (b, e, String::from_utf8_lossy(&t).into_owned()))
                        .collect(),
                )
            })
            .collect();
        (offs, errors)
    }

    #[test]
    fn inverts_methods() {
        let (offs, _) = run("!foo.any?\n");
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].1, "Use `none?` instead of inverting `any?`.");
        assert_eq!(
            offs[0].2,
            vec![(0, 1, String::new()), (5, 9, "none?".into())]
        );
        let (offs, _) = run("!(a == b)\n");
        assert_eq!(
            offs[0].2,
            vec![
                (0, 2, String::new()),
                (4, 6, "!=".into()),
                (8, 9, String::new())
            ]
        );
    }

    #[test]
    fn skips_negated_class_checks_and_safe_navigation() {
        assert!(run("!!foo.any?\n").0.is_empty());
        assert!(run("!(Foo < Bar)\n").0.is_empty());
        assert!(run("!foo&.any?\n").0.is_empty());
        assert!(run("def !; !foo.any?; end\n").0.is_empty());
        assert!(run("foo.! { !x.any? }\n").0.is_empty());
    }

    #[test]
    fn inverts_blocks_and_ignores_inner_negation() {
        let (offs, _) = run("y.reject { |k| !(k =~ /c/) }\n");
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].1, "Use `select` instead of inverting `reject`.");
        assert!(
            run("foo.select do |x|\n  next if x.zero?\n  x != 1\nend\n")
                .0
                .is_empty()
        );
        let (offs, _) = run("foo.select { |x| x.! }\n");
        assert_eq!(
            offs[0].2,
            vec![(4, 10, "reject".into()), (18, 20, String::new())]
        );
    }

    #[test]
    fn regexp_literal_match_is_no_send() {
        // `(match_with_lvasgn (regexp ...) x)` in Parser.
        assert!(run("!(/re/ =~ x)\n").0.is_empty());
        assert!(run("not /re/ =~ x\n").0.is_empty());
        assert!(run("array.select { |x| !(/re/ =~ x) }\n").0.len() == 1);
        assert_eq!(run("!(re =~ x)\n").0.len(), 1);
        assert_eq!(run("!(/a#{b}/ =~ x)\n").0.len(), 1);
        // Its operands are no argument of a binary operator.
        let (offs, _) = run("/re/ =~ !(a == b)\n");
        assert_eq!(
            offs[0].2,
            vec![
                (8, 10, String::new()),
                (12, 14, "!=".into()),
                (16, 17, String::new())
            ]
        );
    }

    #[test]
    fn clobbering_is_a_cop_error() {
        let (offs, errors) = run("(a == b).!\n");
        assert!(offs.is_empty());
        assert_eq!(errors, 1);
    }
}
