//! `Style/For`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks on the Parser gem's AST:
//!
//! * `on_for` (`EnforcedStyle: each`): every `for` loop (Prism `ForNode`)
//!   is an offense. `ForToEachCorrector` corrects it when the loop variable
//!   is made of `lvasgn`/`mlhs`/`splat` nodes only (Prism
//!   `LocalVariableTargetNode`, `MultiTargetNode`, `SplatNode`; a trailing
//!   comma's `ImplicitRestNode` has no Parser node) and the body has no
//!   implicit block parameter reference (`_1`..`_9`/`it` as an `lvar`, or
//!   as a receiver-less `send` without arguments) outside an inner block.
//!   Parser's `block` node wraps its `send`, so a call with a literal block
//!   (receiver and arguments included) is a block ancestor, as is a lambda.
//!   An unparenthesized `mlhs` loop variable's source is its children's
//!   (Prism's `a,` is Parser's `a`).
//! * `on_block` (`EnforcedStyle: for`): an `each` call without
//!   arguments with a receiver and a literal block (Prism `CallNode` whose
//!   block is a `BlockNode`) whose opening and closing are on different
//!   lines (`BlockNode#multiline?`, not the whole expression's lines).
//!   Numbered blocks are `numblock`s from target Ruby 2.7, `it` blocks
//!   `itblock`s from 3.4 with the `parser_prism` engine only; otherwise
//!   they are plain blocks without arguments (and `it` a method call).
//!   The offense starts at the selector line's first non-blank when the
//!   block starts on an earlier line. `EachToForCorrector` edits are built on
//!   a [`Corrector`] with upstream's calls (it inserts before the block).
//!   `leaked_variable_called_later?` is reproduced with Parser's ancestry:
//!   the innermost enclosing block (again a call with a literal block as a
//!   whole) or `def`/`class`/`module`/`sclass` bounds the calls looked at,
//!   and a call counts when its innermost scope is the block's.

use super::nodes::{Kind, NodeIndex};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{BlockNode, CallNode, ForNode, Node, Visit};

pub const COP_NAME: &str = "Style/For";
const PREFER_EACH: &str = "Prefer `each` over `for`.";
const PREFER_FOR: &str = "Prefer `for` over `each`.";

pub const COP: super::Cop = super::Cop {
    native: Some(&For),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 src + 5 default repos; EnforcedStyle for (Ruby 2.6/2.7/3.3 parser_whitequark/3.4, SafeAutoCorrect) and each (2.7/3.4) on default repos, spec corpus and a scratch edge dir (multiple/splat/nested targets, ranges/operators needing parens, do/one-line, csend, unparenthesized calls, comments, heredocs, CRLF, Latin-1, disable comments, numbered/it blocks, non-lvar targets, leaked variables); -a/-A output identical under each variant",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct For;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Style {
    Each,
    For,
    /// A supported style other than `each`/`for`: upstream reports nothing.
    Other,
}

struct Configured {
    style: Style,
    /// `safe_autocorrect?` (`Offense#correction_safe`).
    safe: bool,
    /// Target Ruby >= 2.7: `_1` blocks are `numblock`s.
    ruby27: bool,
    /// Target Ruby >= 3.4 with `Prism::Translation::Parser`: `it` blocks
    /// are `itblock`s and `it` an `lvar`.
    ruby34: bool,
}

impl super::NativeCop for For {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // `ConfigurableEnforcedStyle#style`: `to_sym`, then `raise` unless
        // `SupportedStyles` (mapped `to_sym`) includes it.
        let sym = |v: &Value| match v {
            Value::Str(s) | Value::Sym(s) => Some(s.clone()),
            _ => None,
        };
        let style = cop_config
            .get("EnforcedStyle")
            .and_then(sym)
            .ok_or("EnforcedStyle is not a string")?;
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(a)) => a
                .iter()
                .map(|v| sym(v).ok_or("SupportedStyles entry is not a string"))
                .collect::<Result<Vec<_>, _>>()?,
            _ => return Err("SupportedStyles is not an array".into()),
        };
        if !supported.contains(&style) {
            return Err(format!("Unknown style {style} selected!"));
        }
        let style = match style.as_str() {
            "each" => Style::Each,
            "for" => Style::For,
            _ => Style::Other,
        };
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        let v = config.target_ruby_version();
        Ok(Box::new(Configured {
            style,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            ruby27: v >= 2.7,
            ruby34: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(file.source, file.nodes(), self);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

fn check(source: &SourceFile, nodes: &NodeIndex<'_>, cfg: &Configured) -> Vec<Offense> {
    match cfg.style {
        Style::Each => {
            let mut v = EachStyle {
                source,
                offenses: vec![],
            };
            for (_, node) in nodes.of(Kind::ForNode) {
                v.on_for(&node.as_for_node().unwrap());
            }
            v.offenses
        }
        Style::For => {
            // Every offense is an `each` call with a literal block, no
            // arguments and a receiver (`on_block`): a file without one has
            // none, so its walk (whose scope frames are intricate) is
            // skipped.
            if !nodes.calls().any(|(_, c)| {
                c.name().as_slice() == b"each"
                    && c.arguments().is_none()
                    && c.receiver().is_some()
                    && c.block().is_some_and(|b| b.as_block_node().is_some())
            }) {
                return vec![];
            }
            let root = nodes.node(nodes.root());
            let mut v = ForStyle {
                source,
                cfg,
                tick: 0,
                frames: vec![Frame {
                    start: 0,
                    end: usize::MAX,
                    scope: true,
                }],
                stack: vec![0],
                calls: vec![],
                pending: vec![],
                offenses: vec![],
            };
            v.visit(root);
            v.finish()
        }
        Style::Other => vec![],
    }
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn offense(begin: usize, end: usize, message: &str, corrector: Option<Corrector>) -> Offense {
    Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message: message.to_string(),
        begin,
        end,
        correctable: corrector.is_some(),
        corrector,
        ..Default::default()
    }
}

/// `source` of `begin..end` as Parser's buffer holds it.
fn buffer_text(source: &SourceFile, begin: usize, end: usize, out: &mut Vec<u8>) {
    source.buffer_bytes(begin, end, out);
}

/// A Parser `any_block` node: a call (or `super`) with a literal block, or
/// a lambda. Its whole subtree (the call's receiver and arguments too) is
/// inside the block.
fn is_block_like(node: &Node<'_>) -> bool {
    match node {
        Node::CallNode { .. } => {
            let c = node.as_call_node().unwrap();
            c.block().is_some_and(|b| b.as_block_node().is_some())
        }
        Node::SuperNode { .. } => {
            let s = node.as_super_node().unwrap();
            s.block().is_some_and(|b| b.as_block_node().is_some())
        }
        Node::ForwardingSuperNode { .. } => {
            node.as_forwarding_super_node().unwrap().block().is_some()
        }
        Node::LambdaNode { .. } => true,
        _ => false,
    }
}

const IMPLICIT_PARAMETERS: &[&[u8]] = &[
    b"_1", b"_2", b"_3", b"_4", b"_5", b"_6", b"_7", b"_8", b"_9", b"it",
];

// ---- EnforcedStyle: each ----------------------------------------------------

struct EachStyle<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
}

impl EachStyle<'_> {
    fn on_for(&mut self, node: &ForNode<'_>) {
        let (begin, end) = range(&node.location());
        let corrector = convertible_to_each(node).then(|| self.for_to_each(node));
        self.offenses
            .push(offense(begin, end, PREFER_EACH, corrector));
    }
}

/// `convertible_to_each?`.
fn convertible_to_each(node: &ForNode<'_>) -> bool {
    if !local_variable_targets(&node.index()) {
        return false;
    }
    let Some(body) = node.statements() else {
        return true;
    };
    let mut f = ImplicitParameterFinder { found: false };
    f.visit_statements_node(&body);
    !f.found
}

/// `variable.each_node.all? { |n| n.type?(:lvasgn, :mlhs, :splat) }`.
fn local_variable_targets(node: &Node<'_>) -> bool {
    match node {
        Node::LocalVariableTargetNode { .. } | Node::ImplicitRestNode { .. } => true,
        Node::SplatNode { .. } => node
            .as_splat_node()
            .unwrap()
            .expression()
            .is_none_or(|e| local_variable_targets(&e)),
        Node::MultiTargetNode { .. } => {
            let m = node.as_multi_target_node().unwrap();
            m.lefts().iter().all(|n| local_variable_targets(&n))
                && m.rest().is_none_or(|n| local_variable_targets(&n))
                && m.rights().iter().all(|n| local_variable_targets(&n))
        }
        _ => false,
    }
}

/// Finds an implicit block parameter reference outside any inner block.
struct ImplicitParameterFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for ImplicitParameterFinder {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.found || is_block_like(&node.as_node()) {
            return;
        }
        if node.receiver().is_none()
            && IMPLICIT_PARAMETERS.contains(&node.name().as_slice())
            && !super::util::has_parser_args(node)
        {
            self.found = true;
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if !is_block_like(&node.as_node()) {
            ruby_prism::visit_super_node(self, node);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if !is_block_like(&node.as_node()) {
            ruby_prism::visit_forwarding_super_node(self, node);
        }
    }

    fn visit_lambda_node(&mut self, _node: &ruby_prism::LambdaNode<'pr>) {}

    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        if IMPLICIT_PARAMETERS.contains(&node.name().as_slice()) {
            self.found = true;
        }
    }

    fn visit_it_local_variable_read_node(
        &mut self,
        _node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        // An `lvar` (Ruby 3.4) or a `send` (below) named `it`: either counts.
        self.found = true;
    }
}

impl EachStyle<'_> {
    /// `ForToEachCorrector#call`.
    fn for_to_each(&self, node: &ForNode<'_>) -> Corrector {
        let src = &self.source.raw;
        let collection = node.collection();
        let (coll_begin, coll_end) = range(&collection.location());
        let parens = requires_parentheses(&collection);
        let mut c = Corrector::new(src.len());
        let for_begin = node.location().start() as usize;
        let _ = c.replace(for_begin, coll_begin, if parens { "(" } else { "" });
        let end = match node.do_keyword_loc() {
            Some(d) => d.end() as usize,
            None => coll_end,
        };
        let csend = collection
            .as_call_node()
            .is_some_and(|call| call.is_safe_navigation() && !is_block_like(&collection));
        let mut text = Vec::new();
        if parens {
            text.push(b')');
        }
        text.extend_from_slice(if csend { b"&." } else { b"." });
        text.extend_from_slice(b"each do |");
        let (vb, ve) = variable_range(&node.index());
        buffer_text(self.source, vb, ve, &mut text);
        text.push(b'|');
        let _ = c.replace(coll_end, end, text);
        c
    }
}

/// `requires_parentheses?`: an operator method `send`, a range, `and`/`or`.
fn requires_parentheses(node: &Node<'_>) -> bool {
    match node {
        Node::CallNode { .. } => {
            let call = node.as_call_node().unwrap();
            !call.is_safe_navigation()
                && !is_block_like(node)
                && super::util::operator_method(call.name().as_slice())
        }
        Node::RangeNode { .. } | Node::AndNode { .. } | Node::OrNode { .. } => true,
        _ => false,
    }
}

/// The Parser source range of a `for` loop variable: an `mlhs` without
/// parentheses spans its children (not a trailing comma).
fn variable_range(node: &Node<'_>) -> (usize, usize) {
    if let Some(m) = node.as_multi_target_node()
        && m.lparen_loc().is_none()
    {
        let mut children: Vec<Node<'_>> = m.lefts().iter().collect();
        if let Some(r) = m.rest()
            && r.as_implicit_rest_node().is_none()
        {
            children.push(r);
        }
        children.extend(m.rights().iter());
        if let (Some(first), Some(last)) = (children.first(), children.last()) {
            return (
                first.location().start() as usize,
                last.location().end() as usize,
            );
        }
    }
    range(&node.location())
}

// ---- EnforcedStyle: for -----------------------------------------------------

/// A Parser `any_block` or scope node (or the root), as an interval of
/// visit ticks.
struct Frame {
    start: usize,
    end: usize,
    scope: bool,
}

/// A receiver-less, unparenthesized Parser `send`.
struct VarCall {
    name: Vec<u8>,
    begin: usize,
    tick: usize,
    scope: usize,
}

/// An `each` block whose correction depends on the calls after it.
struct Pending {
    offense: Offense,
    /// `innermost_scope(node, :any_block, *SCOPE_TYPES)`.
    outer: usize,
    /// `innermost_scope(node, *SCOPE_TYPES)`.
    scope: usize,
    end: usize,
    names: Vec<Vec<u8>>,
}

struct ForStyle<'a> {
    source: &'a SourceFile,
    cfg: &'a Configured,
    tick: usize,
    frames: Vec<Frame>,
    stack: Vec<usize>,
    calls: Vec<VarCall>,
    pending: Vec<Pending>,
    offenses: Vec<Offense>,
}

impl ForStyle<'_> {
    fn next_tick(&mut self) -> usize {
        self.tick += 1;
        self.tick
    }

    fn innermost_scope(&self) -> usize {
        *self
            .stack
            .iter()
            .rev()
            .find(|&&f| self.frames[f].scope)
            .unwrap()
    }

    fn push(&mut self, scope: bool) {
        let start = self.next_tick();
        self.frames.push(Frame {
            start,
            end: usize::MAX,
            scope,
        });
        self.stack.push(self.frames.len() - 1);
    }

    fn pop(&mut self) {
        let f = self.stack.pop().unwrap();
        self.frames[f].end = self.next_tick();
    }

    fn record_call(&mut self, name: &[u8], begin: usize) {
        let tick = self.next_tick();
        let scope = self.innermost_scope();
        self.calls.push(VarCall {
            name: name.to_vec(),
            begin,
            tick,
            scope,
        });
    }

    fn finish(mut self) -> Vec<Offense> {
        for p in std::mem::take(&mut self.pending) {
            let outer = &self.frames[p.outer];
            let leaked = self.calls.iter().any(|c| {
                outer.start < c.tick
                    && c.tick < outer.end
                    && c.scope == p.scope
                    && c.begin >= p.end
                    && p.names.contains(&c.name)
            });
            if !leaked {
                self.offenses.push(p.offense);
            }
        }
        self.offenses
    }

    /// `on_block` for a call with a literal block.
    fn on_block(&mut self, call: &CallNode<'_>, block: &BlockNode<'_>) {
        let src = &self.source.raw;
        let (begin, end) = range(&call.location());
        // `suspect_enumerable?`; `BlockNode#multiline?` compares the lines
        // of `loc.begin` and `loc.end` (the brace or `do`, and `}`/`end`).
        let (open, _) = range(&block.opening_loc());
        let (close, _) = range(&block.closing_loc());
        if !src[open..close].contains(&b'\n')
            || call.name().as_slice() != b"each"
            || call.arguments().is_some()
        {
            return;
        }
        let Some(receiver) = call.receiver() else {
            return;
        };
        let kind = match super::util::block_kind(block) {
            super::util::BlockKind::Numblock if !self.cfg.ruby27 => super::util::BlockKind::Block,
            super::util::BlockKind::Itblock if !self.cfg.ruby34 => super::util::BlockKind::Block,
            k => k,
        };
        if kind != super::util::BlockKind::Block {
            return;
        }
        // Parser's `args` node, when the block has arguments (`arguments?`).
        let params = block
            .parameters()
            .and_then(|p| p.as_block_parameters_node())
            .filter(|p| p.parameters().is_some() || p.locals().iter().next().is_some());
        let children = match &params {
            None => vec![],
            Some(p) => match convertible_args(p) {
                Some(c) => c,
                None => return,
            },
        };
        if rescue_or_ensure_body(block) || do_end_block_in(&receiver) {
            return;
        }
        let mut names = vec![];
        for c in &children {
            arg_names(c, &mut names);
        }
        if let Some(body) = block.body() {
            let mut f = AssignedNames {
                names: &mut names,
                pattern: false,
            };
            f.visit(&body);
        }
        let corrector = self.each_to_for(call, block, &receiver, params.as_ref(), &children);
        let (obegin, oend) = self.offense_range(call, begin, end);
        let offense = offense(obegin, oend, PREFER_FOR, Some(corrector));
        if names.is_empty() {
            self.offenses.push(offense);
        } else {
            self.pending.push(Pending {
                offense,
                outer: *self.stack.last().unwrap(),
                scope: self.innermost_scope(),
                end,
                names,
            });
        }
    }

    /// `offense_range`: from the first non-blank of the selector's line when
    /// the block starts on an earlier line.
    fn offense_range(&self, call: &CallNode<'_>, begin: usize, end: usize) -> (usize, usize) {
        let Some(sel) = call.message_loc() else {
            return (begin, end);
        };
        let sel = sel.start() as usize;
        if super::util::line0(self.source, sel) == super::util::line0(self.source, begin) {
            return (begin, end);
        }
        let src = &self.source.raw;
        let mut b = super::util::line_start_of(self.source, sel);
        while super::util::is_space(src[b]) {
            b += 1;
        }
        (b, end)
    }

    /// `EachToForCorrector#call`.
    fn each_to_for(
        &self,
        call: &CallNode<'_>,
        block: &BlockNode<'_>,
        receiver: &Node<'_>,
        params: Option<&ruby_prism::BlockParametersNode<'_>>,
        children: &[Node<'_>],
    ) -> Corrector {
        let src = &self.source.raw;
        let (begin, end) = range(&call.location());
        let mut c = Corrector::new(src.len());
        let mut head = b"for ".to_vec();
        match params {
            None => head.push(b'_'),
            Some(p) => {
                for (i, child) in children.iter().enumerate() {
                    if i > 0 {
                        head.extend_from_slice(b", ");
                    }
                    self.loop_variable(child, &mut head);
                }
                let (pb, pe) = range(&p.location());
                if trailing_comma(&src[pb..pe]) {
                    head.push(b',');
                }
            }
        }
        head.extend_from_slice(b" in ");
        let _ = c.insert_before(begin, end, head);
        let off_begin = receiver.location().end() as usize;
        let off_end = match params {
            Some(p) => p.location().end() as usize,
            None => block.opening_loc().end() as usize,
        };
        let padding = |pos: usize| src.get(pos).is_some_and(|&b| !super::util::is_space(b));
        let opening: &[u8] = if padding(off_end) { b" do " } else { b" do" };
        let _ = c.replace(off_begin, off_end, opening);
        if block.opening_loc().as_slice() == b"{" {
            let (cb, ce) = range(&block.closing_loc());
            let closing: &[u8] = if cb > 0 && padding(cb - 1) {
                b" end"
            } else {
                b"end"
            };
            let _ = c.replace(cb, ce, closing);
        }
        c
    }

    /// `loop_variable`.
    fn loop_variable(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        let Some(m) = node.as_multi_target_node() else {
            let (b, e) = range(&node.location());
            buffer_text(self.source, b, e, out);
            return;
        };
        let children = mlhs_children(&m);
        out.push(b'(');
        for (i, child) in children.iter().enumerate() {
            if i > 0 {
                out.extend_from_slice(b", ");
            }
            self.loop_variable(child, out);
        }
        if children.len() == 1 && children[0].as_splat_node().is_none() {
            out.push(b',');
        }
        out.push(b')');
    }
}

/// `/,\s*\|\z/` on the arguments' source.
fn trailing_comma(text: &[u8]) -> bool {
    let Some(rest) = text.strip_suffix(b"|") else {
        return false;
    };
    let n = rest
        .iter()
        .rev()
        .take_while(|&&b| super::util::is_space(b))
        .count();
    rest[..rest.len() - n].ends_with(b",")
}

/// The Parser children of an `mlhs` in block parameters.
fn mlhs_children<'pr>(m: &ruby_prism::MultiTargetNode<'pr>) -> Vec<Node<'pr>> {
    let mut children: Vec<Node<'pr>> = m.lefts().iter().collect();
    if let Some(r) = m.rest()
        && r.as_implicit_rest_node().is_none()
    {
        children.push(r);
    }
    children.extend(m.rights().iter());
    children
}

/// `convertible_to_for?` for a block with arguments: the Parser children
/// of its `args` node when all are `arg`/`restarg`/`mlhs` and they are not
/// a lone `restarg`.
fn convertible_args<'pr>(p: &ruby_prism::BlockParametersNode<'pr>) -> Option<Vec<Node<'pr>>> {
    if p.locals().iter().next().is_some() {
        return None;
    }
    let params = p.parameters()?;
    if params.optionals().iter().next().is_some()
        || params.keywords().iter().next().is_some()
        || params.keyword_rest().is_some()
        || params.block().is_some()
    {
        return None;
    }
    let mut children: Vec<Node<'pr>> = params.requireds().iter().collect();
    if let Some(r) = params.rest()
        && r.as_implicit_rest_node().is_none()
    {
        children.push(r);
    }
    children.extend(params.posts().iter());
    if children.len() == 1 && children[0].as_rest_parameter_node().is_some() {
        return None;
    }
    Some(children)
}

/// `arguments.each_descendant(:arg, :restarg).filter_map(&:name)`.
fn arg_names(node: &Node<'_>, out: &mut Vec<Vec<u8>>) {
    match node {
        Node::RequiredParameterNode { .. } => {
            out.push(
                node.as_required_parameter_node()
                    .unwrap()
                    .name()
                    .as_slice()
                    .to_vec(),
            );
        }
        Node::RestParameterNode { .. } => {
            if let Some(n) = node.as_rest_parameter_node().unwrap().name() {
                out.push(n.as_slice().to_vec());
            }
        }
        Node::SplatNode { .. } => {
            if let Some(e) = node.as_splat_node().unwrap().expression() {
                arg_names(&e, out);
            }
        }
        Node::MultiTargetNode { .. } => {
            for c in mlhs_children(&node.as_multi_target_node().unwrap()) {
                arg_names(&c, out);
            }
        }
        _ => {}
    }
}

/// `rescue_or_ensure_body?`: Parser's block body is a `rescue`/`ensure`
/// (Prism: an implicit `BeginNode`, or a lone `rescue` modifier, which is a
/// `rescue` node too).
fn rescue_or_ensure_body(block: &BlockNode<'_>) -> bool {
    let Some(body) = block.body() else {
        return false;
    };
    if let Some(s) = body.as_statements_node() {
        let mut it = s.body().iter();
        return matches!((it.next(), it.next()), (Some(n), None) if n.as_rescue_modifier_node().is_some());
    }
    body.as_begin_node().is_some_and(|b| {
        b.begin_keyword_loc().is_none()
            && (b.rescue_clause().is_some() || b.ensure_clause().is_some())
    })
}

/// `do_end_block_in_collection?`.
fn do_end_block_in(receiver: &Node<'_>) -> bool {
    struct Finder(bool);
    impl<'pr> Visit<'pr> for Finder {
        fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
            self.0 |= node.opening_loc().as_slice() == b"do";
            ruby_prism::visit_block_node(self, node);
        }
        fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
            self.0 |= node.opening_loc().as_slice() == b"do";
            ruby_prism::visit_lambda_node(self, node);
        }
    }
    let mut f = Finder(false);
    f.visit(receiver);
    f.0
}

/// The names of the body's `lvasgn` nodes whose innermost block or scope
/// is the block itself.
struct AssignedNames<'n> {
    names: &'n mut Vec<Vec<u8>>,
    /// Inside a pattern, where Prism's targets are Parser's `match_var`.
    pattern: bool,
}

impl AssignedNames<'_> {
    fn push(&mut self, name: &[u8]) {
        self.names.push(name.to_vec());
    }

    fn visit_pattern(&mut self, node: &Node<'_>) {
        let saved = self.pattern;
        self.pattern = true;
        self.visit(node);
        self.pattern = saved;
    }
}

impl<'pr> Visit<'pr> for AssignedNames<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !is_block_like(&node.as_node()) {
            ruby_prism::visit_call_node(self, node);
        }
    }
    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if !is_block_like(&node.as_node()) {
            ruby_prism::visit_super_node(self, node);
        }
    }
    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if !is_block_like(&node.as_node()) {
            ruby_prism::visit_forwarding_super_node(self, node);
        }
    }
    fn visit_lambda_node(&mut self, _node: &ruby_prism::LambdaNode<'pr>) {}
    fn visit_def_node(&mut self, _node: &ruby_prism::DefNode<'pr>) {}
    fn visit_class_node(&mut self, _node: &ruby_prism::ClassNode<'pr>) {}
    fn visit_module_node(&mut self, _node: &ruby_prism::ModuleNode<'pr>) {}
    fn visit_singleton_class_node(&mut self, _node: &ruby_prism::SingletonClassNode<'pr>) {}

    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.push(node.name().as_slice());
        ruby_prism::visit_local_variable_write_node(self, node);
    }
    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.push(node.name().as_slice());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }
    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.push(node.name().as_slice());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }
    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.push(node.name().as_slice());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }
    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        if !self.pattern {
            self.push(node.name().as_slice());
        }
    }

    // Named captures (`match_with_lvasgn`) have no `lvasgn` in Parser.
    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        self.visit_call_node(&node.call());
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        let pattern = node.pattern();
        // A guard (`in x if cond`) is an expression.
        if let Some(i) = pattern.as_if_node() {
            self.visit(&i.predicate());
            if let Some(s) = i.statements() {
                self.visit_pattern(&s.as_node());
            }
        } else if let Some(u) = pattern.as_unless_node() {
            self.visit(&u.predicate());
            if let Some(s) = u.statements() {
                self.visit_pattern(&s.as_node());
            }
        } else {
            self.visit_pattern(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }
    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }
    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        let saved = self.pattern;
        self.pattern = false;
        ruby_prism::visit_pinned_expression_node(self, node);
        self.pattern = saved;
    }
}

impl<'pr> Visit<'pr> for ForStyle<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let block = node.block().and_then(|b| b.as_block_node());
        if let Some(b) = &block {
            self.on_block(node, b);
            self.push(false);
        }
        if node.receiver().is_none() && node.opening_loc().is_none_or(|o| o.as_slice() != b"(") {
            let begin = node.location().start() as usize;
            self.record_call(node.name().as_slice(), begin);
        }
        ruby_prism::visit_call_node(self, node);
        if block.is_some() {
            self.pop();
        }
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let block = is_block_like(&node.as_node());
        if block {
            self.push(false);
        }
        ruby_prism::visit_super_node(self, node);
        if block {
            self.pop();
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        let block = node.block().is_some();
        if block {
            self.push(false);
        }
        ruby_prism::visit_forwarding_super_node(self, node);
        if block {
            self.pop();
        }
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.push(false);
        ruby_prism::visit_lambda_node(self, node);
        self.pop();
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.push(true);
        ruby_prism::visit_def_node(self, node);
        self.pop();
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.push(true);
        ruby_prism::visit_class_node(self, node);
        self.pop();
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.push(true);
        ruby_prism::visit_module_node(self, node);
        self.pop();
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.push(true);
        ruby_prism::visit_singleton_class_node(self, node);
        self.pop();
    }

    fn visit_it_local_variable_read_node(
        &mut self,
        node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        // Below Ruby 3.4, Parser reads `it` as a method call.
        if !self.cfg.ruby34 {
            let begin = node.location().start() as usize;
            self.record_call(b"it", begin);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style, ruby: f64) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let cfg = Configured {
            style,
            safe: false,
            ruby27: ruby >= 2.7,
            ruby34: ruby >= 3.4,
        };
        let mut offs = check(&file, &NodeIndex::build(&result.node()), &cfg);
        crate::offense::sort(&mut offs);
        offs
    }

    fn corrected(src: &str, style: Style, ruby: f64) -> String {
        let mut merged = Corrector::new(src.len());
        for o in run(src, style, ruby) {
            if let Some(c) = &o.corrector {
                merged.merge(c).unwrap();
            }
        }
        String::from_utf8(merged.rewrite(src.as_bytes())).unwrap()
    }

    fn ranges(src: &str, style: Style, ruby: f64) -> Vec<(String, bool)> {
        run(src, style, ruby)
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.correctable))
            .collect()
    }

    #[test]
    fn for_to_each() {
        let e = Style::Each;
        assert_eq!(
            corrected("for n in [1, 2] do\n  p n\nend\n", e, 3.3),
            "[1, 2].each do |n|\n  p n\nend\n"
        );
        assert_eq!(
            corrected("for n in 1...v\n  p n\nend\n", e, 3.3),
            "(1...v).each do |n|\n  p n\nend\n"
        );
        assert_eq!(
            corrected("for a, in foo&.b\nend\n", e, 3.3),
            "foo&.b&.each do |a|\nend\n"
        );
        assert_eq!(
            corrected("for a, (b, *c) in x do\nend\n", e, 3.3),
            "x.each do |a, (b, *c)|\nend\n"
        );
        assert_eq!(
            corrected(
                "for y in for x in foo do\n  bar(x)\nend do\n  baz(y)\nend\n",
                e,
                3.3
            ),
            "foo.each do |x|\n  bar(x)\nend.each do |y|\n  baz(y)\nend\n"
        );
        assert_eq!(
            corrected("for x in a[0]\nend\n", e, 3.3),
            "(a[0]).each do |x|\nend\n"
        );
    }

    #[test]
    fn for_without_correction() {
        let e = Style::Each;
        for src in [
            "for _ in a do\n  puts _1\nend\n",
            "for _ in a do\n  puts it\nend\n",
            "[[9]].each do\n  for x in [1]\n    p _1, x\n  end\nend\n",
            "for @x in a do\nend\n",
            "for a.b in c do\nend\n",
            "for _ in a do\n  it()\nend\n",
        ] {
            let found = ranges(src, e, 3.4);
            assert!(found.iter().any(|(_, c)| !c), "{src:?}: {found:?}");
        }
        for src in [
            "for x in a do\n  [x].each { puts _1 }\nend\n",
            "for x in a do\n  foo(_1) { }\nend\n",
            "for x in a do\n  it(1)\nend\n",
        ] {
            assert!(ranges(src, e, 3.4)[0].1, "{src:?}");
        }
    }

    #[test]
    fn each_to_for() {
        let f = Style::For;
        assert_eq!(
            corrected("foo.each do |(x)|\n  bar(x)\nend\n", f, 3.3),
            "for (x,) in foo do\n  bar(x)\nend\n"
        );
        assert_eq!(
            corrected("foo.each do |x,|\n  bar(x)\nend\n", f, 3.3),
            "for x, in foo do\n  bar(x)\nend\n"
        );
        assert_eq!(
            corrected("c.each {d\n  f }\n", f, 3.3),
            "for _ in c do d\n  f end\n"
        );
        assert_eq!(
            corrected("c.each { |d|\n  e}\n", f, 3.3),
            "for d in c do\n  e end\n"
        );
        assert_eq!(
            ranges("foo(\n  bar\n).each do |x|\n  baz(x)\nend\n", f, 3.3)[0].0,
            ").each do |x|\n  baz(x)\nend"
        );
        // `it` blocks are plain blocks below Ruby 3.4.
        assert_eq!(ranges("a.each do\n  it\nend\n", f, 3.4), vec![]);
        assert_eq!(
            corrected("a.each do\n  it\nend\n", f, 3.3),
            "for _ in a do\n  it\nend\n"
        );
        assert_eq!(ranges("a.each do\n  _1\nend\n", f, 2.7), vec![]);
        assert_eq!(ranges("a.each do\n  _1\nend\n", f, 2.6).len(), 1);
    }

    #[test]
    fn leaked_variables() {
        let f = Style::For;
        for src in [
            "foo.each do |x|\n  bar(x)\nend\nx :baz do\nend\n",
            "foo.each do |x|\n  bar(x)\nend\nbaz do\n  x\nend\n",
            "foo.each do |x|\n  y = x\nend\ny :bar\n",
            "foo.each do\n  y ||= 1\nend\ny\n",
            "foo.each do\n  a, *b = 1\nend\nb\n",
            "foo.each do |it|\n  bar(it)\nend\nbaz { it }\n",
        ] {
            assert_eq!(ranges(src, f, 3.3), vec![], "{src:?}");
        }
        for src in [
            "foo.each do |x|\n  bar(x)\nend\nx(:baz)\n",
            "foo do\n  bar.each do |x|\n    baz(x)\n  end\nend\nx :qux\n",
            "foo.each do |x|\n  bar(x)\nend\ndef baz\n  x :qux\nend\n",
            "x :baz\nfoo.each do |x|\n  bar(x)\nend\n",
            "foo.each do\n  bar { y = 1 }\nend\ny\n",
            "foo.each do\n  /(?<y>.)/ =~ s\nend\ny\n",
            "foo.each do\n  case 1\n  in y then 1\n  end\nend\ny\n",
            "foo.each do |it|\n  bar(it)\nend\nbaz { it }\n",
        ] {
            let ruby = if src.contains("it }") { 3.4 } else { 3.3 };
            assert_eq!(ranges(src, f, ruby).len(), 1, "{src:?}");
        }
    }

    #[test]
    fn not_convertible_blocks() {
        let f = Style::For;
        for src in [
            "foo.each do |n|\n  p n\nrescue\n  h\nend\n",
            "foo.each do |t|\n  d(t) rescue nil\nend\n",
            "foo.select do |x|\n  x\nend.each do |n|\n  p n\nend\n",
            "foo.each do |x = 1|\n  x\nend\n",
            "foo.each do |x; y|\n  x\nend\n",
            "foo.each do |*x|\n  x\nend\n",
            "foo.each do |x, &y|\n  x\nend\n",
            "each do |n|\n  p n\nend\n",
            "foo.each { |n| p n }\n",
            "foo(\n  a\n).each { |n| p n }\n",
        ] {
            assert_eq!(ranges(src, f, 3.3), vec![], "{src:?}");
        }
    }

    #[test]
    fn trailing_commas() {
        assert!(trailing_comma(b"|x,|"));
        assert!(trailing_comma(b"|x, \n|"));
        assert!(!trailing_comma(b"|x|"));
    }
}
