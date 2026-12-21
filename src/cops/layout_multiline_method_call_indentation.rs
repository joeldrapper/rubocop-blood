//! `Layout/MultilineMethodCallIndentation`.
//!
//! Upstream (rubocop 1.92.3: the cop, `MultilineExpressionIndentation`,
//! `Alignment`, `AlignmentCorrector`) walks Parser nodes and their
//! ancestors: the Parser-shaped tree and the mixin's methods are in
//! [`crate::cops::mixins::multiline_expression_indentation`]; this file
//! has the cop's own methods. Sends are inspected in creation order, which
//! is Parser's pre-order, because the cop keeps state between sends of a
//! file (`@hash_pair_base_column` is never reset, so it changes later
//! `indented` messages).
//!
//! Paths where upstream raises (`nil.loc` on odd shapes) skip the send.

use super::mixins::multiline_expression_indentation::{
    self as mei, ArgKind, Expr, Id, K, OPERATOR_METHODS, Rg, begins_line, is_any_block, is_call,
    join, within,
};
use super::nodes::{Kind, NodeIndex};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use crate::source::{LineIndex, Quote, SourceFile};
use ruby_prism::{Location, ParseResult};

pub const COP_NAME: &str = "Layout/MultilineMethodCallIndentation";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Aligned,
    Indented,
    IndentedRelativeToReceiver,
}

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    style: Style,
    /// `configured_indentation_width`.
    width: i64,
    /// `Layout/IndentationWidth` `Width` (the extra indentation after a
    /// prefix keyword).
    base_width: i64,
    /// `Layout/IndentationStyle: tabs`: `AlignmentCorrector` corrects
    /// nothing, so offenses are not correctable.
    tabs: bool,
    /// The target Ruby parses `_1` blocks as `numblock`.
    numblock: bool,
    /// The target Ruby parses `it` blocks as `itblock`.
    itblock: bool,
}

/// The native-cop hook ([`super::NativeCop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineMethodCallIndentation),
    notes: "0 diffs (offenses, -a, -A): spec corpus g01-g15, 10 repo variants, rubocop spec suite (--only and its minicorpus); EnforcedStyle indented / indented_relative_to_receiver (IndentationWidth 3/4, Width 3) -a/-A on the 5 default repos; 32 option combos (3 styles x own IndentationWidth x Layout/IndentationWidth Width 2/3/nil x IndentationStyle tabs x Ruby 2.7/3.4, AllCops Preview) on edge files: leading/trailing dots, &., ::, .(), chains in assignments/op-asgn/masgn, conditions/keywords, hash pairs (key and value), args/splats, do/brace/numblock/it blocks, lambdas, heredoc receivers, endless defs, CRLF, BOM, multibyte, tabs, ISO-8859-1/Shift_JIS/binary messages and corrections, directives, __END__; nil Width with indented, SupportedStyles of 2 or fewer and validate_config errors go to the bridge",
};

pub struct MultilineMethodCallIndentation;

impl super::NativeCop for MultilineMethodCallIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::Aligned,
            Some(v) => match v.as_str() {
                Some("aligned") => Style::Aligned,
                Some("indented") => Style::Indented,
                Some("indented_relative_to_receiver") => Style::IndentedRelativeToReceiver,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        // `style` raises unless `SupportedStyles` lists it, and with two
        // styles or fewer the corrector block runs `offending_range` with
        // the `alternative_style` (which changes the cop's state): leave
        // anything but three or more styles listing it to the bridge.
        let style_name = match style {
            Style::Aligned => "aligned",
            Style::Indented => "indented",
            Style::IndentedRelativeToReceiver => "indented_relative_to_receiver",
        };
        match cop_config.get("SupportedStyles") {
            Some(crate::config::value::Value::Array(items))
                if items.len() > 2
                    && items.iter().all(|i| i.as_str().is_some())
                    && items.iter().any(|i| i.as_str() == Some(style_name)) => {}
            v => return Err(format!("unsupported SupportedStyles {v:?}")),
        }
        // `validate_config` raises a ValidationError: leave it to upstream.
        if style == Style::Aligned
            && cop_config
                .get("IndentationWidth")
                .is_some_and(|v| v.truthy())
        {
            return Err("IndentationWidth with EnforcedStyle aligned".into());
        }
        // `configured_indentation_width` is `IndentationWidth ||
        // Layout/IndentationWidth Width || 2`. A `nil` `Width` only matters
        // where `correct_indentation` adds it after a prefix keyword (a
        // `TypeError` upstream): that needs `indented` (the other styles
        // always have a base there), so leave that case to the bridge.
        let int = |v: Option<&crate::config::value::Value>| -> Result<Option<i64>, String> {
            use crate::config::value::Value;
            match v {
                None | Some(Value::Nil) => Ok(None),
                Some(Value::Int(i)) => Ok(Some(*i)),
                Some(other) => Err(format!("unsupported integer parameter {}", other.to_s())),
            }
        };
        let own = int(cop_config.get("IndentationWidth"))?;
        let base = int(config
            .for_cop("Layout/IndentationWidth")
            .and_then(|c| c.get("Width")))?;
        if base.is_none() && style == Style::Indented {
            return Err("Layout/IndentationWidth Width is not set".into());
        }
        // `AlignmentCorrector#configured_indentation_width` is `Width || 2`.
        let base_width = base.unwrap_or(2);
        let width = own.unwrap_or(base_width);
        let tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        let ruby = config.target_ruby_version();

        Ok(Box::new(Settings {
            style,
            width,
            base_width,
            tabs,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check_indexed(
            &file.source.raw,
            file.source.line_index(),
            file.parse,
            file.nodes(),
            self,
            Some(file.source),
        )
    }
}

// ---------------------------------------------------------------------------
// Quick check: is there any dotted call whose right-hand side begins a line?

struct Precheck<'a> {
    src: &'a [u8],
    found: bool,
}

impl Precheck<'_> {
    fn call(&mut self, dot: Option<Location<'_>>, msg: Option<Location<'_>>) {
        if self.found {
            return;
        }
        let Some(d) = dot else { return };
        let ds = d.start() as usize;
        if begins_line(self.src, ds)
            || msg.is_some_and(|m| begins_line(self.src, m.start() as usize))
        {
            self.found = true;
        }
    }
}

impl Precheck<'_> {
    /// Every call-like node, as the old walk's `visit_call_*` reached them.
    fn run(&mut self, nodes: &NodeIndex<'_>) {
        let kinds = [
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
        ];
        for id in nodes.ids_of_any(&kinds) {
            if self.found {
                return;
            }
            let n = nodes.node(id);
            if let Some(c) = n.as_call_node() {
                self.call(c.call_operator_loc(), c.message_loc());
            } else if let Some(c) = n.as_call_operator_write_node() {
                self.call(c.call_operator_loc(), c.message_loc());
            } else if let Some(c) = n.as_call_or_write_node() {
                self.call(c.call_operator_loc(), c.message_loc());
            } else if let Some(c) = n.as_call_and_write_node() {
                self.call(c.call_operator_loc(), c.message_loc());
            } else if let Some(c) = n.as_call_target_node() {
                self.call(Some(c.call_operator_loc()), Some(c.message_loc()));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The cop.

struct Cop<'a, 'pr> {
    /// The tree and the mixin's methods.
    x: Expr<'a, 'pr>,
    cfg: &'a Settings,
    /// `@base`
    base: Option<Rg>,
    /// `@column_delta`
    column_delta: i64,
    /// `@hash_pair_base_column` (never reset within a file).
    hash_pair_base_column: Option<i64>,
    /// The file, to quote its source as Parser's buffer holds it (decoded
    /// from the magic comment's encoding, or binary).
    source: Option<&'a SourceFile>,
}

impl<'a, 'pr> std::ops::Deref for Cop<'a, 'pr> {
    type Target = Expr<'a, 'pr>;
    fn deref(&self) -> &Expr<'a, 'pr> {
        &self.x
    }
}

impl<'a, 'pr> Cop<'a, 'pr> {
    fn inside_body(&self, a: Id, child: Id) -> bool {
        match self.kind(a) {
            K::Block | K::Numblock | K::Itblock => self.send_node(a) != Some(child),
            K::If => !self.t[a].ternary,
            K::Kwbegin | K::While | K::Until | K::For => true,
            _ => false,
        }
    }

    fn find_pair_ancestor(&self, node: Id) -> Option<Id> {
        let mut child = node;
        for a in self.ancestors(node) {
            if self.kind(a) == K::Pair {
                return Some(a);
            }
            if self.grouped_expression(a) || self.inside_arg_list_parentheses(node, a) {
                break;
            }
            if self.inside_body(a, child) {
                break;
            }
            child = a;
        }
        None
    }

    fn right_hand_side(&self, n: Id) -> Option<Rg> {
        let dot = self.t[n].dot?;
        let sel = self.t[n].selector;
        let d = self.text(dot);
        if let Some(sel) = sel {
            if (d == b"." || d == b"&.") && self.line(dot.0) == self.line(sel.0) {
                return Some(join(dot, sel));
            }
            return Some(sel);
        }
        if self.t[n].name == b"call" {
            // `dot.join(loc.begin)`; upstream raises without a begin.
            return self.t[n].lparen.map(|b| join(dot, b));
        }
        None
    }

    fn calc(&mut self, rhs: Rg, correct: i64) -> Option<Rg> {
        self.column_delta = correct - self.col(rhs.0);
        (self.column_delta != 0).then_some(rhs)
    }

    fn offending_range(&mut self, node: Id, lhs: Id, rhs: Rg) -> Option<Rg> {
        if !self.begins_its_line(rhs) {
            return None;
        }
        let pair = self.find_pair_ancestor(node);
        if let Some(p) = pair {
            if self.cfg.style == Style::Aligned {
                return self.check_hash_pair_indentation(node, lhs, rhs);
            }
            if self.cfg.style == Style::Indented
                && self.kind(self.find_base_receiver(node)) == K::Hash
            {
                return self.check_hash_pair_indented_style(rhs, p);
            }
            if self.inside_multiline_chain_arg(node)? {
                return None;
            }
        } else if self.not_for_this_cop(node) {
            return None;
        }
        self.check_regular_indentation(node, lhs, rhs)
    }

    fn check_hash_pair_indented_style(&mut self, rhs: Rg, pair: Id) -> Option<Rg> {
        let key = *self.t[pair].children.first()?;
        let key_col = self.col(self.t[key].start);
        let w = self.cfg.width;
        self.hash_pair_base_column = Some(key_col + w);
        self.calc(rhs, key_col + 2 * w)
    }

    fn check_hash_pair_indentation(&mut self, node: Id, lhs: Id, rhs: Rg) -> Option<Rg> {
        self.base = self.find_hash_pair_alignment_base(node)?;
        if self.base.is_none() && self.inside_multiline_chain_arg(node)? {
            return None;
        }
        if self.base.is_none() {
            self.base = Some(
                self.first_dot_alignment_base(node, rhs)?
                    .unwrap_or_else(|| self.range(lhs)),
            );
        }
        if self.aligned_with_first_line_dot(node, rhs)? {
            return None;
        }
        let base_col = self.col(self.base?.0);
        self.calc(rhs, base_col)
    }

    /// `Some(None)` is upstream's `nil`; `None` is a path where upstream
    /// raises.
    fn find_hash_pair_alignment_base(&self, node: Id) -> Option<Option<Rg>> {
        let br = self.find_base_receiver(self.receiver(node)?);
        if self.kind(br) != K::Hash {
            return Some(None);
        }
        let fc = self.first_call_has_a_dot(node)?;
        Some(Some(self.dot_with_method_name(fc)?))
    }

    fn starts_with_dot(&self, rhs: Rg) -> bool {
        let s = self.text(rhs);
        s.starts_with(b".") || s.starts_with(b"&.")
    }

    fn first_dot_alignment_base(&self, node: Id, rhs: Rg) -> Option<Option<Rg>> {
        if !self.starts_with_dot(rhs) {
            return Some(None);
        }
        let fc = self.first_call_has_a_dot(node)?;
        let Some(dot) = self.dot(fc) else {
            return Some(None);
        };
        if fc == node {
            return Some(None);
        }
        if let Some(b) = self.after_multiline_block_base(fc, node)? {
            return Some(Some(b));
        }
        let recv = self.receiver(fc)?;
        if self.line(dot.0) != self.line(self.t[recv].start) {
            return Some(None);
        }
        Some(Some(self.dot_with_method_name(fc)?))
    }

    fn after_multiline_block_base(&self, fc: Id, node: Id) -> Option<Option<Rg>> {
        let Some(bn) = self.block_node(fc) else {
            return Some(None);
        };
        if !self.block_multiline(bn) {
            return Some(None);
        }
        let Some(after) = self.parent(bn) else {
            return Some(None);
        };
        if !(is_call(self.kind(after)) && self.t[after].dot.is_some() && after != node) {
            return Some(None);
        }
        Some(Some(self.dot_with_method_name(after)?))
    }

    /// `None` when upstream raises.
    fn inside_multiline_chain_arg(&self, node: Id) -> Option<bool> {
        let Some(ec) = self.find_enclosing_chain_call(node)? else {
            return Some(false);
        };
        let Some(sel) = self.selector(ec) else {
            return Some(true);
        };
        let recv = self.receiver(ec)?;
        Some(self.line(sel.0) != self.line(self.t[recv].start))
    }

    fn find_enclosing_chain_call(&self, node: Id) -> Option<Option<Id>> {
        let pair = self.find_pair_ancestor(node)?;
        let hash = self.parent(pair)?;
        let Some(call) = self.parent(hash) else {
            return Some(None);
        };
        let ok = is_call(self.kind(call))
            && self.receiver(call) != Some(hash)
            && self.t[call].dot.is_some();
        Some(ok.then_some(call))
    }

    fn aligned_with_first_line_dot(&self, node: Id, rhs: Rg) -> Option<bool> {
        if !self.starts_with_dot(rhs) {
            return Some(false);
        }
        let fc = self.first_call_has_a_dot(node)?;
        if Some(fc) == self.receiver(node) {
            return Some(false);
        }
        let dot = self.dot(fc)?;
        Some(self.line(dot.0) == self.first_line(node) && self.col(dot.0) == self.col(rhs.0))
    }

    fn check_regular_indentation(&mut self, node: Id, lhs: Id, rhs: Rg) -> Option<Rg> {
        self.base = self.alignment_base(node, rhs)?;
        let correct = match self.base {
            Some(b) => {
                let mut parent = self.parent(node);
                if let Some(p) = parent
                    && is_any_block(self.kind(p))
                {
                    parent = self.parent(p);
                }
                self.col(b.0) + self.extra_indentation(parent)
            }
            None => self.indentation(lhs) + self.correct_indentation(node),
        };
        self.calc(rhs, correct)
    }

    fn extra_indentation(&self, parent: Option<Id>) -> i64 {
        if self.cfg.style != Style::IndentedRelativeToReceiver {
            return 0;
        }
        match parent.map(|p| self.kind(p)) {
            Some(K::Splat) => self.cfg.width - 1,
            Some(K::Kwsplat) => self.cfg.width - 2,
            _ => self.cfg.width,
        }
    }

    /// `Some(None)` is upstream's `nil`; `None` is a path where upstream
    /// raises.
    fn alignment_base(&self, node: Id, rhs: Rg) -> Option<Option<Rg>> {
        match self.cfg.style {
            Style::Aligned => {
                if let Some(b) = self.semantic_alignment_base(node, rhs)? {
                    return Some(Some(b));
                }
                Some(self.syntactic_alignment_base(node, rhs))
            }
            Style::IndentedRelativeToReceiver => Some(Some(self.receiver_alignment_base(node)?)),
            Style::Indented => Some(None),
        }
    }

    fn syntactic_alignment_base(&self, node: Id, rhs: Rg) -> Option<Rg> {
        if let Some(kw) = self.kw_node_with_special_indentation(node) {
            return self.indented_keyword_expression(kw).map(|e| self.range(e));
        }
        if let Some(a) = self.part_of_assignment_rhs(node, rhs) {
            return self.assignment_rhs(a).map(|e| self.range(e));
        }
        self.operation_rhs(node)
    }

    fn operation_rhs(&self, node: Id) -> Option<Rg> {
        let recv = self.receiver(node)?;
        let rr = self.range(recv);
        let op = self.ancestors(recv).find(|&a| {
            self.kind(a) == K::Send
                && OPERATOR_METHODS.contains(&self.t[a].name)
                && self
                    .args(a)
                    .first()
                    .is_some_and(|&f| within(rr, self.range(f)))
        })?;
        Some(self.range(self.args(op)[0]))
    }

    fn semantic_alignment_base(&self, node: Id, rhs: Rg) -> Option<Option<Rg>> {
        if !self.starts_with_dot(rhs) {
            return Some(None);
        }
        let Some(n) = self.semantic_alignment_node(node)? else {
            return Some(None);
        };
        match (self.selector(n), self.dot(n)) {
            (Some(sel), Some(dot)) => Some(Some(join(dot, sel))),
            _ => Some(None),
        }
    }

    fn receiver_alignment_base(&self, node: Id) -> Option<Rg> {
        if let Some(b) = self.find_hash_method_base_in_receiver_chain(node)? {
            return Some(b);
        }
        let fc = self.first_call_has_a_dot(node)?;
        Some(self.range(self.receiver(fc)?))
    }

    fn find_hash_method_base_in_receiver_chain(&self, node: Id) -> Option<Option<Rg>> {
        let mut rc = self.unwrap_block(self.receiver(node));
        while let Some(c) = rc {
            if !is_call(self.kind(c)) {
                break;
            }
            let br = self.unwrap_block(self.receiver(c));
            let hash = br.is_some_and(|b| self.kind(b) == K::Hash);
            if hash || self.method_on_receiver_last_line(c, br, K::Begin) {
                return Some(Some(self.dot_with_method_name(c)?));
            }
            rc = br;
        }
        Some(None)
    }

    fn dot_with_method_name(&self, n: Id) -> Option<Rg> {
        let dot = self.dot(n)?;
        let other = self.t[n].selector.or(self.t[n].lparen)?;
        Some(join(dot, other))
    }

    fn method_on_receiver_last_line(&self, n: Id, br: Option<Id>, kind: K) -> bool {
        let Some(br) = br else { return false };
        let Some(dot) = self.dot(n) else { return false };
        self.line(dot.0) == self.line(self.t[br].end) && self.kind(br) == kind
    }

    fn semantic_alignment_node(&self, node: Id) -> Option<Option<Id>> {
        if self
            .argument_in_method_call(node, ArgKind::WithParentheses)
            .is_some()
        {
            return Some(None);
        }
        if let Some(a) = self.get_dot_right_above(node) {
            return Some(Some(a));
        }
        if let Some(a) = self.find_multiline_block_chain_node(node)? {
            return Some(Some(a));
        }
        self.first_call_alignment_node(node)
    }

    fn first_call_alignment_node(&self, node: Id) -> Option<Option<Id>> {
        let n = self.first_call_has_a_dot(node)?;
        let br = self.find_base_receiver(n);
        if self.method_on_receiver_last_line(n, Some(br), K::Array) {
            return Some(Some(n));
        }
        let dot = self.dot(n)?;
        if self.line(dot.0) != self.first_line(n) {
            return Some(None);
        }
        if self.method_on_receiver_last_line(n, Some(br), K::Begin) {
            return Some(None);
        }
        Some(Some(n))
    }

    fn get_dot_right_above(&self, node: Id) -> Option<Id> {
        let nd = self.t[node].dot?;
        let (line, col) = (self.line(nd.0), self.col(nd.0));
        self.ancestors(node).find(|&a| {
            self.dot(a)
                .is_some_and(|d| self.line(d.0) + 1 == line && self.col(d.0) == col)
        })
    }

    fn find_multiline_block_chain_node(&self, node: Id) -> Option<Option<Id>> {
        if self.block_node(node).is_some() {
            self.find_continuation_node(node)
        } else {
            self.handle_descendant_block(node)
        }
    }

    fn single_line_block_receiver(&self, r: Id) -> bool {
        is_any_block(self.kind(r)) && !self.block_multiline(r)
    }

    fn find_continuation_node(&self, node: Id) -> Option<Option<Id>> {
        let r = self.receiver(node)?;
        if self.single_line_block_receiver(r) {
            return Some(Some(self.leftmost_call_on_same_line(r)?));
        }
        let Some(dot) = self.dot(r) else {
            return Some(None);
        };
        let rr = self.receiver(r)?;
        if self.kind(rr) == K::Begin && !self.block_multiline(self.block_node(node)?) {
            return Some(Some(r));
        }
        if self.line(dot.0) <= self.last_line(rr) {
            return Some(None);
        }
        Some(Some(r))
    }

    fn leftmost_call_on_same_line(&self, n: Id) -> Option<Id> {
        let mut cur = self.unwrap_block(Some(n))?;
        while let Some(r) = self.unwrap_block(self.receiver(cur)) {
            let Some(rd) = self.dot(r) else { break };
            let cd = self.t[cur].dot?;
            if self.line(rd.0) != self.line(cd.0) {
                break;
            }
            cur = r;
        }
        Some(cur)
    }

    fn first_descendant_block(&self, n: Id) -> Option<Id> {
        let mut stack: Vec<Id> = self.t[n].children.iter().rev().copied().collect();
        while let Some(c) = stack.pop() {
            if is_any_block(self.kind(c)) {
                return Some(c);
            }
            stack.extend(self.t[c].children.iter().rev().copied());
        }
        None
    }

    fn handle_descendant_block(&self, node: Id) -> Option<Option<Id>> {
        let r = self.receiver(node)?;
        if self.single_line_block_receiver(r) {
            return Some(Some(self.leftmost_call_on_same_line(r)?));
        }
        let Some(bn) = self.first_descendant_block(node) else {
            return Some(None);
        };
        if !self.block_multiline(bn) {
            return Some(None);
        }
        if is_call(self.kind(r)) {
            Some(Some(r))
        } else {
            Some(self.parent(bn))
        }
    }

    fn first_call_has_a_dot(&self, node: Id) -> Option<Id> {
        let base = self.find_base_receiver(node);
        let mut n = self.parent(base)?;
        while self.dot(n).is_none() {
            n = self.parent(n)?;
        }
        Some(n)
    }

    // -- messages

    /// `Range#source` of source bytes, for a message.
    fn quote(&self, bytes: &[u8]) -> Quote {
        match self.source {
            Some(s) => s.quote_bytes(bytes),
            None => Quote::of_bytes(bytes, false),
        }
    }

    /// The message, with its state when it quotes binary source (built by
    /// interpolation, so an honest binary string).
    fn message(&self, node: Id, lhs: Id, rhs: Rg) -> (String, Option<State>) {
        let rhs_q = self.quote(self.text(rhs));
        let rhs_src = &rhs_q.text;
        if let Some(base) = self.base {
            let src = self.text(base);
            // `@base.source[/[^\n]*/]`, in the CRLF-normalised buffer.
            let first = match src.iter().position(|&b| b == b'\n') {
                Some(i) => src[..i].strip_suffix(b"\r").unwrap_or(&src[..i]),
                None => src,
            };
            let base_q = self.quote(first);
            let base_src = &base_q.text;
            let line = self.line(base.0) + 1;
            let state = Quote::state_of([&rhs_q, &base_q], State::BINARY);
            match self.cfg.style {
                Style::IndentedRelativeToReceiver => {
                    let m = format!(
                        "Indent `{rhs_src}` {} spaces more than `{base_src}` on line {line}.",
                        self.cfg.width
                    );
                    return (m, state);
                }
                Style::Aligned => {
                    let m = format!("Align `{rhs_src}` with `{base_src}` on line {line}.");
                    return (m, state);
                }
                Style::Indented => {}
            }
        }
        let (used, expected) = match self.hash_pair_base_column {
            Some(c) => (self.col(rhs.0) - c, self.cfg.width),
            None => (
                self.col(rhs.0) - self.indentation(lhs),
                self.correct_indentation(node),
            ),
        };
        let what = self.operation_description(node, rhs);
        let m = format!(
            "Use {expected} (not {used}) spaces for indenting {what} spanning multiple lines."
        );
        (m, None)
    }

    // -- autocorrect

    /// `autocorrect(corrector, range)`: every `AlignmentCorrector.correct`
    /// call it makes is on a source range, in upstream's order (the
    /// selector's line, then the block's lines).
    fn correction_ranges(&self, node: Id, rhs: Rg) -> Vec<Rg> {
        let Some(bn) = self.block_node(node) else {
            return vec![rhs];
        };
        // `correct_selector_only`: the whole line of `range.first_line`.
        let selector_line = self.line(rhs.0);
        let mut ranges = vec![self.line_range(selector_line)];
        // `correct_block`: `block_lines(block_node) - [selector_line]`.
        let mut lines: Vec<usize> = match self.t[bn].body {
            Some(b) => (self.line(b.0)..=self.line(b.1)).collect(),
            None => vec![],
        };
        let end_line = self.line(self.t[bn].bclose.0);
        if !lines.contains(&end_line) {
            lines.push(end_line);
        }
        ranges.extend(
            lines
                .into_iter()
                .filter(|&l| l != selector_line)
                .map(|l| self.line_range(l)),
        );
        // `"".each_line` yields nothing: an empty range is no correction.
        ranges.retain(|r| r.0 < r.1);
        ranges
    }

    /// The flattened edits (`Offense#corrections`) and upstream's
    /// corrector calls for `autocorrect(corrector, range)`.
    fn autocorrect(
        &self,
        node: Id,
        rhs: Rg,
        strings: &StringRanges,
    ) -> (Vec<Edit>, Option<Corrector>) {
        let ranges = self.correction_ranges(node, rhs);
        let delta = self.column_delta;
        let ind = Indentation {
            using_tabs: self.cfg.tabs,
            width: self.cfg.base_width,
        };
        let src = self.src;
        let mut edits: Vec<Edit> = ranges
            .iter()
            .flat_map(|&(b, e)| {
                alignment_corrector::correct_range(src, strings, b, e, delta, false, ind)
            })
            .collect();
        edits.sort_by_key(|e| (e.begin, e.end));
        if edits.is_empty() {
            return (edits, None);
        }
        let corrector = alignment_corrector::corrector(src, |c| {
            ranges.iter().try_for_each(|&(b, e)| {
                alignment_corrector::correct_range_into(c, src, strings, b, e, delta, false, ind)
            })
        });
        (edits, corrector)
    }
}

/// Runs the cop over one parsed file.
#[cfg(test)]
pub fn check(
    src: &[u8],
    idx: &LineIndex,
    parse: &ParseResult<'_>,
    cfg: &Settings,
    source: Option<&SourceFile>,
) -> Vec<Offense> {
    let root = parse.node();
    let nodes = NodeIndex::build(&root);
    check_indexed(src, idx, parse, &nodes, cfg, source)
}

/// [`check`], given the file's node index.
fn check_indexed(
    src: &[u8],
    idx: &LineIndex,
    parse: &ParseResult<'_>,
    nodes: &NodeIndex<'_>,
    cfg: &Settings,
    source: Option<&SourceFile>,
) -> Vec<Offense> {
    let root = parse.node();
    let mut pre = Precheck { src, found: false };
    pre.run(nodes);
    if !pre.found {
        return vec![];
    }
    let tree = mei::build(src, &root, cfg.numblock, cfg.itblock);
    let mut cop = Cop {
        x: Expr {
            t: &tree.nodes,
            src,
            idx,
            width: cfg.width,
            base_width: cfg.base_width,
        },
        cfg,
        base: None,
        column_delta: 0,
        hash_pair_base_column: None,
        source,
    };
    let mut strings: Option<StringRanges> = None;
    let mut offenses = vec![];
    for n in 0..cop.t.len() {
        let node = &cop.t[n];
        if !is_call(node.kind) || !node.has_recv || node.name == b"[]" || node.dot.is_none() {
            continue;
        }
        let Some(recv) = cop.receiver(n) else {
            continue;
        };
        let lhs = cop.left_hand_side(recv);
        let Some(rhs) = cop.right_hand_side(n) else {
            continue;
        };
        let Some(range) = cop.offending_range(n, lhs, rhs) else {
            continue;
        };
        let (message, message_state) = cop.message(n, lhs, rhs);
        let strings = strings.get_or_insert_with(|| StringRanges::new(src, parse));
        let (edits, corrector) = cop.autocorrect(n, range, strings);
        offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin: range.0,
            end: range.1,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }
    offenses
}

#[cfg(test)]
mod tests {
    use super::*;

    fn settings(style: Style) -> Settings {
        Settings {
            style,
            width: 2,
            base_width: 2,
            tabs: false,
            numblock: true,
            itblock: false,
        }
    }

    fn run(src: &str, style: Style) -> Vec<(String, usize, usize, Vec<Edit>)> {
        let idx = LineIndex::new(src.as_bytes());
        let result = ruby_prism::parse(src.as_bytes());
        check(src.as_bytes(), &idx, &result, &settings(style), None)
            .into_iter()
            .map(|o| (o.message, o.begin, o.end, o.edits))
            .collect()
    }

    #[test]
    fn aligned_chain() {
        let offs = run("a.b\n.c\n", Style::Aligned);
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].0, "Align `.c` with `.b` on line 1.");
        assert_eq!((offs[0].1, offs[0].2), (4, 6));
        assert_eq!(offs[0].3.len(), 1);
        assert_eq!((offs[0].3[0].begin, offs[0].3[0].end), (4, 4));
        assert_eq!(offs[0].3[0].replacement, b" ");
        assert!(run("a.b\n .c\n", Style::Aligned).is_empty());
    }

    #[test]
    fn indented_chain() {
        let offs = run("x = a\n      .b\n", Style::Indented);
        assert_eq!(offs.len(), 1);
        assert_eq!(
            offs[0].0,
            "Use 2 (not 6) spaces for indenting an expression in an assignment spanning multiple lines."
        );
        assert!(run("x = a\n  .b\n", Style::Indented).is_empty());
    }

    #[test]
    fn corrects_through_alignment_corrector() {
        let src = "a.b\n    .c do\n      x\n    end\n";
        let idx = LineIndex::new(src.as_bytes());
        let result = ruby_prism::parse(src.as_bytes());
        let offs = check(
            src.as_bytes(),
            &idx,
            &result,
            &settings(Style::Aligned),
            None,
        );
        assert_eq!(offs.len(), 1);
        let c = offs[0].corrector.as_ref().unwrap();
        // `correct_selector_only` and `correct_block` remove from each line.
        assert_eq!(c.rewrite(src.as_bytes()), b"a.b\n .c do\n   x\n end\n");
        assert_eq!(offs[0].edits.len(), 3);
        // A positive shift inserts with `insert_before` on the empty range.
        let result = ruby_prism::parse(b"a.b\n.c\n");
        let idx = LineIndex::new(b"a.b\n.c\n");
        let o = check(b"a.b\n.c\n", &idx, &result, &settings(Style::Aligned), None);
        let n = &o[0].corrector.as_ref().unwrap().nodes()[0];
        assert_eq!((n.begin, n.end, &n.insert_before[..]), (4, 4, &b" "[..]));
    }

    #[test]
    fn parenthesized_is_skipped() {
        assert!(run("(a.\n b)\n", Style::Aligned).is_empty());
    }
}
