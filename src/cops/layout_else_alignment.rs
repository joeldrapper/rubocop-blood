//! `Layout/ElseAlignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `EndKeywordAlignment`, `Alignment`,
//! `CheckAssignment`, `AlignmentCorrector.correct`) needs no tokens. What it
//! needs from the Parser AST, reconstructed here in one pre-order walk
//! (ancestors are always entered before the nodes they affect):
//!
//! * `loc.else` of Parser `if` nodes (`if`/`unless`/`elsif`; a ternary has
//!   none), of `rescue` nodes (a body with `rescue` and `else`), `case` and
//!   `case ... in`;
//! * the base of an `if`: its keyword, or for an `elsif` the keyword of the
//!   first `if`/`unless` among its `if` ancestors, which is the head of its
//!   `elsif` chain (an `elsif`'s Parser parent is always the `if` before it);
//! * `CheckAssignment`: for every assignment's value and every send's last
//!   Parser argument (a `&blk` counts, so a call with one never reaches an
//!   `if`), the head of its receiver chain; when that is an `if`, it is
//!   checked against the assignment/send (`variable` alignment) or itself
//!   and then ignored (`check_nested`). The sends include the hidden `a[i]`
//!   send of `a[i] += x` and of `a[i], b = ...`, and exclude the `=~` of
//!   `/(?<n>.)/ =~ s` (`match_with_lvasgn`);
//! * the parent of a `rescue` (through an `ensure`): `kwbegin`, `def`
//!   (whose parent may be a `send`, e.g. `private def`), a block (a lambda
//!   literal is one), `class`/`module`/`sclass`.
//!
//! The correction is `AlignmentCorrector.correct` on the `else` range alone:
//! spaces inserted before, or whitespace removed before, the keyword. With
//! `Layout/IndentationStyle: tabs` it makes no edits (the cop does not pass
//! `tab_indentation`), so the offense is not correctable.
//!
//! Upstream raises where a base is missing: for a `def` passed to
//! `recv.()` (no selector), `on_rescue` gets a `nil` base range and
//! `effective_column` raises `NoMethodError` (undefined method `line' for
//! nil); `Commissioner` rescues it and reports it at the `rescue` node. This
//! port records the same error ([`super::FileContext::cop_error`]) and skips
//! that one check. (A `rescue` whose parent is none of the above would
//! raise too, but is unreachable in valid Ruby.)

use super::nodes::Kind;
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::is_space;
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use crate::source::{LineIndex, Quote};
use ruby_prism::{Location, Node};
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/ElseAlignment";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ElseAlignment),
    notes: "Verified 0 diffs on 1.92.3: spec corpus (23), corpus own config (271), stress configs on src/* for Layout/EndAlignment EnforcedStyleAlignWith keyword/variable/start_of_line, IndentationStyle tabs (uncorrectable), Severity+AutoCorrect, Prism 3.4 (keyword and variable); adversarial (CRLF, BOM, binary, heredocs, &., _1/it blocks, directives, rescue/else parents, recv.(def) NoMethodError) at 2.7/3.1/3.3/3.4-prism; -a/-A identical. Only a non-string EnforcedStyleAlignWith goes to the bridge.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ElseAlignment;

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    /// `Layout/EndAlignment: EnforcedStyleAlignWith` is anything but
    /// `keyword` (`variable_alignment?` only tests for `:keyword`).
    variable: bool,
    indentation: Indentation,
}

impl super::NativeCop for ElseAlignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // `end_config['EnforcedStyleAlignWith'] || 'keyword'`, then `to_sym`.
        let variable = match config
            .for_cop("Layout/EndAlignment")
            .and_then(|c| c.get("EnforcedStyleAlignWith"))
        {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => false,
            Some(Value::Str(s)) | Some(Value::Sym(s)) => s != "keyword",
            Some(v) => {
                return Err(format!(
                    "unsupported Layout/EndAlignment EnforcedStyleAlignWith {}",
                    v.to_s()
                ));
            }
        };
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        // The width only matters for tab correction, which this cop never
        // asks for.
        let indentation = Indentation {
            using_tabs,
            width: 2,
        };
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings {
            variable,
            indentation,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            src: &file.source.raw,
            idx: file.source.line_index(),
            cfg: self,
            strings: OnceCell::new(),
            ignored: HashSet::new(),
            elsif_root: HashMap::new(),
            def_selector: HashMap::new(),
            match_calls: HashSet::new(),
            seen: HashSet::new(),
            offenses: Vec::new(),
        };
        let nodes = file.nodes();
        // The node kinds `enter` acts on, which the old walk entered through
        // `visit_branch_node_enter` in preorder. The one typed-field node
        // among them, the `=~` call of a `MatchWriteNode`, is skipped by
        // `match_calls` (its `MatchWriteNode` comes first).
        for id in nodes.ids_of_any(&ENTERED_KINDS) {
            w.enter(nodes.node(id));
        }
        w.offenses
    }
}

/// The kinds [`Walker::enter`] handles.
const ENTERED_KINDS: [Kind; 46] = [
    Kind::LocalVariableWriteNode,
    Kind::InstanceVariableWriteNode,
    Kind::ClassVariableWriteNode,
    Kind::GlobalVariableWriteNode,
    Kind::ConstantWriteNode,
    Kind::ConstantPathWriteNode,
    Kind::MultiWriteNode,
    Kind::LocalVariableOperatorWriteNode,
    Kind::LocalVariableOrWriteNode,
    Kind::LocalVariableAndWriteNode,
    Kind::InstanceVariableOperatorWriteNode,
    Kind::InstanceVariableOrWriteNode,
    Kind::InstanceVariableAndWriteNode,
    Kind::ClassVariableOperatorWriteNode,
    Kind::ClassVariableOrWriteNode,
    Kind::ClassVariableAndWriteNode,
    Kind::GlobalVariableOperatorWriteNode,
    Kind::GlobalVariableOrWriteNode,
    Kind::GlobalVariableAndWriteNode,
    Kind::ConstantOperatorWriteNode,
    Kind::ConstantOrWriteNode,
    Kind::ConstantAndWriteNode,
    Kind::ConstantPathOperatorWriteNode,
    Kind::ConstantPathOrWriteNode,
    Kind::ConstantPathAndWriteNode,
    Kind::CallOperatorWriteNode,
    Kind::CallOrWriteNode,
    Kind::CallAndWriteNode,
    Kind::IndexOperatorWriteNode,
    Kind::IndexOrWriteNode,
    Kind::IndexAndWriteNode,
    Kind::MatchWriteNode,
    Kind::CallNode,
    Kind::IndexTargetNode,
    Kind::IfNode,
    Kind::UnlessNode,
    Kind::BeginNode,
    Kind::DefNode,
    Kind::LambdaNode,
    Kind::SuperNode,
    Kind::ForwardingSuperNode,
    Kind::ClassNode,
    Kind::ModuleNode,
    Kind::SingletonClassNode,
    Kind::CaseNode,
    Kind::CaseMatchNode,
];

/// A byte range; also a node's identity (unique among the node kinds keyed).
type Key = (usize, usize);

fn key(n: &Node<'_>) -> Key {
    range(&n.location())
}

fn range(l: &Location<'_>) -> Key {
    (l.start() as usize, l.end() as usize)
}

/// The value of an assignment node (Parser's `ASSIGNMENTS`).
fn assignment_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value_of {
        ($($m:ident),* $(,)?) => {
            $(if let Some(x) = n.$m() { return Some(x.value()); })*
        };
    }
    value_of!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_multi_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_call_operator_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
        as_index_operator_write_node,
        as_index_or_write_node,
        as_index_and_write_node,
    );
    None
}

/// The last Parser argument of a send: a block argument if there is one,
/// else the last argument.
fn last_parser_arg<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Option<Node<'pr>> {
    if let Some(b) = block.filter(|b| b.as_block_argument_node().is_some()) {
        return Some(b);
    }
    arguments.and_then(|a| a.arguments().iter().last())
}

/// `first_part_of_call_chain`: follow receivers (a call with a literal
/// block is Parser's `block`, whose `send_node` is the call).
fn first_part_of_call_chain<'pr>(rhs: Option<Node<'pr>>) -> Option<Node<'pr>> {
    let mut cur = rhs;
    while let Some(c) = cur.as_ref().and_then(|n| n.as_call_node()) {
        cur = c.receiver();
    }
    cur
}

/// A Parser `if` node (`if`, `unless`, `elsif`, ternary, modifier).
fn is_if(n: &Node<'_>) -> bool {
    n.as_if_node().is_some() || n.as_unless_node().is_some()
}

/// Parser's `loc.else` of an `if` node.
fn if_else_loc(n: &Node<'_>) -> Option<Key> {
    if let Some(i) = n.as_if_node() {
        // A ternary has no `loc.else`.
        i.if_keyword_loc()?;
        let sub = i.subsequent()?;
        if let Some(e) = sub.as_else_node() {
            return Some(range(&e.else_keyword_loc()));
        }
        return sub.as_if_node()?.if_keyword_loc().map(|l| range(&l));
    }
    let u = n.as_unless_node()?;
    Some(range(&u.else_clause()?.else_keyword_loc()))
}

/// The `elsif` of an `if` (`elsif_conditional?`'s `else_branch`).
fn elsif_of<'pr>(n: &Node<'pr>) -> Option<ruby_prism::IfNode<'pr>> {
    n.as_if_node()?.subsequent()?.as_if_node()
}

/// An `if` node's own keyword (`loc.keyword`); none for a ternary.
fn keyword_of(n: &Node<'_>) -> Option<Key> {
    if let Some(i) = n.as_if_node() {
        return i.if_keyword_loc().map(|l| range(&l));
    }
    n.as_unless_node().map(|u| range(&u.unless_keyword_loc()))
}

/// The `else` of a body with `rescue` and `else` (Parser's `rescue` node).
fn rescue_else(body: Option<Node<'_>>) -> Option<Key> {
    let b = body?.as_begin_node()?;
    b.rescue_clause()?;
    Some(range(&b.else_clause()?.else_keyword_loc()))
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    /// Built on the first offense.
    strings: OnceCell<StringRanges>,
    /// `ignore_node`: `if` nodes already checked by `check_nested`.
    ignored: HashSet<Key>,
    /// `elsif` node -> the keyword of the `if`/`unless` heading its chain.
    elsif_root: HashMap<Key, Key>,
    /// `def` nodes whose parent is a `send` -> that send's selector (`None`
    /// for `recv.()`).
    def_selector: HashMap<Key, Option<Key>>,
    /// The `=~` calls of `match_with_lvasgn` nodes (not sends in Parser).
    match_calls: HashSet<Key>,
    seen: HashSet<Key>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    fn line(&self, byte: usize) -> usize {
        self.idx.line_of(byte)
    }

    /// `effective_column`: a BOM does not count on line 1.
    fn effective_col(&self, byte: usize) -> i64 {
        let c = self.idx.line_col(byte).1 as i64;
        if self.line(byte) == 0 && self.src.starts_with(b"\xEF\xBB\xBF") {
            c - 1
        } else {
            c
        }
    }

    fn begins_its_line(&self, byte: usize) -> bool {
        super::util::begins_its_line(self.file.source, byte)
    }

    /// `base_range.source[/^\S*/]`: the range's source up to its first
    /// whitespace.
    fn leading_word(&self, r: Key) -> Quote {
        let end = self.src[r.0..r.1]
            .iter()
            .position(|&b| is_space(b))
            .map_or(r.1, |p| r.0 + p);
        self.file.source.quote(r.0, end)
    }

    /// `start_line_range`: the line of `byte` without its leading and
    /// trailing whitespace.
    fn start_line_range(&self, byte: usize) -> Key {
        let ls = self.idx.line_start(self.line(byte));
        let mut le = ls;
        while le < self.src.len() && self.src[le] != b'\n' {
            le += 1;
        }
        let mut b = ls;
        while b < le && is_space(self.src[b]) {
            b += 1;
        }
        let mut e = le;
        while e > b && is_space(self.src[e - 1]) {
            e -= 1;
        }
        (b, e)
    }

    fn enter(&mut self, node: &Node<'_>) {
        let begin = node.location().start() as usize;
        if let Some(value) = assignment_value(node) {
            self.check_assignment((begin, node.location().end() as usize), Some(value));
        }
        if let Some(m) = node.as_match_write_node() {
            self.match_calls.insert(key(&m.call().as_node()));
        }
        if let Some(c) = node.as_call_node() {
            if self.match_calls.contains(&key(node)) {
                return;
            }
            if !c.is_safe_navigation() {
                let sel = c.message_loc().map(|l| range(&l));
                let args = c
                    .arguments()
                    .map(|a| a.arguments().iter().collect::<Vec<_>>());
                for d in c.receiver().into_iter().chain(args.into_iter().flatten()) {
                    if d.as_def_node().is_some() {
                        self.def_selector.insert(key(&d), sel);
                    }
                }
            }
            let send = super::util::send_range(&c);
            self.check_assignment(send, last_parser_arg(c.arguments(), c.block()));
            if let Some(b) = c.block().and_then(|b| b.as_block_node()) {
                self.block_rescue(begin, b.body());
            }
            return;
        }
        // The `a[i]` send inside `a[i] op= x` and `a[i], b = ...`.
        macro_rules! index {
            ($($m:ident),*) => {
                $(if let Some(x) = node.$m() {
                    let b = x.receiver().map_or(begin, |r| r.location().start() as usize);
                    let e = x.closing_loc().end() as usize;
                    let blk = x.block().map(|b| b.as_node());
                    self.check_assignment((b, e), last_parser_arg(x.arguments(), blk));
                    return;
                })*
            };
        }
        index!(
            as_index_operator_write_node,
            as_index_or_write_node,
            as_index_and_write_node
        );
        if let Some(x) = node.as_index_target_node() {
            let b = x.receiver().location().start() as usize;
            let e = x.closing_loc().end() as usize;
            let blk = x.block().map(|b| b.as_node());
            self.check_assignment((b, e), last_parser_arg(x.arguments(), blk));
            return;
        }
        if is_if(node) {
            self.record_elsif_root(node);
            self.on_if(node, None);
            return;
        }
        if let Some(b) = node.as_begin_node() {
            if let Some(kw) = b.begin_keyword_loc()
                && let Some(e) = rescue_else(Some(b.as_node()))
            {
                self.check_alignment(range(&kw), e);
            }
            return;
        }
        if let Some(d) = node.as_def_node() {
            if let Some(e) = rescue_else(d.body()) {
                let base = match self.def_selector.get(&key(node)) {
                    Some(&Some(sel)) => sel,
                    // `recv.(def ...)`: no selector, `on_rescue` raises.
                    Some(None) => {
                        self.rescue_error(d.body());
                        return;
                    }
                    None => range(&d.def_keyword_loc()),
                };
                self.check_alignment(base, e);
            }
            return;
        }
        if let Some(l) = node.as_lambda_node() {
            self.block_rescue(begin, l.body());
            return;
        }
        if let Some(s) = node.as_super_node() {
            if let Some(b) = s.block().and_then(|b| b.as_block_node()) {
                self.block_rescue(begin, b.body());
            }
            return;
        }
        if let Some(s) = node.as_forwarding_super_node() {
            if let Some(b) = s.block() {
                self.block_rescue(begin, b.body());
            }
            return;
        }
        if let Some(c) = node.as_class_node() {
            if let Some(e) = rescue_else(c.body()) {
                self.check_alignment(range(&c.class_keyword_loc()), e);
            }
            return;
        }
        if let Some(m) = node.as_module_node() {
            if let Some(e) = rescue_else(m.body()) {
                self.check_alignment(range(&m.module_keyword_loc()), e);
            }
            return;
        }
        if let Some(s) = node.as_singleton_class_node() {
            if let Some(e) = rescue_else(s.body()) {
                self.check_alignment(range(&s.class_keyword_loc()), e);
            }
            return;
        }
        if let Some(c) = node.as_case_node() {
            if let Some(e) = c.else_clause()
                && let Some(w) = c.conditions().iter().last()
                && let Some(w) = w.as_when_node()
            {
                self.check_alignment(range(&w.when_keyword_loc()), range(&e.else_keyword_loc()));
            }
            return;
        }
        if let Some(c) = node.as_case_match_node()
            && let Some(e) = c.else_clause()
            && let Some(i) = c.conditions().iter().last()
            && let Some(i) = i.as_in_node()
        {
            self.check_alignment(range(&i.in_keyword_loc()), range(&e.else_keyword_loc()));
        }
    }

    /// Records the `NoMethodError` `on_rescue` raises for the Parser `rescue`
    /// node of `body`: it starts at the body's first statement, or at the
    /// first `rescue` keyword when the body is empty.
    fn rescue_error(&self, body: Option<Node<'_>>) {
        let Some(b) = body.and_then(|b| b.as_begin_node()) else {
            return;
        };
        let start = match b.statements().and_then(|s| s.body().iter().next()) {
            Some(first) => first.location().start() as usize,
            None => match b.rescue_clause() {
                Some(r) => r.location().start() as usize,
                None => return,
            },
        };
        let (line, column) = self.idx.line_col(start);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: "NoMethodError".into(),
            message: "undefined method `line' for nil".into(),
        });
    }

    /// `on_rescue` for a block (Parser `block`/`numblock`/`itblock`)
    /// starting at `begin`.
    fn block_rescue(&mut self, begin: usize, body: Option<Node<'_>>) {
        if let Some(e) = rescue_else(body) {
            let base = self.start_line_range(begin);
            self.check_alignment(base, e);
        }
    }

    /// `CheckAssignment#check_assignment` for the assignment or send
    /// spanning `outer` with right-hand side `rhs`.
    fn check_assignment(&mut self, outer: Key, rhs: Option<Node<'_>>) {
        let Some(rhs) = first_part_of_call_chain(rhs) else {
            return;
        };
        if !is_if(&rhs) {
            return;
        }
        let rhs_key = key(&rhs);
        let base = if self.cfg.variable && self.line(rhs_key.0) <= self.line(outer.0) {
            outer
        } else {
            rhs_key
        };
        self.record_elsif_root(&rhs);
        self.check_nested(&rhs, Some(base));
    }

    fn check_nested(&mut self, node: &Node<'_>, base: Option<Key>) {
        self.on_if(node, base);
        self.ignored.insert(key(node));
    }

    /// Records the chain head for the `elsif` of `node`.
    fn record_elsif_root(&mut self, node: &Node<'_>) {
        let Some(elsif) = elsif_of(node) else {
            return;
        };
        if let Some(root) = self.root_keyword(node) {
            self.elsif_root.insert(key(&elsif.as_node()), root);
        }
    }

    /// `lineage.find { |parent| parent.if? || parent.unless? }.loc.keyword`.
    fn root_keyword(&self, node: &Node<'_>) -> Option<Key> {
        let kw = keyword_of(node)?;
        if &self.src[kw.0..kw.1] == b"elsif" {
            return self.elsif_root.get(&key(node)).copied();
        }
        Some(kw)
    }

    fn on_if(&mut self, node: &Node<'_>, base: Option<Key>) {
        if self.ignored.contains(&key(node)) {
            return;
        }
        let Some(else_loc) = if_else_loc(node) else {
            return;
        };
        if !self.begins_its_line(else_loc.0) {
            return;
        }
        let base_range = match base {
            Some(b) => Some(b),
            None => self.root_keyword(node),
        };
        if let Some(b) = base_range {
            self.check_alignment(b, else_loc);
        }
        if let Some(elsif) = elsif_of(node) {
            let elsif = elsif.as_node();
            self.record_elsif_root(&elsif);
            self.check_nested(&elsif, base);
        }
    }

    fn check_alignment(&mut self, base: Key, else_range: Key) {
        if !self.begins_its_line(else_range.0) {
            return;
        }
        let delta = self.effective_col(base.0) - self.effective_col(else_range.0);
        if delta == 0 {
            return;
        }
        if !self.seen.insert(else_range) {
            return;
        }
        let else_source = self.file.source.quote(else_range.0, else_range.1);
        let base_word = self.leading_word(base);
        let message = format!("Align `{}` with `{}`.", else_source.text, base_word.text);
        let message_state = Quote::state_of([&else_source, &base_word], State::FORMATTED_BINARY);
        let strings = self
            .strings
            .get_or_init(|| StringRanges::new(self.src, self.file.parse));
        // Upstream corrects `else_range`, a Range, so every string in the
        // file is taboo (`source_string_ranges`), not just the node's own.
        let edits = alignment_corrector::correct_range(
            self.src,
            strings,
            else_range.0,
            else_range.1,
            delta,
            false,
            self.cfg.indentation,
        );
        let corrector = alignment_corrector::corrector(self.src, |c| {
            alignment_corrector::correct_range_into(
                c,
                self.src,
                strings,
                else_range.0,
                else_range.1,
                delta,
                false,
                self.cfg.indentation,
            )
        });
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin: else_range.0,
            end: else_range.1,
            // An empty corrector makes the offense `:unsupported`.
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Offense::default()
        });
    }
}
