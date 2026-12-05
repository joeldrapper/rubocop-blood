//! `Layout/SpaceAroundKeyword`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) uses no tokens: only node locations and the
//! characters right before and after each keyword range in the buffer's
//! source. The keyword ranges, by Parser node (Prism node):
//!
//! * `and`/`or` written as words (`AndNode`/`OrNode`): the operator;
//! * `block`/`numblock`/`itblock` (`BlockNode`, `LambdaNode`): `do`, and
//!   `end` (space before only) when the block opens with `do`;
//! * `break`, `next`, `return`, `yield`, `super`, `zsuper`, `defined?`,
//!   `preexe`, `postexe`: the keyword;
//! * `case`/`case_match`: `case` and `else`; `when`, `in_pattern`,
//!   `resbody` (also of `x rescue y`), `ensure`, `if_guard`/`unless_guard`:
//!   the keyword; `rescue`: its `else`;
//! * `if`/`unless` (not ternaries): the keyword, `else` (an `elsif` is the
//!   outer node's `else` and the inner node's keyword; the second offense
//!   at the same range is dropped), `then`, and `end` (space before only;
//!   an `elsif` node has no `end` in Parser though Prism gives it one);
//! * `kwbegin` (`BeginNode` with `begin`): `begin`, and `end` (before only);
//! * `while`/`until` (not `begin ... end while`, Parser's `while_post`) and
//!   `for`: `do`, `end` (before only) when there is a `do`, and for loops
//!   the keyword;
//! * `match_pattern_p` (`x in pat`): `in`; `match_pattern` (`x => pat`)
//!   only for a target Ruby below 3.0;
//! * `send` `!` written as `not`: the selector.
//!
//! `preceded_by_operator?` walks the Parser ancestors: a stack of the
//! Prism ancestors classified as Parser sees them (a call with a literal
//! block is a `send` inside a `block`, `[]`/`[]=` are operator sends,
//! including the hidden `a[i]` of `a[i] += x` and `a[i], b = ...`; the `=~`
//! of `/(?<n>.)/ =~ s` is a `match_with_lvasgn`; Prism's `ArgumentsNode` has
//! no Parser node).
//!
//! A space is inserted before or after the keyword. The JSON output keeps
//! only the first offense per range (`Cop::Base#add_offense`), so a keyword
//! missing both spaces reports only the space before.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, Visit};
use std::collections::HashSet;
use std::mem::Discriminant;

pub const COP_NAME: &str = "Layout/SpaceAroundKeyword";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceAroundKeyword),
    notes: "Verified, 0 diffs: spec corpus (69), corpus own config (515), corpus src under SpaceBeforeBlockBraces no_space / no_space+disabled / Prism 3.4 / Prism 3.4+no_space (258 each), adversarial at default (2.7), 2.7/3.0/3.3/3.4 Prism (CRLF, BOM, UTF-8, binary, Shift_JIS, heredocs, directives, &., _1/it, not, super/yield, operator ancestors); -a/-A identical on all of those plus discourse (257 corrections). No own options; nothing goes to the bridge.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceAroundKeyword;

struct Settings {
    /// `target_ruby_version >= 3.0`: `match_pattern` (`=>`) is skipped.
    ruby30: bool,
    /// `Layout/SpaceBeforeBlockBraces` enabled with `EnforcedStyle:
    /// no_space` (`block_brace_with_no_space_style?`).
    brace_no_space: bool,
}

impl super::NativeCop for SpaceAroundKeyword {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        let brace_no_space = config
            .for_cop("Layout/SpaceBeforeBlockBraces")
            .is_some_and(|c| {
                // `fetch('Enabled', true) && ['EnforcedStyle'] == 'no_space'`
                c.get("Enabled").is_none_or(Value::truthy)
                    && matches!(c.get("EnforcedStyle"), Some(Value::Str(s)) if s == "no_space")
            });
        Ok(Box::new(Settings {
            ruby30: config.target_ruby_version() >= 3.0,
            brace_no_space,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let enc = file.source.encoding();
        let mut v = Checker {
            settings: self,
            file: file.source,
            src: &file.source.raw,
            decode_before: enc.name != "UTF-8" && !enc.is_binary(),
            stack: vec![],
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// A Prism ancestor as `preceded_by_operator?` sees its Parser node.
#[derive(Clone, Copy)]
enum Kind {
    /// A `send`; `true` for an operator method.
    Send(bool),
    /// A `send` with a literal block: the `send`, then the `block`.
    SendInBlock(bool),
    /// `and`/`or` (any spelling) or `irange`/`erange`.
    OpStop,
    /// No Parser node (Prism's `ArgumentsNode`).
    Transparent,
    /// Any other node: the walk stops there.
    Other,
}

struct Entry<'pr> {
    kind: Kind,
    start: usize,
    end: usize,
    tag: Discriminant<Node<'pr>>,
}

/// Which ancestors `preceded_by_operator?` sees for a keyword's node.
#[derive(Clone, Copy)]
enum Prec<'pr> {
    /// Its node's parent is never a `send` (`when`, `resbody`, `ensure`,
    /// ...): never preceded.
    Never,
    /// The node with this range and type, found on the stack; for a block,
    /// also skip the call that owns it (Parser's `block` is the call's
    /// parent, not its child).
    Node {
        start: usize,
        end: usize,
        tag: Discriminant<Node<'pr>>,
        skip_owner: bool,
    },
}

struct Checker<'a, 'pr> {
    settings: &'a Settings,
    file: &'a crate::source::SourceFile,
    src: &'a [u8],
    /// The file's encoding may have ASCII bytes inside multibyte
    /// characters: find the character before a keyword by decoding.
    decode_before: bool,
    stack: Vec<Entry<'pr>>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

const ACCEPT_LEFT_PAREN: &[&[u8]] = &[
    b"break",
    b"defined?",
    b"next",
    b"not",
    b"rescue",
    b"super",
    b"yield",
];

fn is_operator_method(name: &[u8]) -> bool {
    OPERATOR_METHODS.contains(&name)
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn classify(node: &Node<'_>) -> Kind {
    if let Some(call) = node.as_call_node() {
        if call.is_safe_navigation() {
            return Kind::Other; // csend
        }
        let op = is_operator_method(call.name().as_slice());
        return if call.block().is_some_and(|b| b.as_block_node().is_some()) {
            Kind::SendInBlock(op)
        } else {
            Kind::Send(op)
        };
    }
    match node {
        Node::AndNode { .. } | Node::OrNode { .. } | Node::RangeNode { .. } => Kind::OpStop,
        // `a[i], b = ...`: `(send a :[]= i)`.
        Node::IndexTargetNode { .. } => Kind::Send(true),
        Node::ArgumentsNode { .. } => Kind::Transparent,
        _ => Kind::Other,
    }
}

impl<'pr> Checker<'_, 'pr> {
    fn push(&mut self, node: &Node<'pr>, kind: Kind) {
        let (start, end) = range(&node.location());
        self.stack.push(Entry {
            kind,
            start,
            end,
            tag: std::mem::discriminant(node),
        });
    }

    fn prec(node: &Node<'pr>, skip_owner: bool) -> Prec<'pr> {
        let (start, end) = range(&node.location());
        Prec::Node {
            start,
            end,
            tag: std::mem::discriminant(node),
            skip_owner,
        }
    }

    /// `preceded_by_operator?`
    fn preceded_by_operator(&self, prec: Prec<'pr>) -> bool {
        let Prec::Node {
            start,
            end,
            tag,
            skip_owner,
        } = prec
        else {
            return false;
        };
        let mut i = self.stack.len();
        while i > 0 {
            let e = &self.stack[i - 1];
            if e.start == start && e.end == end && e.tag == tag {
                i -= 1;
            } else {
                break;
            }
        }
        if skip_owner && i > 0 {
            i -= 1;
        }
        for e in self.stack[..i].iter().rev() {
            match e.kind {
                Kind::OpStop => return true,
                Kind::Transparent | Kind::Send(false) => {}
                Kind::Send(true) => return true,
                Kind::SendInBlock(op) => return op,
                Kind::Other => return false,
            }
        }
        false
    }

    /// `space_before_missing?`: the character before is not one of
    /// `[\s(|{\[;,*=]`.
    fn space_before_missing(&self, begin: usize) -> bool {
        if begin == 0 {
            return false;
        }
        let b = self.src[begin - 1];
        let in_set = |c: u8| {
            matches!(
                c,
                b' ' | b'\t'
                    | b'\n'
                    | 0x0b
                    | 0x0c
                    | b'\r'
                    | b'('
                    | b'|'
                    | b'{'
                    | b'['
                    | b';'
                    | b','
                    | b'*'
                    | b'='
            )
        };
        if !in_set(b) {
            // Not in the set, whatever character the byte belongs to.
            return true;
        }
        if self.decode_before {
            // The byte may end a multibyte character: decode the line up to
            // the keyword and look at its last character.
            let start = super::util::line_start_of(self.file, begin);
            let text = self.file.text(start, begin);
            return match text.chars().last() {
                Some(c) if c.is_ascii() => !in_set(c as u8),
                Some(_) => true,
                // The keyword starts its line: the character before is the
                // line break.
                None => false,
            };
        }
        false
    }

    /// `space_after_missing?`
    fn space_after_missing(&self, begin: usize, end: usize) -> bool {
        let Some(&c) = self.src.get(end) else {
            return false; // `accepted_opening_delimiter?` without a char
        };
        let kw = &self.src[begin..end];
        if c == b'[' && (kw == b"super" || kw == b"yield") {
            return false;
        }
        if c == b'(' && ACCEPT_LEFT_PAREN.contains(&kw) {
            return false;
        }
        let next = self.src.get(end + 1).copied();
        if c == b'&' && next == Some(b'.') {
            return false;
        }
        if kw == b"super" && c == b':' && next == Some(b':') {
            return false;
        }
        !matches!(
            c,
            b' ' | b'\t'
                | b'\n'
                | 0x0b
                | 0x0c
                | b'\r'
                | b';'
                | b','
                | b'#'
                | b'\\'
                | b')'
                | b'}'
                | b']'
                | b'.'
        )
    }

    fn add(&mut self, begin: usize, end: usize, before: bool) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        let source = self.file.text(begin, end);
        let message = if before {
            format!("Space before keyword `{source}` is missing.")
        } else {
            format!("Space after keyword `{source}` is missing.")
        };
        // `corrector.insert_before(range, ' ')` / `insert_after(range, ' ')`.
        let mut corrector = Corrector::new(self.file.raw.len());
        let inserted = if before {
            corrector.insert_before(begin, end, b" ".to_vec())
        } else {
            corrector.insert_after(begin, end, b" ".to_vec())
        };
        debug_assert!(inserted.is_ok());
        let mut offense = super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![]),
        );
        offense.corrector = Some(corrector);
        self.offenses.push(offense);
    }

    /// `check_keyword`. `brace_after` is the start of the `{` of the block
    /// the node is the call of (`block_brace_with_no_space_style?`).
    fn check_keyword(&mut self, loc: &Location<'pr>, prec: Prec<'pr>, brace_after: Option<usize>) {
        let (begin, end) = range(loc);
        if self.space_before_missing(begin) && !self.preceded_by_operator(prec) {
            self.add(begin, end, true);
        }
        if !self.space_after_missing(begin, end) {
            return;
        }
        if self.settings.brace_no_space && brace_after == Some(end) {
            return;
        }
        self.add(begin, end, false);
    }

    /// `check_end`: only the space before.
    fn check_end(&mut self, loc: &Location<'pr>) {
        let (begin, end) = range(loc);
        if self.space_before_missing(begin) {
            self.add(begin, end, true);
        }
    }

    /// `check(node, %i[begin end], DO)` for blocks and loops: `do`, then
    /// `end` when the node opens with `do`.
    fn check_do_end(
        &mut self,
        opening: Option<Location<'pr>>,
        closing: Option<Location<'pr>>,
        prec: Prec<'pr>,
    ) {
        let Some(opening) = opening.filter(|o| o.as_slice() == b"do") else {
            return;
        };
        self.check_keyword(&opening, prec, None);
        if let Some(closing) = closing {
            self.check_end(&closing);
        }
    }

    fn else_keyword(subsequent: Option<Node<'pr>>) -> Option<Location<'pr>> {
        let node = subsequent?;
        if let Some(e) = node.as_else_node() {
            return Some(e.else_keyword_loc());
        }
        node.as_if_node().and_then(|i| i.if_keyword_loc())
    }

    /// `on_if`: keyword, else, `then`, end.
    fn check_if(
        &mut self,
        node: &Node<'pr>,
        keyword: Location<'pr>,
        else_loc: Option<Location<'pr>>,
        then_loc: Option<Location<'pr>>,
        end_loc: Option<Location<'pr>>,
    ) {
        let prec = Self::prec(node, false);
        self.check_keyword(&keyword, prec, None);
        if let Some(e) = else_loc {
            self.check_keyword(&e, prec, None);
        }
        if let Some(t) = then_loc.filter(|t| t.as_slice() == b"then") {
            self.check_keyword(&t, prec, None);
        }
        if keyword.as_slice() != b"elsif"
            && let Some(e) = end_loc
        {
            self.check_end(&e);
        }
    }

    /// `while`/`until`: `check(node, %i[begin end keyword])`.
    fn check_loop(
        &mut self,
        node: &Node<'pr>,
        keyword: Location<'pr>,
        do_loc: Option<Location<'pr>>,
        end_loc: Option<Location<'pr>>,
    ) {
        let prec = Self::prec(node, false);
        self.check_do_end(do_loc, end_loc, prec);
        self.check_keyword(&keyword, prec, None);
    }

    /// The hidden `a[i]` send of `a[i] op= x`: its receiver and arguments
    /// sit under an operator send; the value under the `op_asgn`.
    fn visit_index_write(
        &mut self,
        node: &Node<'pr>,
        receiver: Option<Node<'pr>>,
        arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
        block: Option<ruby_prism::BlockArgumentNode<'pr>>,
        value: Node<'pr>,
    ) {
        self.push(node, Kind::Send(true));
        if let Some(r) = receiver {
            self.visit(&r);
        }
        if let Some(a) = arguments {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = block {
            self.visit_block_argument_node(&b);
        }
        self.stack.pop();
        self.visit(&value);
    }
}

impl<'pr> Visit<'pr> for Checker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let kind = classify(&node);
        self.push(&node, kind);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    // Reached without the enter hook from their parents' typed fields;
    // Parser's `block_pass`/`splat` stop the ancestor walk.
    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        self.push(&node.as_node(), Kind::Other);
        ruby_prism::visit_block_argument_node(self, node);
        self.stack.pop();
    }

    fn visit_splat_node(&mut self, node: &ruby_prism::SplatNode<'pr>) {
        self.push(&node.as_node(), Kind::Other);
        ruby_prism::visit_splat_node(self, node);
        self.stack.pop();
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.visit_index_write(
            &node.as_node(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.value(),
        );
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.visit_index_write(
            &node.as_node(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.value(),
        );
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.visit_index_write(
            &node.as_node(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.value(),
        );
    }

    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'pr>) {
        let op = node.operator_loc();
        if op.as_slice() == b"and" {
            self.check_keyword(&op, Self::prec(&node.as_node(), false), None);
        }
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'pr>) {
        let op = node.operator_loc();
        if op.as_slice() == b"or" {
            self.check_keyword(&op, Self::prec(&node.as_node(), false), None);
        }
        ruby_prism::visit_or_node(self, node);
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.check_do_end(
            Some(node.opening_loc()),
            Some(node.closing_loc()),
            Self::prec(&node.as_node(), true),
        );
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.check_do_end(
            Some(node.opening_loc()),
            Some(node.closing_loc()),
            Self::prec(&node.as_node(), false),
        );
        ruby_prism::visit_lambda_node(self, node);
    }

    fn visit_break_node(&mut self, node: &ruby_prism::BreakNode<'pr>) {
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            None,
        );
        ruby_prism::visit_break_node(self, node);
    }

    fn visit_next_node(&mut self, node: &ruby_prism::NextNode<'pr>) {
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            None,
        );
        ruby_prism::visit_next_node(self, node);
    }

    fn visit_return_node(&mut self, node: &ruby_prism::ReturnNode<'pr>) {
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            None,
        );
        ruby_prism::visit_return_node(self, node);
    }

    fn visit_yield_node(&mut self, node: &ruby_prism::YieldNode<'pr>) {
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            None,
        );
        ruby_prism::visit_yield_node(self, node);
    }

    fn visit_defined_node(&mut self, node: &ruby_prism::DefinedNode<'pr>) {
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            None,
        );
        ruby_prism::visit_defined_node(self, node);
    }

    fn visit_pre_execution_node(&mut self, node: &ruby_prism::PreExecutionNode<'pr>) {
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            None,
        );
        ruby_prism::visit_pre_execution_node(self, node);
    }

    fn visit_post_execution_node(&mut self, node: &ruby_prism::PostExecutionNode<'pr>) {
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            None,
        );
        ruby_prism::visit_post_execution_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let brace = node
            .block()
            .and_then(|b| b.as_block_node())
            .map(|b| b.opening_loc().start() as usize);
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            brace,
        );
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        let brace = node.block().map(|b| b.opening_loc().start() as usize);
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            brace,
        );
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_case_node(&mut self, node: &ruby_prism::CaseNode<'pr>) {
        let prec = Self::prec(&node.as_node(), false);
        self.check_keyword(&node.case_keyword_loc(), prec, None);
        if let Some(e) = node.else_clause() {
            self.check_keyword(&e.else_keyword_loc(), prec, None);
        }
        ruby_prism::visit_case_node(self, node);
    }

    fn visit_case_match_node(&mut self, node: &ruby_prism::CaseMatchNode<'pr>) {
        let prec = Self::prec(&node.as_node(), false);
        self.check_keyword(&node.case_keyword_loc(), prec, None);
        if let Some(e) = node.else_clause() {
            self.check_keyword(&e.else_keyword_loc(), prec, None);
        }
        ruby_prism::visit_case_match_node(self, node);
    }

    fn visit_when_node(&mut self, node: &ruby_prism::WhenNode<'pr>) {
        self.check_keyword(&node.when_keyword_loc(), Prec::Never, None);
        ruby_prism::visit_when_node(self, node);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        self.check_keyword(&node.in_keyword_loc(), Prec::Never, None);
        ruby_prism::visit_in_node(self, node);
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        self.check_keyword(&node.ensure_keyword_loc(), Prec::Never, None);
        ruby_prism::visit_ensure_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        self.check_keyword(&node.keyword_loc(), Prec::Never, None);
        ruby_prism::visit_rescue_node(self, node);
    }

    fn visit_rescue_modifier_node(&mut self, node: &ruby_prism::RescueModifierNode<'pr>) {
        self.check_keyword(&node.keyword_loc(), Prec::Never, None);
        ruby_prism::visit_rescue_modifier_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        if let Some(b) = node.begin_keyword_loc() {
            // `on_kwbegin`: `check(node, %i[begin end], nil)`
            self.check_keyword(&b, Self::prec(&node.as_node(), false), None);
            if let Some(e) = node.end_keyword_loc() {
                self.check_end(&e);
            }
        }
        // `on_rescue`: its `else`.
        if node.rescue_clause().is_some()
            && let Some(e) = node.else_clause()
        {
            self.check_keyword(&e.else_keyword_loc(), Prec::Never, None);
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'pr>) {
        self.check_do_end(
            node.do_keyword_loc(),
            Some(node.end_keyword_loc()),
            Self::prec(&node.as_node(), false),
        );
        ruby_prism::visit_for_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        // A ternary has no keyword.
        if let Some(keyword) = node.if_keyword_loc() {
            self.check_if(
                &node.as_node(),
                keyword,
                Self::else_keyword(node.subsequent()),
                node.then_keyword_loc(),
                node.end_keyword_loc(),
            );
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.check_if(
            &node.as_node(),
            node.unless_keyword_loc(),
            node.else_clause().map(|e| e.else_keyword_loc()),
            node.then_keyword_loc(),
            node.end_keyword_loc(),
        );
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        if !node.is_begin_modifier() {
            self.check_loop(
                &node.as_node(),
                node.while_keyword_loc(),
                node.do_keyword_loc(),
                node.end_keyword_loc(),
            );
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        if !node.is_begin_modifier() {
            self.check_loop(
                &node.as_node(),
                node.until_keyword_loc(),
                node.do_keyword_loc(),
                node.end_keyword_loc(),
            );
        }
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        // `match_pattern_p`, or `match_pattern` for Ruby 2.7.
        self.check_keyword(
            &node.keyword_loc(),
            Self::prec(&node.as_node(), false),
            None,
        );
        ruby_prism::visit_match_predicate_node(self, node);
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        if !self.settings.ruby30 {
            self.check_keyword(
                &node.operator_loc(),
                Self::prec(&node.as_node(), false),
                None,
            );
        }
        ruby_prism::visit_match_required_node(self, node);
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        // `on_send` for `prefix_not?`: `!` with a receiver, spelled `not`.
        if node.name().as_slice() == b"!"
            && node.receiver().is_some()
            && !node.is_safe_navigation()
            && let Some(sel) = node.message_loc()
            && sel.as_slice() == b"not"
        {
            self.check_keyword(&sel, Self::prec(&node.as_node(), false), None);
        }
        ruby_prism::visit_call_node(self, node);
    }
}
