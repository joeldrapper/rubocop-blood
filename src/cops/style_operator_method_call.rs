//! `Style/OperatorMethodCall`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags the dot of a `send` (not `csend`: the cop
//! has no `on_csend`) to one of `RESTRICT_ON_SEND`'s operator methods, called
//! with a dot (`.` or `::`), whose receiver is not a `const` (Prism's
//! `ConstantReadNode`, `ConstantPathNode` and `SourceEncodingNode`, since
//! `__ENCODING__` is `(const (const nil :Encoding) :UTF_8)`), with exactly one
//! Parser argument (a `&blk` counts) and no literal block, unless
//!
//! * the call's Parser parent is a `send` (Prism: a call's receiver or
//!   argument, the receiver of a `Call*Write`/`CallTarget`, the receiver or
//!   an argument of an `Index*Write`/`IndexTarget`), the call is
//!   parenthesized and the argument's first Parser child is truthy
//!   ([`first_child_truthy`]): `foo.+(@bar).baz` is accepted while
//!   `foo.+(bar).baz` (a receiverless `send`) is not; or
//! * the argument is a splat, forwarded argument or block pass, or a hash
//!   (braced or not) whose first element is a double splat.
//!
//! Under parser_whitequark a spaced sign folds into the numeric literal
//! below any postfix calls (`- 1.+(2)` is `(send (int -1) :+ (int 2))`),
//! where Prism has a `-@`/`+@` call around `1.+(2)`
//! (`util::signed_numeric_operand`): that operand takes the sign call's
//! Parser parent, and it starts at the sign.
//!
//! The correction: when the call is "chained" (its Parser parent is a
//! `send`/`csend` and the call is not that parent's first argument, or is the
//! first argument of a binary operator other than `[]`), the parenthesized
//! call's parentheses are removed with `ParenthesesCorrector` (ported in
//! [`parentheses_corrector`]) plus a space after the selector, and the call
//! is wrapped in parentheses; then the dot becomes a space, and a space is
//! inserted after the selector when the argument touches it, or when the call
//! is parenthesized and not chained.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/OperatorMethodCall";

const MSG: &str = "Redundant dot detected.";

const RESTRICT_ON_SEND: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"!=", b"!~",
];

/// rubocop-ast's `OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OperatorMethodCall),
    notes: "no options; 0 diffs: spec corpus (offenses, autocorrect -a/-A), 10 corpus variants (offenses, -a/-A), \
            edge fixtures at TargetRubyVersion 2.7 (whitequark) and 3.4 (Prism), offenses and -a/-A; \
            quirk reproduced: `foo.+(arg).baz` is accepted when the argument's first Parser child is truthy \
            (`@bar`, `x.y`, `::Bar`) and flagged when it is nil/absent (`bar`, `Bar`, `nil`, `[]`, `:\"\"`, \
            `%s()`, empty heredoc, and, under Prism only, `\"\\<newline>\"`); `it` depends on the engine",
};

pub struct OperatorMethodCall;

struct Configured {
    /// `it` is `(lvar :it)` (Prism translation, target 3.4+), not
    /// `(send nil :it)`.
    it_lvar: bool,
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for OperatorMethodCall {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            it_lvar: config.parser_engine() != "parser_whitequark"
                && config.target_ruby_version() >= 3.4,
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let buf = parentheses_corrector::Buffer::new(file.source);
        let mut w = Walker {
            buf: &buf,
            it_lvar: self.it_lvar,
            whitequark: self.whitequark,
            signs: HashMap::new(),
            ctx: None,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// The Parser `send`/`csend` parent of a node.
#[derive(Clone, Copy)]
struct Parent {
    /// `send_type?` (not `csend`).
    send: bool,
    /// The node is the parent's `first_argument`.
    first_arg: bool,
    /// `parent.binary_operation? && !parent.method?(:[])`.
    binop_not_index: bool,
}

struct Walker<'b, 'a> {
    buf: &'b parentheses_corrector::Buffer<'a>,
    it_lvar: bool,
    whitequark: bool,
    /// A folded literal's start to its spaced sign's start (whitequark).
    signs: HashMap<usize, usize>,
    /// The range of the child about to be visited, with its Parser parent.
    ctx: Option<(usize, usize, Parent)>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// `binary_operation?` of a call: an operator method whose selector does not
/// start the expression.
fn binary_operation(name: &[u8], start: usize, selector: Option<usize>) -> bool {
    selector.is_some_and(|s| s != start) && OPERATOR_METHODS.contains(&name)
}

impl Walker<'_, '_> {
    fn with_ctx(&mut self, node: &Node<'_>, parent: Option<Parent>) {
        let (b, e) = range(node);
        self.ctx = parent.map(|p| (b, e, p));
        self.visit(node);
        self.ctx = None;
    }

    /// The receiver and arguments of a send-shaped parent.
    fn visit_send_children<'pr>(
        &mut self,
        receiver: Option<Node<'pr>>,
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        send: bool,
        binop_not_index: bool,
    ) {
        if let Some(r) = receiver {
            let p = Parent {
                send,
                first_arg: false,
                binop_not_index: false,
            };
            self.with_ctx(&r, Some(p));
        }
        if let Some(a) = args {
            for (i, arg) in a.arguments().iter().enumerate() {
                let p = Parent {
                    send,
                    first_arg: i == 0,
                    binop_not_index,
                };
                self.with_ctx(&arg, Some(p));
            }
        }
    }

    fn check(&mut self, call: &ruby_prism::CallNode<'_>, parent: Option<Parent>) {
        let Some(dot) = call.call_operator_loc() else {
            return;
        };
        if call.is_safe_navigation() || !RESTRICT_ON_SEND.contains(&call.name().as_slice()) {
            return;
        }
        let Some(receiver) = call.receiver() else {
            return;
        };
        if receiver.as_constant_read_node().is_some()
            || receiver.as_constant_path_node().is_some()
            || receiver.as_source_encoding_node().is_some()
        {
            return;
        }
        if call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        let mut args: Vec<Node<'_>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = call.block() {
            args.push(b);
        }
        if args.len() != 1 {
            return;
        }
        let rhs = args.pop().unwrap();
        let parenthesized = call.closing_loc().is_some_and(|c| c.as_slice() == b")");
        // `method_call_with_parenthesized_arg?`
        if parent.is_some_and(|p| p.send) && parenthesized && self.first_child_truthy(&rhs) {
            return;
        }
        if invalid_syntax_argument(&rhs) {
            return;
        }
        let (db, de) = (dot.start() as usize, dot.end() as usize);
        let sel = call.message_loc().expect("operator call has a selector");
        let (sb, se) = (sel.start() as usize, sel.end() as usize);
        let (nb, ne) = range(&call.as_node());
        let nb = self.signs.get(&nb).copied().unwrap_or(nb);
        // `chained?`
        let chained = parent.is_some_and(|p| !p.first_arg || p.binop_not_index);
        let rhs_begin = rhs.location().start() as usize;
        let mut c = Corrector::new(self.buf.source.raw.len());
        if chained {
            if parenthesized {
                let open = call.opening_loc().expect("parenthesized");
                let close = call.closing_loc().expect("parenthesized");
                parentheses_corrector::correct(
                    self.buf,
                    &mut c,
                    (open.start() as usize, open.end() as usize),
                    (close.start() as usize, close.end() as usize),
                    Some(rhs),
                );
                let _ = c.insert_after(sb, se, b" ".to_vec());
            }
            let _ = c.wrap(nb, ne, b"(".to_vec(), b")".to_vec());
        }
        let _ = c.replace(db, de, b" ".to_vec());
        // `insert_space_after?`
        if se == rhs_begin || (!chained && parenthesized) {
            let _ = c.insert_after(sb, se, b" ".to_vec());
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: db,
            end: de,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        });
    }

    /// Whether the Parser node's `children.first` is truthy.
    fn first_child_truthy(&self, node: &Node<'_>) -> bool {
        match node {
            Node::CallNode { .. } => {
                let c = node.as_call_node().unwrap();
                c.receiver().is_some() || c.block().is_some_and(|b| b.as_block_node().is_some())
            }
            Node::ConstantReadNode { .. }
            | Node::NilNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::SelfNode { .. }
            | Node::RedoNode { .. }
            | Node::RetryNode { .. }
            | Node::ConstantWriteNode { .. } => false,
            Node::ItLocalVariableReadNode { .. } => self.it_lvar,
            Node::StringNode { .. } => {
                // An empty heredoc or percent string (`%q()`, `%Q()`,
                // `%()`) is a childless `(dstr)`; `''` is `(str "")`. Under
                // Prism's translator (not whitequark, where it is
                // `(str "")`), a multi-line `"..."`, split per line, that
                // unescapes to nothing (`"\<newline>"`) is `(dstr)` too.
                let s = node.as_string_node().unwrap();
                !(s.unescaped().is_empty()
                    && s.opening_loc().is_some_and(|o| {
                        let o = o.as_slice();
                        o.starts_with(b"<<")
                            || o.starts_with(b"%")
                            || (!self.whitequark
                                && o == b"\""
                                && s.content_loc().as_slice().contains(&b'\n'))
                    }))
            }
            Node::SymbolNode { .. } => {
                // A quoted symbol with no content (`:""`, `:''`, `%s()`) is
                // a childless `(dsym)`, as is a multi-line interpolating one
                // that unescapes to nothing (`:"\<newline>"`).
                let s = node.as_symbol_node().unwrap();
                let (Some(open), Some(_)) = (s.opening_loc(), s.closing_loc()) else {
                    return true;
                };
                let content = s.content_loc().as_slice();
                let interpolating = !(open.as_slice().ends_with(b"'")
                    || open.as_slice().starts_with(b"%s"));
                !(content.is_empty()
                    || (interpolating && content.contains(&b'\n') && s.unescaped().is_empty()))
            }
            Node::XStringNode { .. } => !node.as_x_string_node().unwrap().unescaped().is_empty(),
            Node::ArrayNode { .. } => !node.as_array_node().unwrap().elements().is_empty(),
            Node::HashNode { .. } => !node.as_hash_node().unwrap().elements().is_empty(),
            Node::RangeNode { .. } => node.as_range_node().unwrap().left().is_some(),
            Node::FlipFlopNode { .. } => node.as_flip_flop_node().unwrap().left().is_some(),
            Node::ParenthesesNode { .. } => node.as_parentheses_node().unwrap().body().is_some(),
            Node::CaseNode { .. } => node.as_case_node().unwrap().predicate().is_some(),
            Node::BeginNode { .. } => {
                let b = node.as_begin_node().unwrap();
                b.statements().is_some()
                    || b.rescue_clause().is_some()
                    || b.ensure_clause().is_some()
                    || b.else_clause().is_some()
            }
            Node::YieldNode { .. } => node.as_yield_node().unwrap().arguments().is_some(),
            Node::SuperNode { .. } => {
                let s = node.as_super_node().unwrap();
                s.arguments().is_some() || s.block().is_some()
            }
            Node::ForwardingSuperNode { .. } => {
                node.as_forwarding_super_node().unwrap().block().is_some()
            }
            Node::ReturnNode { .. } => node.as_return_node().unwrap().arguments().is_some(),
            Node::BreakNode { .. } => node.as_break_node().unwrap().arguments().is_some(),
            Node::NextNode { .. } => node.as_next_node().unwrap().arguments().is_some(),
            _ => true,
        }
    }
}

/// `invalid_syntax_argument?`
fn invalid_syntax_argument(arg: &Node<'_>) -> bool {
    let invalid = |n: &Node<'_>| {
        matches!(
            n,
            Node::SplatNode { .. }
                | Node::AssocSplatNode { .. }
                | Node::ForwardingArgumentsNode { .. }
                | Node::BlockArgumentNode { .. }
        )
    };
    if let Some(h) = arg.as_hash_node() {
        h.elements().iter().next().is_some_and(|n| invalid(&n))
    } else if let Some(h) = arg.as_keyword_hash_node() {
        h.elements().iter().next().is_some_and(|n| invalid(&n))
    } else {
        invalid(arg)
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let ctx = self.ctx.take();
        let me = range(&node.as_node());
        let parent = ctx.and_then(|(b, e, p)| ((b, e) == me).then_some(p));
        if self.whitequark
            && let Some((operand, lit)) = super::util::signed_numeric_operand(node)
        {
            // No `-@` send in Parser: the operand is the sign call's node.
            self.signs.insert(lit.location().start() as usize, me.0);
            self.with_ctx(&operand, parent);
            return;
        }
        self.check(node, parent);
        let start = node.location().start() as usize;
        let name = node.name();
        let name = name.as_slice();
        let binop = binary_operation(name, start, node.message_loc().map(|m| m.start() as usize))
            && name != b"[]";
        self.visit_send_children(
            node.receiver(),
            node.arguments(),
            !node.is_safe_navigation(),
            binop,
        );
        if let Some(b) = node.block() {
            self.with_ctx(&b, None);
        }
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `match_with_lvasgn`: its `=~` is no `send`.
        self.ctx = None;
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.with_ctx(&r, None);
        }
        if let Some(a) = call.arguments() {
            for arg in a.arguments().iter() {
                self.with_ctx(&arg, None);
            }
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.ctx = None;
        self.visit_send_children(node.receiver(), None, !node.is_safe_navigation(), false);
        self.with_ctx(&node.value(), None);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.ctx = None;
        self.visit_send_children(node.receiver(), None, !node.is_safe_navigation(), false);
        self.with_ctx(&node.value(), None);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.ctx = None;
        self.visit_send_children(node.receiver(), None, !node.is_safe_navigation(), false);
        self.with_ctx(&node.value(), None);
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.ctx = None;
        self.visit_send_children(
            Some(node.receiver()),
            None,
            !node.is_safe_navigation(),
            false,
        );
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.ctx = None;
        self.visit_send_children(
            node.receiver(),
            node.arguments(),
            !node.is_safe_navigation(),
            false,
        );
        if let Some(b) = node.block() {
            self.with_ctx(&b.as_node(), None);
        }
        self.with_ctx(&node.value(), None);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.ctx = None;
        self.visit_send_children(
            node.receiver(),
            node.arguments(),
            !node.is_safe_navigation(),
            false,
        );
        if let Some(b) = node.block() {
            self.with_ctx(&b.as_node(), None);
        }
        self.with_ctx(&node.value(), None);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.ctx = None;
        self.visit_send_children(
            node.receiver(),
            node.arguments(),
            !node.is_safe_navigation(),
            false,
        );
        if let Some(b) = node.block() {
            self.with_ctx(&b.as_node(), None);
        }
        self.with_ctx(&node.value(), None);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        // `(send recv :[]= args...)`: a binary operation.
        self.ctx = None;
        self.visit_send_children(
            Some(node.receiver()),
            node.arguments(),
            !node.is_safe_navigation(),
            true,
        );
        if let Some(b) = node.block() {
            self.with_ctx(&b.as_node(), None);
        }
    }
}

/// Upstream's `ParenthesesCorrector` (`rubocop/cop/correctors/
/// parentheses_corrector.rb`) for any node with `loc.begin`/`loc.end`
/// parentheses (here a parenthesized `send`), given those locations and the
/// node's last child. Every range is computed on Parser's buffer source
/// ([`Buffer`]) and mapped back to raw bytes for the corrector. The ternary
/// branch (`ternary_condition?`) is left out: it needs an `if` parent.
pub mod parentheses_corrector {
    use crate::corrector::Corrector;
    use crate::source::SourceFile;
    use ruby_prism::{Node, Visit};
    use std::borrow::Cow;

    /// `processed_source.buffer.source` (UTF-8, CRLF as LF) with the map
    /// between its offsets and raw byte offsets.
    pub struct Buffer<'a> {
        pub source: &'a SourceFile,
        pub src: Cow<'a, [u8]>,
        map: Option<Vec<u32>>,
    }

    impl<'a> Buffer<'a> {
        pub fn new(source: &'a SourceFile) -> Buffer<'a> {
            match source.buffer_source() {
                None => Buffer {
                    source,
                    src: Cow::Borrowed(&source.raw),
                    map: None,
                },
                Some((buf, map)) => Buffer {
                    source,
                    src: Cow::Owned(buf),
                    map: Some(map),
                },
            }
        }

        /// The buffer offset of the raw byte offset `raw`.
        pub fn pos(&self, raw: usize) -> usize {
            match &self.map {
                None => raw,
                Some(m) => m.partition_point(|&r| (r as usize) < raw),
            }
        }

        /// The raw byte offset of the buffer offset `pos`.
        pub fn raw(&self, pos: usize) -> usize {
            match &self.map {
                None => pos,
                Some(m) => m[pos.min(m.len() - 1)] as usize,
            }
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Side {
        Left,
        Right,
    }

    /// `RangeHelp#range_with_surrounding_space` on one side of
    /// `begin..end` (buffer offsets).
    fn surrounding_space(
        src: &[u8],
        (begin, end): (usize, usize),
        side: Side,
        newlines: bool,
        whitespace: bool,
        continuations: bool,
    ) -> (usize, usize) {
        let step = |pos: usize, cond: bool, pred: &dyn Fn(u8) -> bool| -> usize {
            let mut pos = pos;
            if !cond {
                return pos;
            }
            match side {
                Side::Left => {
                    while pos > 0 && pred(src[pos - 1]) {
                        pos -= 1;
                    }
                }
                Side::Right => {
                    while pos < src.len() && pred(src[pos]) {
                        pos += 1;
                    }
                }
            }
            pos
        };
        let final_pos = |pos: usize| -> usize {
            let mut pos = step(pos, true, &|c| c == b' ' || c == b'\t');
            if continuations {
                match side {
                    Side::Left => {
                        while pos >= 2 && &src[pos - 2..pos] == b"\\\n" {
                            pos -= 2;
                        }
                    }
                    Side::Right => {
                        while src.get(pos..pos + 2) == Some(b"\\\n") {
                            pos += 2;
                        }
                    }
                }
            }
            let pos = step(pos, newlines, &|c| c == b'\n');
            step(pos, whitespace, &crate::cops::util::is_space)
        };
        match side {
            Side::Left => (final_pos(begin), end),
            Side::Right => (begin, final_pos(end)),
        }
    }

    /// Ruby's `String#lstrip` whitespace (`\0` included).
    fn lstrip(s: &[u8]) -> &[u8] {
        let n = s
            .iter()
            .take_while(|&&c| c == 0 || crate::cops::util::is_space(c))
            .count();
        &s[n..]
    }

    fn line_bounds(src: &[u8], pos: usize) -> (usize, usize) {
        let start = src[..pos]
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |i| i + 1);
        let end = src[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(src.len(), |i| pos + i);
        (start, end)
    }

    pub fn is_heredoc(node: &Node<'_>) -> bool {
        let opening = if let Some(s) = node.as_string_node() {
            s.opening_loc()
        } else if let Some(s) = node.as_interpolated_string_node() {
            s.opening_loc()
        } else if let Some(s) = node.as_x_string_node() {
            Some(s.opening_loc())
        } else {
            node.as_interpolated_x_string_node()
                .map(|s| s.opening_loc())
        };
        opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
    }

    /// The raw end of a heredoc's terminator (`loc.heredoc_end.end_pos`;
    /// Prism's closing includes the line break, which changes no comparison
    /// with a later `)`).
    fn heredoc_end(node: &Node<'_>) -> Option<usize> {
        if !is_heredoc(node) {
            return None;
        }
        let closing = if let Some(s) = node.as_string_node() {
            s.closing_loc()
        } else if let Some(s) = node.as_interpolated_string_node() {
            s.closing_loc()
        } else if let Some(s) = node.as_x_string_node() {
            Some(s.closing_loc())
        } else {
            node.as_interpolated_x_string_node()
                .map(|s| s.closing_loc())
        };
        closing.map(|c| c.end() as usize)
    }

    struct HeredocFinder {
        close_paren: usize,
        found: bool,
    }

    impl HeredocFinder {
        fn check(&mut self, node: &Node<'_>) {
            if heredoc_end(node).is_some_and(|e| e <= self.close_paren) {
                self.found = true;
            }
        }
    }

    impl<'pr> Visit<'pr> for HeredocFinder {
        fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
            self.check(&node.as_node());
        }
        fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
            self.check(&node.as_node());
        }
        fn visit_interpolated_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedStringNode<'pr>,
        ) {
            self.check(&node.as_node());
            ruby_prism::visit_interpolated_string_node(self, node);
        }
        fn visit_interpolated_x_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedXStringNode<'pr>,
        ) {
            self.check(&node.as_node());
            ruby_prism::visit_interpolated_x_string_node(self, node);
        }
    }

    struct Parens<'b, 'a, 'pr> {
        buf: &'b Buffer<'a>,
        /// `node.loc.begin` / `node.loc.end`, buffer offsets.
        open: (usize, usize),
        close: (usize, usize),
        /// Raw `loc.end.begin_pos`.
        close_raw: usize,
        last_child: Option<Node<'pr>>,
    }

    impl Parens<'_, '_, '_> {
        fn src(&self) -> &[u8] {
            &self.buf.src
        }

        /// `heredoc_body_before_close_paren?`.
        fn heredoc_body_before_close_paren(&self) -> bool {
            let Some(last) = &self.last_child else {
                return false;
            };
            let mut f = HeredocFinder {
                close_paren: self.close_raw,
                found: false,
            };
            f.visit(last);
            f.found
        }

        /// `text_after_close_paren`.
        fn text_after_close_paren(&self) -> &[u8] {
            let (_, line_end) = line_bounds(self.src(), self.close.0);
            lstrip(&self.src()[self.close.1.min(line_end)..line_end])
        }

        fn heredoc_above_close_paren_swallows_chain(&self) -> bool {
            if !self.heredoc_body_before_close_paren() {
                return false;
            }
            let t = self.text_after_close_paren();
            t.starts_with(b".") || t.starts_with(b"&.")
        }

        fn comment_above_close_paren_swallows_chain(&self) -> bool {
            let Some(last) = &self.last_child else {
                return false;
            };
            let body_end = self.buf.pos(last.location().end() as usize);
            if body_end >= self.close.0 {
                return false;
            }
            let between = &self.src()[body_end..self.close.0];
            // `/#[^\n]*\n/`: a `#` with a line break somewhere after it.
            let Some(hash) = between.iter().position(|&b| b == b'#') else {
                return false;
            };
            if !between[hash..].contains(&b'\n') {
                return false;
            }
            // `chained_after_close_paren?`
            let t = self.text_after_close_paren();
            !t.is_empty() && !t.starts_with(b"#")
        }

        fn remove_close_paren(&self, corrector: &mut Corrector) {
            let src = self.src();
            if self.heredoc_above_close_paren_swallows_chain() {
                let r = surrounding_space(src, self.close, Side::Left, true, false, false);
                let _ = corrector.replace(self.buf.raw(r.0), self.buf.raw(r.1), b"\n".to_vec());
            } else {
                let newlines = !self.comment_above_close_paren_swallows_chain();
                let r = surrounding_space(src, self.close, Side::Left, newlines, false, false);
                let _ = corrector.remove(self.buf.raw(r.0), self.buf.raw(r.1));
            }
        }

        /// `only_closing_paren_before_comma?`: the line of `)` starts with
        /// `/\s*\)\s*,/`.
        fn only_closing_paren_before_comma(&self) -> bool {
            let (start, end) = line_bounds(self.src(), self.close.0);
            let line = &self.src()[start..end];
            let skip = |i: usize| {
                i + line[i..]
                    .iter()
                    .take_while(|&&c| crate::cops::util::is_space(c))
                    .count()
            };
            let i = skip(0);
            if line.get(i) != Some(&b')') {
                return false;
            }
            line.get(skip(i + 1)) == Some(&b',')
        }

        /// `heredoc?(node)`: the last child is a heredoc literal.
        fn last_child_heredoc(&self) -> bool {
            self.last_child.as_ref().is_some_and(is_heredoc)
        }

        /// `handle_orphaned_comma`.
        fn handle_orphaned_comma(&self, corrector: &mut Corrector) {
            if !self.only_closing_paren_before_comma() {
                return;
            }
            let src = self.src();
            let mut r = surrounding_space(src, self.close, Side::Left, true, true, true);
            if self.last_child_heredoc() {
                // `comma_line.source.match(COMMA_REGEXP)[0].size`, with
                // `COMMA_REGEXP = /(?<=\))\s*,/`.
                let (start, end) = line_bounds(src, self.close.0);
                let line = &src[start..end];
                let offset = (1..=line.len())
                    .filter(|&i| line[i - 1] == b')')
                    .find_map(|i| {
                        let n = line[i..]
                            .iter()
                            .take_while(|&&c| crate::cops::util::is_space(c))
                            .count();
                        (line.get(i + n) == Some(&b',')).then_some(n + 1)
                    })
                    .unwrap_or(0);
                r.1 += offset;
            }
            let _ = corrector.remove(self.buf.raw(r.0), self.buf.raw(r.1));
            if let Some(last) = self
                .last_child
                .as_ref()
                .filter(|_| self.last_child_heredoc())
            {
                let loc = last.location();
                let _ =
                    corrector.insert_after(loc.start() as usize, loc.end() as usize, b",".to_vec());
            }
        }
    }

    /// `ParenthesesCorrector.correct(corrector, node)` for a node whose
    /// `loc.begin`/`loc.end` are the raw ranges `open`/`close` and whose
    /// last child is `last_child`.
    pub fn correct(
        buf: &Buffer<'_>,
        corrector: &mut Corrector,
        open: (usize, usize),
        close: (usize, usize),
        last_child: Option<Node<'_>>,
    ) {
        let p = Parens {
            buf,
            open: (buf.pos(open.0), buf.pos(open.1)),
            close: (buf.pos(close.0), buf.pos(close.1)),
            close_raw: close.0,
            last_child,
        };
        let r = surrounding_space(p.src(), p.open, Side::Right, true, true, false);
        let _ = corrector.remove(buf.raw(r.0), buf.raw(r.1));
        p.remove_close_paren(corrector);
        p.handle_orphaned_comma(corrector);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceFile;
    use std::path::PathBuf;

    /// (offense begin, corrected source) per offense, each corrected alone.
    fn run(src: &str, it_lvar: bool) -> Vec<(usize, String)> {
        run_engine(src, it_lvar, false)
    }

    fn run_engine(src: &str, it_lvar: bool, whitequark: bool) -> Vec<(usize, String)> {
        let source = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let buf = parentheses_corrector::Buffer::new(&source);
        let mut w = Walker {
            buf: &buf,
            it_lvar,
            whitequark,
            signs: HashMap::new(),
            ctx: None,
            offenses: vec![],
        };
        w.visit(&parse.node());
        w.offenses
            .into_iter()
            .map(|o| {
                assert_eq!(o.message, MSG);
                let c = o.corrector.unwrap();
                (o.begin, String::from_utf8(c.rewrite(&source.raw)).unwrap())
            })
            .collect()
    }

    fn fixed(src: &str) -> Vec<String> {
        run(src, false).into_iter().map(|(_, s)| s).collect()
    }

    #[test]
    fn corrects_like_upstream() {
        assert_eq!(fixed("foo.+ bar"), ["foo + bar"]);
        assert_eq!(fixed("foo.+(bar)"), ["foo + (bar)"]);
        assert_eq!(fixed("foo./ (bar)"), ["foo / (bar)"]);
        assert_eq!(fixed("foo.+bar"), ["foo + bar"]);
        assert_eq!(fixed("foo::+(bar)"), ["foo + (bar)"]);
        assert_eq!(fixed("baz * foo.+(bar)"), ["baz * (foo + bar)"]);
        assert_eq!(fixed("baz && foo.+(bar)"), ["baz && foo + (bar)"]);
        assert_eq!(fixed("a[x] = foo.+(y)"), ["a[x] = (foo + y)"]);
        assert_eq!(fixed("a[foo.+(x)] = 1"), ["a[(foo + x)] = 1"]);
        assert_eq!(fixed("bar foo.+ x"), ["bar foo + x"]);
        assert_eq!(fixed("qux(1, foo.+(\n  y\n), 2)"), ["qux(1, (foo + y), 2)"]);
    }

    #[test]
    fn spaced_sign_folds_under_whitequark() {
        let wq = |src: &str| -> Vec<String> {
            run_engine(src, false, true)
                .into_iter()
                .map(|(_, s)| s)
                .collect()
        };
        // `(send (int -1) :+ (int 2))` has no `send` parent.
        assert_eq!(wq("- 1.+(2)"), ["- 1 + (2)"]);
        assert_eq!(wq("x = - 1.+(2)"), ["x = - 1 + (2)"]);
        assert_eq!(fixed("- 1.+(2)"), Vec::<String>::new());
    }

    #[test]
    fn parenthesized_argument_quirk() {
        // `children.first` of the argument decides.
        assert_eq!(fixed("foo.+(bar).baz"), ["(foo + bar).baz"]);
        assert_eq!(fixed("foo.+(Bar).baz"), ["(foo + Bar).baz"]);
        assert_eq!(fixed("foo.+(nil).baz"), ["(foo + nil).baz"]);
        assert_eq!(fixed("foo.+(1..).baz"), Vec::<String>::new());
        assert_eq!(fixed("foo.+(..1).baz"), ["(foo + ..1).baz"]);
        assert_eq!(fixed("a[foo.+(x)] += 1"), ["a[foo + (x)] += 1"]);
        for src in [
            "foo.+(@bar).baz",
            "foo.+(::Bar).baz",
            "foo.+(x.y).baz",
            "foo.+(bar { }).baz",
            "foo.+(@x).b += 1",
            "a[foo.+(@x)] += 1",
            "a.b = foo.+(@x)",
            "foo.+(\"\").baz",
            "foo.+(:a).baz",
            "foo.+(:\"a\").baz",
            "foo.+(:'\\\n').baz",
            "foo.+(%s(\\\n)).baz",
        ] {
            assert_eq!(fixed(src), Vec::<String>::new(), "{src}");
        }
        for src in [
            "foo.+(:\"\").baz",
            "foo.+(:'').baz",
            "foo.+(%s()).baz",
            "foo.+(:\"\\\n\").baz",
            "foo.+(\"\\\n\").baz",
        ] {
            assert_eq!(fixed(src).len(), 1, "{src}");
        }
        // whitequark: `"\<newline>"` is `(str "")`.
        assert_eq!(run_engine("foo.+(\"\\\n\").baz", false, true).len(), 0);
        assert_eq!(run_engine("foo.+(:\"\\\n\").baz", false, true).len(), 1);
        assert_eq!(fixed("foo.+(@x)&.b"), ["(foo + @x)&.b"]);
        let it = "[1].map { foo.+(it).bar }";
        assert_eq!(run(it, false).len(), 1);
        assert_eq!(run(it, true).len(), 0);
    }

    #[test]
    fn ignores_other_shapes() {
        for src in [
            "foo&.+(bar)",
            "Foo.+(bar)",
            "__ENCODING__.+(1)",
            "foo.!(bar)",
            "foo.+(a, b)",
            "foo.+(a, &b)",
            "foo.+(*a)",
            "foo.+(&b)",
            "foo.==(**a)",
            "foo.==({**a})",
            "pool.<<([1, 2]) { foo }",
            "foo + bar",
            "/(?<n>x)/ =~ foo",
        ] {
            assert_eq!(fixed(src), Vec::<String>::new(), "{src}");
        }
        assert_eq!(fixed("foo.==(a: 1, **b)"), ["foo == (a: 1, **b)"]);
    }
}
