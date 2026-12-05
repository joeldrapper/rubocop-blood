//! `Style/ParenthesesAroundCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at the condition of every Parser `if`
//! (not a ternary), `while` and `until`; when it is a `begin` (a
//! parenthesized expression) with exactly one child that is neither a
//! modifier conditional, a `rescue` modifier, a multiple assignment nor an
//! assignment of a command call, and the parentheses are not needed, it
//! flags the parentheses and removes them with `ParenthesesCorrector`.
//! Parser-vs-Prism mapping:
//!
//! * `if` = `IfNode` with an `if`/`elsif` keyword (a ternary has none) and
//!   `UnlessNode`, except the `if`/`unless` guard of an `in` clause, which
//!   Parser makes an `if_guard`/`unless_guard`. `while`/`until` =
//!   `WhileNode`/`UntilNode` without the begin-modifier flag (`begin ... end
//!   while x` is a `while_post`, which `on_while` does not see).
//! * The `begin` condition = a `ParenthesesNode`; its children are the
//!   statements of its body (`()` has none, and does not match).
//! * `any_block` = a call (`CallNode`, `SuperNode`, `ForwardingSuperNode`)
//!   with a literal block, or a lambda; `keywords?` = closed by `end`.
//! * Modifier forms (`modifier_form?`, `loc.end.nil?`) = no `end` keyword;
//!   `rescue` = `RescueModifierNode`; `masgn` = `MultiWriteNode`.
//! * `assignment?` = every Prism write node (`*WriteNode`,
//!   `*OperatorWriteNode`, `*OrWriteNode`, `*AndWriteNode`), whose last
//!   Parser child is `value`; on a `send` it is `setter_method?`
//!   (`loc.operator`), i.e. a `CallNode` with the attribute-write flag
//!   (`a.b = v`, `a&.b = v`, `a[i] = v`), whose last child is its last
//!   argument.
//! * `command_call?`: a call, `super` or `yield` with arguments (a
//!   block-pass counts), not closed by `)`, and not an operator method or a
//!   setter. `zsuper` (`ForwardingSuperNode`) is not a `super`.
//! * `parens_required?` and the corrector read Parser's buffer, in which
//!   CRLF is LF: positions are mapped through
//!   [`parentheses_corrector::Buffer`].
//!
//! `safe_assignment_kept?` reads `Lint/AssignmentInCondition`'s
//! `AllowSafeAssignment` when that cop is enabled (`pending` counts), so the
//! cop's own `AllowSafeAssignment: false` changes nothing while the lint
//! cop keeps its default.

use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, InNode, Node, ParenthesesNode, Visit};
use std::cell::OnceCell;

pub const COP_NAME: &str = "Style/ParenthesesAroundCondition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ParenthesesAroundCondition),
    notes: "verified 0 diffs (offenses, -a/-A): spec corpus, 5 default repos, AllowSafeAssignment/AllowInMultilineConditions and Lint/AssignmentInCondition variants, TargetRubyVersion 2.7/3.4, CRLF/BOM/multibyte/tabs/heredoc/comment/rescue-modifier/elsif/masgn/do-block edge files",
};

pub struct ParenthesesAroundCondition;

struct Settings {
    /// `safe_assignment_kept?`.
    safe_assignment_kept: bool,
    /// `AllowInMultilineConditions`.
    allow_multiline: bool,
}

impl super::NativeCop for ParenthesesAroundCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |v: Option<&Value>| v.is_some_and(Value::truthy);
        let lint = "Lint/AssignmentInCondition";
        // `config.for_enabled_cop(lint)['AllowSafeAssignment']`.
        let lint_allows = config.cop_enabled_in_config(lint)
            && truthy(config.for_cop_owned(lint).get("AllowSafeAssignment"));
        Ok(Box::new(Settings {
            safe_assignment_kept: truthy(cop_config.get("AllowSafeAssignment")) || lint_allows,
            allow_multiline: truthy(cop_config.get("AllowInMultilineConditions")),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            settings: self,
            file,
            buffer: OnceCell::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s, 'f, 'a> {
    settings: &'s Settings,
    file: &'f super::FileContext<'a>,
    buffer: OnceCell<parentheses_corrector::Buffer<'f>>,
    offenses: Vec<Offense>,
}

/// The children of the Parser `begin` a `ParenthesesNode` is.
pub fn paren_children<'pr>(paren: &ParenthesesNode<'pr>) -> Vec<Node<'pr>> {
    match paren.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    }
}

fn closed_by_end(loc: Option<ruby_prism::Location<'_>>) -> bool {
    loc.is_some_and(|l| l.as_slice() == b"end")
}

/// `condition_body.any_block_type?` and `send_node.block_literal? &&
/// keywords?`: a `do ... end` block (or lambda).
fn do_end_block(node: &Node<'_>) -> bool {
    let block = if let Some(c) = node.as_call_node() {
        c.block()
    } else if let Some(s) = node.as_super_node() {
        s.block()
    } else if let Some(s) = node.as_forwarding_super_node() {
        s.block().map(|b| b.as_node())
    } else if let Some(l) = node.as_lambda_node() {
        return closed_by_end(Some(l.closing_loc()));
    } else {
        None
    };
    block
        .and_then(|b| b.as_block_node())
        .is_some_and(|b| closed_by_end(Some(b.closing_loc())))
}

/// `modifier_op?`.
fn modifier_op(node: &Node<'_>) -> bool {
    if let Some(i) = node.as_if_node() {
        // A ternary is not; `if?`/`unless?` && `loc.end.nil?`.
        return i.if_keyword_loc().is_some() && i.end_keyword_loc().is_none();
    }
    if node.as_rescue_modifier_node().is_some() {
        return true;
    }
    if let Some(u) = node.as_unless_node() {
        return u.end_keyword_loc().is_none();
    }
    if let Some(w) = node.as_while_node() {
        return !w.is_begin_modifier() && w.end_keyword_loc().is_none();
    }
    if let Some(u) = node.as_until_node() {
        return !u.is_begin_modifier() && u.end_keyword_loc().is_none();
    }
    false
}

/// `setter_method?` on a call: `loc.operator`.
fn setter_call<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    node.as_call_node().filter(|c| c.is_attribute_write())
}

/// `equals_asgn?` (lvasgn ivasgn cvasgn gvasgn casgn masgn).
fn equals_asgn(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
    )
}

/// The last Parser child of an `assignment?` node (its value), or `None`
/// when the node is not one.
fn assignment_value<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value_of {
        ($($m:ident),* $(,)?) => {
            $(if let Some(n) = node.$m() {
                return Some(n.value());
            })*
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
        as_instance_variable_operator_write_node,
        as_class_variable_operator_write_node,
        as_global_variable_operator_write_node,
        as_constant_operator_write_node,
        as_constant_path_operator_write_node,
        as_call_operator_write_node,
        as_index_operator_write_node,
        as_local_variable_or_write_node,
        as_instance_variable_or_write_node,
        as_class_variable_or_write_node,
        as_global_variable_or_write_node,
        as_constant_or_write_node,
        as_constant_path_or_write_node,
        as_call_or_write_node,
        as_index_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_and_write_node,
        as_global_variable_and_write_node,
        as_constant_and_write_node,
        as_constant_path_and_write_node,
        as_call_and_write_node,
        as_index_and_write_node,
    );
    let call = setter_call(node)?;
    call.arguments()?.arguments().iter().last()
}

/// `command_call_assignment?`.
fn command_call_assignment(node: &Node<'_>) -> bool {
    let Some(mut value) = assignment_value(node) else {
        return false;
    };
    if let Some(r) = value.as_rescue_modifier_node() {
        value = r.expression();
    }
    command_call_assignment(&value) || command_call(&value)
}

/// `command_call?` (a block's `send_node` is the call itself in Prism).
fn command_call(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        let name = c.name();
        let name = name.as_slice();
        return super::util::has_parser_args(&c)
            && !c.closing_loc().is_some_and(|l| l.as_slice() == b")")
            && !super::util::operator_method(name)
            && !c.is_attribute_write()
            && name != b"[]";
    }
    if let Some(s) = node.as_super_node() {
        let args = s.arguments().is_some()
            || s.block()
                .is_some_and(|b| b.as_block_argument_node().is_some());
        return args && s.rparen_loc().is_none_or(|l| l.as_slice() != b")");
    }
    if let Some(y) = node.as_yield_node() {
        return y.arguments().is_some() && y.rparen_loc().is_none_or(|l| l.as_slice() != b")");
    }
    false
}

impl<'f> Walker<'_, 'f, '_> {
    fn buffer(&self) -> &parentheses_corrector::Buffer<'f> {
        self.buffer
            .get_or_init(|| parentheses_corrector::Buffer::new(self.file.source))
    }

    /// `process_control_op`.
    fn process(&mut self, keyword: &[u8], is_loop: bool, cond: &Node<'_>) {
        let Some(paren) = cond.as_parentheses_node() else {
            return;
        };
        let children = paren_children(&paren);
        let Some(first) = children.first() else {
            return;
        };
        // `require_parentheses?`
        if is_loop && do_end_block(first) {
            return;
        }
        if children.len() > 1 {
            return;
        }
        if modifier_op(first) || first.as_multi_write_node().is_some() {
            return;
        }
        if command_call_assignment(first) {
            return;
        }
        if self.parens_allowed(&paren, first) {
            return;
        }
        let kw = String::from_utf8_lossy(keyword);
        let article = if kw == "while" { "a" } else { "an" };
        let message = format!("Don't use parentheses around the condition of {article} `{kw}`.");
        let raw = &self.file.source.raw;
        let mut corrector = Corrector::new(raw.len());
        parentheses_corrector::correct(self.buffer(), &mut corrector, &paren, None);
        let loc = paren.location();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: loc.start() as usize,
            end: loc.end() as usize,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        });
    }

    /// `parens_allowed?`.
    fn parens_allowed(&self, paren: &ParenthesesNode<'_>, first: &Node<'_>) -> bool {
        let raw = &self.file.source.raw;
        let open = paren.opening_loc().start() as usize;
        let close = paren.closing_loc();
        let lower = |b: Option<&u8>| b.is_some_and(u8::is_ascii_lowercase);
        // `parens_required?`: the characters around the parentheses (a
        // non-ASCII neighbour is never `[a-z]`, in bytes or characters).
        let before = if open == 0 {
            raw.last()
        } else {
            raw.get(open - 1)
        };
        if lower(before) || lower(raw.get(close.end() as usize)) {
            return true;
        }
        if (equals_asgn(first) || setter_call(first).is_some())
            && self.settings.safe_assignment_kept
        {
            return true;
        }
        if self.settings.allow_multiline {
            let idx = self.file.source.line_index();
            if idx.line_of(open) != idx.line_of(close.start() as usize) {
                return true;
            }
        }
        false
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_, '_> {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        if let Some(kw) = node.if_keyword_loc() {
            self.process(kw.as_slice(), false, &node.predicate());
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.process(b"unless", false, &node.predicate());
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        if !node.is_begin_modifier() {
            self.process(b"while", true, &node.predicate());
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        if !node.is_begin_modifier() {
            self.process(b"until", true, &node.predicate());
        }
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        // `in pat if cond` / `unless cond`: Parser's `if_guard` /
        // `unless_guard`, which `on_if` does not see.
        let pattern = node.pattern();
        if let Some(g) = pattern.as_if_node() {
            ruby_prism::visit_if_node(self, &g);
        } else if let Some(g) = pattern.as_unless_node() {
            ruby_prism::visit_unless_node(self, &g);
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

/// Upstream's `ParenthesesCorrector` (`rubocop/cop/correctors/
/// parentheses_corrector.rb`), for a Parser `begin` with parentheses (a
/// `ParenthesesNode`). Every range is computed on Parser's buffer source
/// ([`Buffer`]) and mapped back to raw bytes for the corrector.
pub mod parentheses_corrector {
    use super::paren_children;
    use crate::corrector::Corrector;
    use crate::source::SourceFile;
    use ruby_prism::{Node, ParenthesesNode, Visit};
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
                // Going left from 0 Ruby reads `src[-1]`, but the result is
                // clamped to 0 anyway.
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

    fn is_heredoc(node: &Node<'_>) -> bool {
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

    /// `ParenthesesCorrector.correct(corrector, node)`. `ternary_question`
    /// is the character column of the `?` of the parent ternary when the
    /// parentheses are its condition (`node.parent.loc.question.column`).
    pub fn correct(
        buf: &Buffer<'_>,
        corrector: &mut Corrector,
        paren: &ParenthesesNode<'_>,
        ternary_question: Option<usize>,
    ) {
        let p = parens(buf, paren);
        let r = surrounding_space(p.src(), p.open, Side::Right, true, true, false);
        let _ = corrector.remove(buf.raw(r.0), buf.raw(r.1));
        p.remove_close_paren(corrector);
        p.handle_orphaned_comma(corrector);
        if let Some(q) = ternary_question {
            let close = paren.closing_loc();
            // `node.loc.last_column`
            if crate::cops::util::column(buf.source, close.end() as usize) == q {
                let _ = corrector.insert_after(
                    close.start() as usize,
                    close.end() as usize,
                    b" ".to_vec(),
                );
            }
        }
    }

    /// `ParenthesesCorrector.heredoc_strands_code_after_close_paren?(node)`.
    #[allow(dead_code)] // for `Style/RedundantParentheses`
    pub fn heredoc_strands_code_after_close_paren(
        buf: &Buffer<'_>,
        paren: &ParenthesesNode<'_>,
    ) -> bool {
        let p = parens(buf, paren);
        if !p.heredoc_body_before_close_paren() {
            return false;
        }
        let t = p.text_after_close_paren();
        !t.is_empty() && !t.starts_with(b".") && !t.starts_with(b"&.") && !t.starts_with(b",")
    }

    fn parens<'b, 'a, 'pr>(
        buf: &'b Buffer<'a>,
        paren: &ParenthesesNode<'pr>,
    ) -> Parens<'b, 'a, 'pr> {
        let o = paren.opening_loc();
        let c = paren.closing_loc();
        Parens {
            buf,
            open: (buf.pos(o.start() as usize), buf.pos(o.end() as usize)),
            close: (buf.pos(c.start() as usize), buf.pos(c.end() as usize)),
            close_raw: c.start() as usize,
            last_child: paren_children(paren).pop(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (begin, end, message, corrected source) per offense. `safe_kept`:
    /// `safe_assignment_kept?`; `multiline`: `AllowInMultilineConditions`.
    fn run(src: &str, safe_kept: bool, multiline: bool) -> Vec<(usize, usize, String, String)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-pac-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let yml = format!(
            "Style/ParenthesesAroundCondition:\n  AllowSafeAssignment: {safe_kept}\n  \
             AllowInMultilineConditions: {multiline}\n\
             Lint/AssignmentInCondition:\n  AllowSafeAssignment: {safe_kept}\n"
        );
        std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = ParenthesesAroundCondition
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        offenses
            .into_iter()
            .map(|o| {
                let fixed = o.corrector.as_ref().unwrap().rewrite(&source.raw);
                (o.begin, o.end, o.message, String::from_utf8(fixed).unwrap())
            })
            .collect()
    }

    #[test]
    fn flags_and_corrects() {
        let r = run("x += 1 while (x < 10)\n", true, false);
        assert_eq!(r.len(), 1);
        assert_eq!(
            r[0].2,
            "Don't use parentheses around the condition of a `while`."
        );
        assert_eq!(r[0].3, "x += 1 while x < 10\n");
        let r = run("if (x > 10)\nelsif (x < 3)\nend\n", true, false);
        assert_eq!(r.len(), 2);
        assert!(r.iter().any(|o| o.2.ends_with("an `elsif`.")));
    }

    #[test]
    fn skips_allowed_forms() {
        assert!(run("foo unless (bar = baz)\n", true, false).is_empty());
        assert_eq!(run("foo unless (bar = baz)\n", false, false).len(), 1);
        assert!(run("if(x)\nend\n", true, false).is_empty());
        assert!(run("if (a = foo bar)\nend\n", false, false).is_empty());
        assert!(run("if (a rescue b)\nend\n", false, false).is_empty());
        assert!(run("if (a; b)\nend\n", false, false).is_empty());
        assert!(run("while (foo do end)\nend\n", false, false).is_empty());
        assert!(run("case x\nin y if (z) then 1\nend\n", false, false).is_empty());
        assert!(run("begin\nend while (x)\n", false, false).is_empty());
        assert!(run("if (x >\n 1)\nend\n", false, true).is_empty());
        assert_eq!(run("if (x >\n 1)\nend\n", false, false).len(), 1);
    }

    #[test]
    fn crlf() {
        let r = run("if (x\r\n)\r\n  y\r\nend\r\n", true, false);
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].3, "if x\r\n  y\r\nend\r\n");
    }
}
