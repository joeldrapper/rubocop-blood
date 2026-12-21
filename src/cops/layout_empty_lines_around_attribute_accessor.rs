//! `Layout/EmptyLinesAroundAttributeAccessor` (rubocop 1.92.3).
//!
//! Upstream's `on_send` for `attribute_accessor?` sends (`attr_reader`,
//! `attr_writer`, `attr_accessor`, `attr` with no receiver and at least one
//! Parser argument, a `&blk` included). The Parser `send` ends before a
//! literal block. The next line (`processed_source[last_line]`, lines cut
//! at `__END__`) must be blank (`String#blank?`: empty or only `\0`, `\t`,
//! `\n`, `\v`, `\f`, `\r`, space), or an enable directive followed by a
//! blank line; otherwise the send's Parser `right_sibling` decides.
//!
//! `right_sibling` is reconstructed from Prism for the parents a Parser
//! `send` can have siblings in: `begin` (two or more statements), a body
//! with `rescue` (the `resbody`) or only `ensure` (the ensure body), call,
//! `super`, `yield`, `return`/`next`/`break` arguments (a `&blk` last),
//! array elements, pair key, `and`/`or`, ranges, `while`/`until`/`for`
//! headers, `case` subjects and `when` conditions, `rescue` modifiers and
//! exception lists, `=>`/`in` match values, a superclass and an `sclass`
//! subject.
//! Everywhere else the send is its parent's last child, or its sibling is
//! not a node (a receiver's method name, a numblock's `1`, an itblock's
//! `:it`), so there is no offense.
//!
//! Upstream's quirks are kept:
//! - a send with a literal block has the block's `args` as its sibling;
//!   without `|...|` that node has no location and `node.first_line` raises
//!   `NoMethodError` (as does `it`/`_1` below the Ruby versions that make
//!   them `itblock`/`numblock`);
//! - a lone top-level statement has no parent: `node.parent.if_type?`
//!   raises `NoMethodError`;
//! - any sibling on another line counts, so a `rescue` right after a lone
//!   body statement, the next argument of a multi-line call or a `when`
//!   after `case attr_reader :x` is an offense;
//! - `comment_at_line` takes any comment starting on the line (a trailing
//!   one too) and an `=begin` block holding a directive.

use super::FileContext;
use super::mixins::allowed_methods::AllowedMethods;
use super::nodes::Kind as NodeKind;
use super::util::{has_parser_args, line_end_of, send_range};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::directives::{Comment, DirectiveComment};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, StatementsNode};
use std::cell::OnceCell;
use std::collections::HashMap;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundAttributeAccessor),
    status: super::Status::Verified,
    notes: "Parser `right_sibling` rebuilt from Prism; upstream's `NoMethodError`s (lone \
            top-level accessor, block without `|...|`) reproduced. 0 diffs: spec corpus, 10 \
            repo dirs, AllowAliasSyntax/AllowedMethods variants, edge files, autocorrect a/A.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundAttributeAccessor";
const MSG: &str = "Add an empty line after attribute accessor.";
const ACCESSORS: &[&[u8]] = &[b"attr_reader", b"attr_writer", b"attr_accessor", b"attr"];

/// The native-cop hook.
pub struct EmptyLinesAroundAttributeAccessor;

pub struct Cfg {
    allow_alias_syntax: bool,
    allowed: AllowedMethods,
    /// Parser emits `numblock` (target Ruby 2.7+) and `itblock` (3.4+).
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for EmptyLinesAroundAttributeAccessor {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            allow_alias_syntax: cop_config.get("AllowAliasSyntax").is_none_or(Value::truthy),
            allowed: AllowedMethods::from_config(cop_config)?,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let lines = match file.parse.data_loc() {
            Some(d) => src.line_index().line_of(d.start() as usize),
            None => src.line_count(),
        };
        let mut v = Checker {
            file,
            cfg: self,
            lines,
            comments: OnceCell::new(),
            next: HashMap::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            NodeKind::ProgramNode,
            NodeKind::StatementsNode,
            NodeKind::BeginNode,
            NodeKind::CallNode,
            NodeKind::SuperNode,
            NodeKind::YieldNode,
            NodeKind::ReturnNode,
            NodeKind::NextNode,
            NodeKind::BreakNode,
            NodeKind::ArrayNode,
            NodeKind::AssocNode,
            NodeKind::AndNode,
            NodeKind::OrNode,
            NodeKind::RangeNode,
            NodeKind::FlipFlopNode,
            NodeKind::WhileNode,
            NodeKind::UntilNode,
            NodeKind::ForNode,
            NodeKind::CaseNode,
            NodeKind::CaseMatchNode,
            NodeKind::WhenNode,
            NodeKind::RescueModifierNode,
            NodeKind::RescueNode,
            NodeKind::MatchPredicateNode,
            NodeKind::MatchRequiredNode,
            NodeKind::ClassNode,
            NodeKind::SingletonClassNode,
            NodeKind::IfNode,
            NodeKind::UnlessNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                NodeKind::ProgramNode => v.enter_program(&node.as_program_node().unwrap()),
                NodeKind::StatementsNode => v.enter_statements(&node.as_statements_node().unwrap()),
                NodeKind::BeginNode => v.enter_begin(&node.as_begin_node().unwrap()),
                NodeKind::CallNode => v.enter_call(&node.as_call_node().unwrap()),
                NodeKind::SuperNode => v.enter_super(&node.as_super_node().unwrap()),
                NodeKind::YieldNode => v.enter_yield(&node.as_yield_node().unwrap()),
                NodeKind::ReturnNode => v.enter_return(&node.as_return_node().unwrap()),
                NodeKind::NextNode => v.enter_next(&node.as_next_node().unwrap()),
                NodeKind::BreakNode => v.enter_break(&node.as_break_node().unwrap()),
                NodeKind::ArrayNode => v.enter_array(&node.as_array_node().unwrap()),
                NodeKind::AssocNode => v.enter_assoc(&node.as_assoc_node().unwrap()),
                NodeKind::AndNode => v.enter_and(&node.as_and_node().unwrap()),
                NodeKind::OrNode => v.enter_or(&node.as_or_node().unwrap()),
                NodeKind::RangeNode => v.enter_range(&node.as_range_node().unwrap()),
                NodeKind::FlipFlopNode => v.enter_flip_flop(&node.as_flip_flop_node().unwrap()),
                NodeKind::WhileNode => v.enter_while(&node.as_while_node().unwrap()),
                NodeKind::UntilNode => v.enter_until(&node.as_until_node().unwrap()),
                NodeKind::ForNode => v.enter_for(&node.as_for_node().unwrap()),
                NodeKind::CaseNode => v.enter_case(&node.as_case_node().unwrap()),
                NodeKind::CaseMatchNode => v.enter_case_match(&node.as_case_match_node().unwrap()),
                NodeKind::WhenNode => v.enter_when(&node.as_when_node().unwrap()),
                NodeKind::RescueModifierNode => {
                    v.enter_rescue_modifier(&node.as_rescue_modifier_node().unwrap())
                }
                NodeKind::RescueNode => v.enter_rescue(&node.as_rescue_node().unwrap()),
                NodeKind::MatchPredicateNode => {
                    v.enter_match_predicate(&node.as_match_predicate_node().unwrap())
                }
                NodeKind::MatchRequiredNode => {
                    v.enter_match_required(&node.as_match_required_node().unwrap())
                }
                NodeKind::ClassNode => v.enter_class(&node.as_class_node().unwrap()),
                NodeKind::SingletonClassNode => {
                    v.enter_singleton_class(&node.as_singleton_class_node().unwrap())
                }
                NodeKind::IfNode => v.enter_if(&node.as_if_node().unwrap()),
                NodeKind::UnlessNode => v.enter_unless(&node.as_unless_node().unwrap()),
                _ => unreachable!(),
            }
        }
        v.offenses
    }
}

/// What the Parser sibling of a node is to `require_empty_line?`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Alias,
    /// A `send`: whether it is `attribute_accessor?` or an allowed method.
    Send(bool),
    Other,
}

/// `next_line_node(node)` for an accessor send.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Next {
    /// No parent: `node.parent.if_type?` raises.
    Root,
    /// The parent is an `if`.
    If,
    /// A node starting on this 0-based line.
    Node(usize, Kind),
    /// A block's `args` without location: `first_line` raises.
    NoLocArgs,
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    /// `processed_source.lines.size`.
    lines: usize,
    /// The comments by start line (the last one per line).
    comments: OnceCell<HashMap<usize, Comment>>,
    /// The Parser sibling of the accessor sends seen in their parents, by
    /// the call's location. Absent: the last child, or no node.
    next: HashMap<(usize, usize), Next>,
    offenses: Vec<Offense>,
}

fn loc(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn accessor(call: &CallNode<'_>) -> bool {
    call.receiver().is_none()
        && !call.is_safe_navigation()
        && ACCESSORS.contains(&call.name().as_slice())
        && has_parser_args(call)
}

impl Checker<'_, '_> {
    fn line0(&self, byte: usize) -> usize {
        self.file.source.line_index().line_of(byte)
    }

    /// `processed_source[line0].nil? || processed_source[line0].blank?`.
    fn blank(&self, line0: usize) -> bool {
        if line0 >= self.lines {
            return true;
        }
        let raw = &self.file.source.raw;
        let start = self.file.source.line_index().line_start(line0);
        if start >= raw.len() {
            return true;
        }
        let end = line_end_of(raw, start);
        raw[start..end]
            .iter()
            .all(|b| matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' '))
    }

    /// `processed_source.comment_at_line(line0 + 1)`.
    fn comment_at(&self, line0: usize) -> Option<Comment> {
        self.comments
            .get_or_init(|| {
                let mut m = HashMap::new();
                for c in crate::directives::comments(self.file.parse) {
                    m.insert(self.line0(c.begin), c);
                }
                m
            })
            .get(&line0)
            .copied()
    }

    /// `next_line_enable_directive_comment?`, with the comment.
    fn enable_directive(&self, line0: usize) -> Option<Comment> {
        let c = self.comment_at(line0)?;
        let text = c.text(&self.file.source.raw).to_vec();
        DirectiveComment::new(Some(c), text, line0 as i64 + 1)
            .enabled()
            .then_some(c)
    }

    /// The Parser node of a node, as a sibling.
    fn info(&self, node: &Node<'_>) -> Next {
        let line = self.line0(node.location().start() as usize);
        let kind = if node.as_alias_method_node().is_some()
            || node.as_alias_global_variable_node().is_some()
        {
            Kind::Alias
        } else if let Some(call) = node.as_call_node() {
            if call.is_safe_navigation()
                || call.block().is_some_and(|b| b.as_block_node().is_some())
            {
                Kind::Other
            } else {
                let name = String::from_utf8_lossy(call.name().as_slice());
                Kind::Send(accessor(&call) || self.cfg.allowed.allowed_method(&name))
            }
        } else {
            Kind::Other
        };
        Next::Node(line, kind)
    }

    /// The Parser node of a body (`nil`, the lone statement or a `begin`).
    fn body_info(&self, body: Option<StatementsNode<'_>>) -> Option<Next> {
        let body = body?;
        let stmts = body.body();
        match stmts.len() {
            0 => None,
            1 => Some(self.info(&stmts.iter().next()?)),
            _ => Some(Next::Node(
                self.line0(body.location().start() as usize),
                Kind::Other,
            )),
        }
    }

    /// The Parser node of a class or `sclass` body: `nil`, the lone
    /// statement, a `begin`, or a `rescue`/`ensure` for an implicit begin.
    fn node_body_info(&self, body: Option<Node<'_>>) -> Option<Next> {
        let body = body?;
        if let Some(stmts) = body.as_statements_node() {
            return self.body_info(Some(stmts));
        }
        let b = body.as_begin_node()?;
        let start = b
            .statements()
            .and_then(|s| s.body().iter().next().map(|n| n.location().start()))
            .or_else(|| b.rescue_clause().map(|r| r.keyword_loc().start()))
            .or_else(|| b.ensure_clause().map(|e| e.ensure_keyword_loc().start()))
            .unwrap_or_else(|| b.location().start());
        Some(Next::Node(self.line0(start as usize), Kind::Other))
    }

    /// Records `next` as the sibling of `node` when it is an accessor send
    /// (a call with a literal block is a Parser `block`, not the send).
    fn set(&mut self, node: &Node<'_>, next: Option<Next>) {
        let (Some(call), Some(next)) = (node.as_call_node(), next) else {
            return;
        };
        if accessor(&call) && call.block().is_none_or(|b| b.as_block_node().is_none()) {
            self.next.insert(loc(node), next);
        }
    }

    /// Each node of a Parser children list gets the next one as sibling.
    fn set_list(&mut self, nodes: &[Node<'_>]) {
        for pair in nodes.windows(2) {
            let next = self.info(&pair[1]);
            self.set(&pair[0], Some(next));
        }
    }

    fn set_args(&mut self, args: Option<ruby_prism::ArgumentsNode<'_>>, block: Option<Node<'_>>) {
        let mut list: Vec<Node<'_>> = args
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = block.filter(|b| b.as_block_argument_node().is_some()) {
            list.push(b);
        }
        self.set_list(&list);
    }

    /// A lone statement of `body` whose parent is an `if`.
    fn set_if_body(&mut self, body: Option<StatementsNode<'_>>) {
        if let Some(body) = body
            && body.body().len() == 1
        {
            let stmt = body.body().iter().next().unwrap();
            self.set(&stmt, Some(Next::If));
        }
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if !accessor(call) {
            return;
        }
        let (begin, end) = send_range(call);
        let last = self.line0(end);
        // next_line_empty?(node.last_line)
        if self.blank(last + 1) {
            return;
        }
        // next_line_empty_or_enable_directive_comment?
        if self.enable_directive(last + 1).is_some() && self.blank(last + 2) {
            return;
        }
        let next = match call.block().and_then(|b| b.as_block_node()) {
            Some(block) => match block.parameters() {
                None => Some(Next::NoLocArgs),
                Some(p) if p.as_numbered_parameters_node().is_some() => {
                    (!self.cfg.numblock).then_some(Next::NoLocArgs)
                }
                Some(p) if p.as_it_parameters_node().is_some() => {
                    (!self.cfg.itblock).then_some(Next::NoLocArgs)
                }
                Some(p) => Some(Next::Node(
                    self.line0(p.location().start() as usize),
                    Kind::Other,
                )),
            },
            None => self.next.get(&loc(&call.as_node())).copied(),
        };
        let kind = match next {
            None | Some(Next::If) => return,
            Some(Next::Root) => return self.no_method_error(begin, "if_type?"),
            Some(Next::NoLocArgs) => return self.no_method_error(begin, "line"),
            Some(Next::Node(line, kind)) => {
                // `node.left_sibling.last_line == node.first_line`
                if line == last {
                    return;
                }
                kind
            }
        };
        match kind {
            Kind::Alias if self.cfg.allow_alias_syntax => return,
            Kind::Send(true) => return,
            _ => {}
        }
        // autocorrect: `insert_after(range_by_whole_lines(node), "\n")`, or
        // after the enable directive on the next line.
        let raw = &self.file.source.raw;
        let idx = self.file.source.line_index();
        let (cb, ce) = match self.enable_directive(last + 1) {
            Some(c) => (c.begin, c.end),
            None => (
                idx.line_start(self.line0(begin)),
                line_end_of(raw, idx.line_start(last)),
            ),
        };
        let mut corrector = Corrector::new(raw.len());
        let _ = corrector.insert_after(cb, ce, "\n");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }

    fn no_method_error(&self, begin: usize, method: &str) {
        let (line, column) = self.file.source.line_index().line_col(begin);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: "NoMethodError".into(),
            message: format!("undefined method `{method}' for nil"),
        });
    }
}

impl Checker<'_, '_> {
    fn enter_program<'pr>(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        let stmts = node.statements().body();
        if stmts.len() == 1 {
            self.set(&stmts.iter().next().unwrap(), Some(Next::Root));
        }
    }

    fn enter_statements<'pr>(&mut self, node: &StatementsNode<'pr>) {
        let stmts: Vec<Node<'pr>> = node.body().iter().collect();
        self.set_list(&stmts);
    }

    fn enter_begin<'pr>(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        if let Some(body) = node.statements()
            && body.body().len() == 1
        {
            let stmt = body.body().iter().next().unwrap();
            let next = if let Some(r) = node.rescue_clause() {
                Some(Next::Node(
                    self.line0(r.keyword_loc().start() as usize),
                    Kind::Other,
                ))
            } else if let Some(e) = node.ensure_clause() {
                self.body_info(e.statements())
            } else {
                None
            };
            self.set(&stmt, next);
        }
    }

    fn enter_call<'pr>(&mut self, node: &CallNode<'pr>) {
        self.set_args(node.arguments(), node.block());
        self.on_send(node);
    }

    fn enter_super<'pr>(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        self.set_args(node.arguments(), node.block());
    }

    fn enter_yield<'pr>(&mut self, node: &ruby_prism::YieldNode<'pr>) {
        self.set_args(node.arguments(), None);
    }

    fn enter_return<'pr>(&mut self, node: &ruby_prism::ReturnNode<'pr>) {
        self.set_args(node.arguments(), None);
    }

    fn enter_next<'pr>(&mut self, node: &ruby_prism::NextNode<'pr>) {
        self.set_args(node.arguments(), None);
    }

    fn enter_break<'pr>(&mut self, node: &ruby_prism::BreakNode<'pr>) {
        self.set_args(node.arguments(), None);
    }

    fn enter_array<'pr>(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        let elems: Vec<Node<'pr>> = node.elements().iter().collect();
        self.set_list(&elems);
    }

    fn enter_assoc<'pr>(&mut self, node: &ruby_prism::AssocNode<'pr>) {
        self.set_list(&[node.key(), node.value()]);
    }

    fn enter_and<'pr>(&mut self, node: &ruby_prism::AndNode<'pr>) {
        self.set_list(&[node.left(), node.right()]);
    }

    fn enter_or<'pr>(&mut self, node: &ruby_prism::OrNode<'pr>) {
        self.set_list(&[node.left(), node.right()]);
    }

    fn enter_range<'pr>(&mut self, node: &ruby_prism::RangeNode<'pr>) {
        if let (Some(l), Some(r)) = (node.left(), node.right()) {
            self.set_list(&[l, r]);
        }
    }

    fn enter_flip_flop<'pr>(&mut self, node: &ruby_prism::FlipFlopNode<'pr>) {
        if let (Some(l), Some(r)) = (node.left(), node.right()) {
            self.set_list(&[l, r]);
        }
    }

    fn enter_while<'pr>(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        let next = self.body_info(node.statements());
        self.set(&node.predicate(), next);
    }

    fn enter_until<'pr>(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        let next = self.body_info(node.statements());
        self.set(&node.predicate(), next);
    }

    fn enter_for<'pr>(&mut self, node: &ruby_prism::ForNode<'pr>) {
        let next = self.body_info(node.statements());
        self.set(&node.collection(), next);
    }

    fn enter_case<'pr>(&mut self, node: &ruby_prism::CaseNode<'pr>) {
        if let (Some(p), Some(w)) = (node.predicate(), node.conditions().iter().next()) {
            let next = Next::Node(self.line0(w.location().start() as usize), Kind::Other);
            self.set(&p, Some(next));
        }
    }

    fn enter_case_match<'pr>(&mut self, node: &ruby_prism::CaseMatchNode<'pr>) {
        if let (Some(p), Some(w)) = (node.predicate(), node.conditions().iter().next()) {
            let next = Next::Node(self.line0(w.location().start() as usize), Kind::Other);
            self.set(&p, Some(next));
        }
    }

    fn enter_when<'pr>(&mut self, node: &ruby_prism::WhenNode<'pr>) {
        let conds: Vec<Node<'pr>> = node.conditions().iter().collect();
        self.set_list(&conds);
        if let Some(last) = conds.last() {
            let next = self.body_info(node.statements());
            self.set(last, next);
        }
    }

    fn enter_rescue_modifier<'pr>(&mut self, node: &ruby_prism::RescueModifierNode<'pr>) {
        let next = Next::Node(self.line0(node.keyword_loc().start() as usize), Kind::Other);
        self.set(&node.expression(), Some(next));
    }

    fn enter_rescue<'pr>(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        // `(resbody (array exc...) var body)`
        let excs: Vec<Node<'pr>> = node.exceptions().iter().collect();
        self.set_list(&excs);
    }

    fn enter_match_predicate<'pr>(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.set_list(&[node.value(), node.pattern()]);
    }

    fn enter_match_required<'pr>(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.set_list(&[node.value(), node.pattern()]);
    }

    fn enter_class<'pr>(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        // `(class name superclass body)`
        if let Some(sup) = node.superclass() {
            let next = self.node_body_info(node.body());
            self.set(&sup, next);
        }
    }

    fn enter_singleton_class<'pr>(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        // `(sclass expr body)`
        let next = self.node_body_info(node.body());
        self.set(&node.expression(), next);
    }

    fn enter_if<'pr>(&mut self, node: &ruby_prism::IfNode<'pr>) {
        self.set(&node.predicate(), Some(Next::If));
        self.set_if_body(node.statements());
        if let Some(e) = node.subsequent().and_then(|s| s.as_else_node()) {
            self.set_if_body(e.statements());
        }
    }

    fn enter_unless<'pr>(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.set(&node.predicate(), Some(Next::If));
        self.set_if_body(node.statements());
        if let Some(e) = node.else_clause() {
            self.set_if_body(e.statements());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use crate::source::SourceFile;

    /// (1-based line, error count) per offense; expectations from upstream.
    fn run(src: &str) -> (Vec<usize>, usize) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-elaaa-{}-{}",
            std::process::id(),
            src.len()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            "AllCops:\n  TargetRubyVersion: 3.4\n",
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = EmptyLinesAroundAttributeAccessor
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut lines: Vec<usize> = cop
            .investigate(&file)
            .iter()
            .map(|o| source.line_index().line_col(o.begin).0)
            .collect();
        lines.sort();
        let errors = file.errors.borrow().len();
        (lines, errors)
    }

    #[test]
    fn siblings() {
        let src = "class A\n  attr_reader :a\n  def x; end\n  attr_reader :b\n  private\n  \
                   attr_reader :c\n  alias d e\n  attr_reader :f\n\n  def y; end\nend\n";
        assert_eq!(run(src), (vec![2], 0));
    }

    #[test]
    fn rescue_and_args() {
        let src = "def foo\n  attr_reader :x\nrescue\n  bar\nend\nfoo(attr_reader(:x),\n    bar)\n";
        assert_eq!(run(src), (vec![2, 6], 0));
    }

    #[test]
    fn errors() {
        assert_eq!(run("attr_reader :foo\n# comment\n"), (vec![], 1));
        assert_eq!(
            run("class A\n  attr_reader :x do\n    foo\n  end\n  bar\nend\n"),
            (vec![], 1)
        );
    }
}
