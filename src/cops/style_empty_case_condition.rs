//! `Style/EmptyCaseCondition`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `case` node (Prism's `CaseNode`;
//! `case ... in` is `case_match`, Prism's `CaseMatchNode`) without a
//! condition, unless:
//!
//! * its parent is a `return`, `break`, `next`, `send`, `csend`, `yield` or
//!   `super` node. In Prism: the case is the receiver or a direct argument
//!   of a `CallNode` (index calls and setters are `send`s too; the call of a
//!   `MatchWriteNode` is Parser's `match_with_lvasgn`, not a `send`), the
//!   receiver of a `Call*WriteNode`/`CallTargetNode` or the receiver or an
//!   argument of an `Index*WriteNode`/`IndexTargetNode` (their lhs is a
//!   `send` in Parser), or a direct argument of `ReturnNode`, `BreakNode`,
//!   `NextNode`, `YieldNode` or `SuperNode`. Parentheses, splats, hashes and
//!   block-passes sit in between in both ASTs;
//! * any `when` body or the `else` body is, or contains, a `return`.
//!
//! The offense is the `case` keyword. The correction replaces `case` up to
//! the first `when` with `if`, reinserts the comments of the lines from
//! `case` to the line before the first `when` above the `case` line
//! (`processed_source.comment_index`: the last comment starting on each
//! line), replaces every other `when` with `elsif`, joins a `when`'s
//! conditions with ` || ` (parenthesizing assignments, `if`, `and`, `or`
//! and ranges) and, unless the case is the file's root node
//! (`when_node.parent.parent` is nil), replaces ` then` after the
//! conditions with a line break.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CaseNode, Node, Visit, WhenNode};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/EmptyCaseCondition";

const MSG: &str = "Do not use empty `case` condition, instead use an `if` expression.";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyCaseCondition),
    status: super::Status::Verified,
    notes: "0 diffs: copdiff spec+default+src (52), difftest repos, full rubocop spec suite (30), -a/-A repos and mini spec corpus (41); no options; edge files (send/csend/index/op-asgn/masgn parents, match_with_lvasgn, return/break/next/yield/super, nested/root/paren case, then/; joins, heredoc, comments, CRLF, multibyte, iso-8859-1) at 2.7, 3.4 parser_prism and parser_whitequark.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyCaseCondition;

impl super::NativeCop for EmptyCaseCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity`, `AutoCorrect` and the
        // safety flags are applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.parse)
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, parse: &ruby_prism::ParseResult<'_>) -> Vec<Offense> {
    let root = parse.node();
    // The Parser root: the program's only statement, or a `begin`.
    let root_case = root.as_program_node().and_then(|p| {
        let body = p.statements().body();
        if body.len() != 1 {
            return None;
        }
        body.iter()
            .next()
            .and_then(|n| n.as_case_node())
            .map(|c| c.case_keyword_loc().start() as usize)
    });
    let mut comment_index: HashMap<usize, (usize, usize)> = HashMap::new();
    for c in parse.comments() {
        let l = c.location();
        let (begin, end) = (l.start() as usize, l.end() as usize);
        comment_index.insert(super::util::line0(source, begin), (begin, end));
    }
    let mut v = Checker {
        source,
        root_case,
        comment_index,
        unsupported_parent: HashSet::new(),
        offenses: vec![],
    };
    v.visit(&root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    /// The `case` keyword offset of a case that is the file's root node.
    root_case: Option<usize>,
    /// 0-based line -> the last comment starting on it.
    comment_index: HashMap<usize, (usize, usize)>,
    /// `case` keyword offsets of cases whose parent is in
    /// `NOT_SUPPORTED_PARENT_TYPES`.
    unsupported_parent: HashSet<usize>,
    offenses: Vec<Offense>,
}

/// Finds a `return` node in a subtree.
#[derive(Default)]
struct ReturnFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for ReturnFinder {
    fn visit_return_node(&mut self, _node: &ruby_prism::ReturnNode<'pr>) {
        self.found = true;
    }
}

fn contains_return(node: &Node<'_>) -> bool {
    let mut f = ReturnFinder::default();
    f.visit(node);
    f.found
}

/// `condition.assignment? || condition.type?(:if, :and, :or, :range)`.
/// For a send/csend, `assignment?` is `assignment_method?`: a setter or
/// `[]=` call (name ends in `=` and is not a comparison operator).
fn needs_parens(node: &Node<'_>) -> bool {
    if let Some(call) = node.as_call_node() {
        let name = call.name().as_slice();
        return name.ends_with(b"=") && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=");
    }
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::AndNode { .. }
            | Node::OrNode { .. }
            | Node::RangeNode { .. }
    )
}

impl Checker<'_> {
    /// Marks `node` if it is a case: its parent is a send-like node.
    fn mark(&mut self, node: &Node<'_>) {
        if let Some(c) = node.as_case_node() {
            self.unsupported_parent
                .insert(c.case_keyword_loc().start() as usize);
        }
    }

    fn mark_args(&mut self, args: Option<ruby_prism::ArgumentsNode<'_>>) {
        if let Some(args) = args {
            for a in args.arguments().iter() {
                self.mark(&a);
            }
        }
    }

    /// `Node#source` of `begin..end`, as Parser's buffer holds it.
    fn text(&self, begin: usize, end: usize) -> Vec<u8> {
        let mut out = vec![];
        self.source.buffer_bytes(begin, end, &mut out);
        out
    }

    fn on_case(&mut self, node: &CaseNode<'_>) {
        let kw = node.case_keyword_loc();
        let kw_begin = kw.start() as usize;
        if node.predicate().is_some() || self.unsupported_parent.contains(&kw_begin) {
            return;
        }
        let whens: Vec<WhenNode<'_>> = node
            .conditions()
            .iter()
            .filter_map(|w| w.as_when_node())
            .collect();
        let mut bodies: Vec<Node<'_>> = whens
            .iter()
            .filter_map(|w| w.statements().map(|s| s.as_node()))
            .collect();
        if let Some(s) = node.else_clause().and_then(|e| e.statements()) {
            bodies.push(s.as_node());
        }
        if bodies.iter().any(contains_return) {
            return;
        }
        let corrector = self.autocorrect(kw_begin, &whens);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: kw_begin,
            end: kw.end() as usize,
            correctable: true,
            corrector,
            ..Default::default()
        });
    }

    fn autocorrect(&self, case_begin: usize, whens: &[WhenNode<'_>]) -> Option<Corrector> {
        let src = self.source;
        let first = whens.first()?;
        let mut c = Corrector::new(src.raw.len());
        // `correct_case_when`
        let case_end = first.when_keyword_loc().end() as usize;
        c.replace(case_begin, case_end, "if").ok()?;
        // `keep_first_when_comment`
        let indent = " ".repeat(super::util::column(src, case_begin));
        let first_line = super::util::line0(src, case_begin);
        let last_line = super::util::line0(src, case_end);
        let mut comments = vec![];
        for line in first_line..last_line {
            if let Some(&(b, mut e)) = self.comment_index.get(&line) {
                // Parser's buffer has no CR before a LF.
                if e > b && src.raw[e - 1] == b'\r' && src.raw.get(e) == Some(&b'\n') {
                    e -= 1;
                }
                comments.extend_from_slice(indent.as_bytes());
                comments.extend(self.text(b, e));
                comments.push(b'\n');
            }
        }
        c.insert_before(
            super::util::line_start_of(src, case_begin),
            case_end,
            comments,
        )
        .ok()?;
        for w in &whens[1..] {
            let k = w.when_keyword_loc();
            c.replace(k.start() as usize, k.end() as usize, "elsif")
                .ok()?;
        }
        // `correct_when_conditions`
        let has_grandparent = self.root_case != Some(case_begin);
        for w in whens {
            let conditions: Vec<Node<'_>> = w.conditions().iter().collect();
            let (Some(cfirst), Some(clast)) = (conditions.first(), conditions.last()) else {
                continue;
            };
            if let Some(then) = w.then_keyword_loc().filter(|_| has_grandparent) {
                c.replace(clast.location().end() as usize, then.end() as usize, "\n")
                    .ok()?;
            }
            if conditions.len() < 2 {
                continue;
            }
            let mut joined = vec![];
            for (i, cond) in conditions.iter().enumerate() {
                if i > 0 {
                    joined.extend_from_slice(b" || ");
                }
                let l = cond.location();
                let text = self.text(l.start() as usize, l.end() as usize);
                if needs_parens(cond) {
                    joined.push(b'(');
                    joined.extend(text);
                    joined.push(b')');
                } else {
                    joined.extend(text);
                }
            }
            c.replace(
                cfirst.location().start() as usize,
                clast.location().end() as usize,
                joined,
            )
            .ok()?;
        }
        Some(c)
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        self.on_case(node);
        ruby_prism::visit_case_node(self, node);
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r);
        }
        self.mark_args(node.arguments());
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `match_with_lvasgn(regexp, value)`: its operands' parent is not a
        // `send`.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        if let Some(args) = call.arguments() {
            for a in args.arguments().iter() {
                self.visit(&a);
            }
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r);
        }
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r);
        }
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r);
        }
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.mark(&node.receiver());
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r);
        }
        self.mark_args(node.arguments());
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r);
        }
        self.mark_args(node.arguments());
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.mark(&r);
        }
        self.mark_args(node.arguments());
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        self.mark(&node.receiver());
        self.mark_args(node.arguments());
        ruby_prism::visit_index_target_node(self, node);
    }

    fn visit_return_node(&mut self, node: &ruby_prism::ReturnNode<'pr>) {
        self.mark_args(node.arguments());
        ruby_prism::visit_return_node(self, node);
    }

    fn visit_break_node(&mut self, node: &ruby_prism::BreakNode<'pr>) {
        self.mark_args(node.arguments());
        ruby_prism::visit_break_node(self, node);
    }

    fn visit_next_node(&mut self, node: &ruby_prism::NextNode<'pr>) {
        self.mark_args(node.arguments());
        ruby_prism::visit_next_node(self, node);
    }

    fn visit_yield_node(&mut self, node: &ruby_prism::YieldNode<'pr>) {
        self.mark_args(node.arguments());
        ruby_prism::visit_yield_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        self.mark_args(node.arguments());
        ruby_prism::visit_super_node(self, node);
    }
}
