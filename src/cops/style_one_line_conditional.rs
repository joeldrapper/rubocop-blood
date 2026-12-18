//! `Style/OneLineConditional`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every non-modifier, non-ternary `if`
//! node (`OnNormalIfUnless`) that fits on one line and has an `else` branch,
//! skipping `elsif` nodes and ones whose `if_branch` is a `begin`. It
//! corrects to a ternary, or to a multi-line `if` through `IfThenCorrector`
//! when `AlwaysCorrectToMultiline` is set or the node has an `elsif` / an
//! `else` branch that is a `begin` with two or more children. Both
//! corrections are one `corrector.replace` of the node (`edits`).
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `if` is Prism's `IfNode` (with an `if`/`elsif` keyword) and
//!   `UnlessNode`; a ternary has no `if_keyword_loc`, a modifier form no
//!   `end`. Parser builds `unless c then a else b end` as `(if c b a)`:
//!   `if_branch`/`else_branch` are in source order (then body, else body),
//!   but `ternary_replacement` destructures the children, so an `unless`
//!   gives `c ? b : a`.
//! * A branch body is Prism's `StatementsNode`: empty is Parser's `nil`, one
//!   statement is that node, two or more are an implicit `begin` spanning
//!   the first through the last statement. A `ParenthesesNode` is Parser's
//!   `begin` too (its children are the parentheses' statements), so
//!   `if c then (a) else b end` is skipped (`if_branch.begin_type?`), as
//!   upstream does.
//! * `else_branch` is the `ElseNode`'s body (`nil` when empty, so no
//!   offense), or the `elsif` `IfNode`.
//! * `node.parent` only matters through `operator_keyword?` (an `AndNode` /
//!   `OrNode` operand), `send_type? && operator_method?` (a non-`&.`
//!   `CallNode` naming an operator, with the `if` as receiver or direct
//!   argument; not the call inside a `MatchWriteNode`, which is
//!   `match_with_lvasgn`), a call's receiver, a `ConstantPathNode` /
//!   `ConstantPathTargetNode` parent (`const`/`casgn` namespace) and a
//!   ternary's predicate. The walk records those `if` nodes before reaching
//!   them.
//! * `requires_parentheses?`: `assignment?` covers a setter send (Parser's
//!   `loc.operator`, Prism's `equal_loc`: `a.b = 1`, `a[0] = 1`).
//!   `send`/`csend` is a `CallNode` without a
//!   literal block (with one it is Parser's `block`); its arguments include
//!   a `&blk`; `parenthesized_call?` is an opening `(`. Prefix `not` is a
//!   `CallNode` `!` whose selector is `not`. `break`/`next`/`return` take
//!   their arguments from a leading `begin` (`WrappedArguments`), so
//!   `return()` and `break (), 2` have none; their `loc` has no `begin`, so
//!   any argument means parentheses. `def`/`defs` with parameters always get
//!   parentheses (their `loc` has no `begin`), an upstream quirk kept here.
//!   `defined?`/`yield`/`super` are parenthesized when Prism has an
//!   `lparen_loc`.
//! * `part_of_ignored_node?`/`ignore_node` run inside the corrector block
//!   (only on enabled lines); Commissioner's pre-order means an outer
//!   single-line `if` is corrected first and every `if` inside it then
//!   yields an empty corrector, so it is reported uncorrectable, as
//!   upstream does.
//! * Source fragments in corrections are `node.source`, Parser's buffer
//!   text: UTF-8 and CRLF-normalised (`SourceFile::buffer_bytes`).
//! * `IfThenCorrector` indents with `' ' * node.source_range.column`, a
//!   character column.

use super::nodes::{Kind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    AndNode, CallNode, ConstantPathNode, ConstantPathTargetNode, IfNode, MatchWriteNode, Node,
    OrNode, StatementsNode, UnlessNode,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/OneLineConditional";

const MSG_SUFFIX: &str = "over single-line `%/then/else/end` constructs.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OneLineConditional),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            AlwaysCorrectToMultiline and Layout/IndentationWidth Width variants, \
            autocorrect -a/-A (corpus, specs, edge-case stress files)",
};

pub struct OneLineConditional;

#[derive(Clone, Copy)]
pub struct Settings {
    /// `AlwaysCorrectToMultiline`.
    pub always_multiline: bool,
    /// `configured_indentation_width`.
    pub width: usize,
}

fn width_param(v: Option<&crate::config::value::Value>) -> Result<Option<usize>, String> {
    use crate::config::value::Value;
    match v {
        None => Ok(None),
        Some(v) if !v.truthy() => Ok(None),
        Some(Value::Int(i)) if *i >= 0 => Ok(Some(*i as usize)),
        Some(other) => Err(format!("unsupported indentation width {}", other.to_s())),
    }
}

impl super::NativeCop for OneLineConditional {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let always_multiline = cop_config
            .get("AlwaysCorrectToMultiline")
            .is_some_and(|v| v.truthy());
        let own = width_param(cop_config.get("IndentationWidth"))?;
        let base = match own {
            Some(w) => Some(w),
            None => width_param(
                config
                    .for_cop("Layout/IndentationWidth")
                    .and_then(|c| c.get("Width")),
            )?,
        };
        Ok(Box::new(Settings {
            always_multiline,
            width: base.unwrap_or(2),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), *self, &|b, e| {
            file.enabled_lines(COP_NAME, b, e)
        })
    }
}

/// The offenses for the file; `enabled(begin, end)` is `enabled_lines?`.
pub fn check(
    source: &SourceFile,
    nodes: &NodeIndex<'_>,
    settings: Settings,
    enabled: &dyn Fn(usize, usize) -> bool,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        settings,
        enabled,
        tight: HashSet::new(),
        match_calls: HashSet::new(),
        ignored: vec![],
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        Kind::AndNode,
        Kind::OrNode,
        Kind::MatchWriteNode,
        Kind::CallNode,
        Kind::ConstantPathNode,
        Kind::ConstantPathTargetNode,
        Kind::IfNode,
        Kind::UnlessNode,
    ]) {
        let node = nodes.node(id);
        if let Some(n) = node.as_and_node() {
            v.visit_and(&n);
        } else if let Some(n) = node.as_or_node() {
            v.visit_or(&n);
        } else if let Some(n) = node.as_match_write_node() {
            v.visit_match_write(&n);
        } else if let Some(n) = node.as_call_node() {
            v.visit_call(&n);
        } else if let Some(n) = node.as_constant_path_node() {
            v.visit_constant_path(&n);
        } else if let Some(n) = node.as_constant_path_target_node() {
            v.visit_constant_path_target(&n);
        } else if let Some(n) = node.as_if_node() {
            v.visit_if(&n);
        } else if let Some(n) = node.as_unless_node() {
            v.visit_unless(&n);
        }
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    settings: Settings,
    enabled: &'a dyn Fn(usize, usize) -> bool,
    /// Conditionals whose Parser parent makes `ternary_correction` wrap the
    /// ternary in parentheses.
    tight: HashSet<(usize, usize)>,
    /// Calls that are a `MatchWriteNode`'s (`match_with_lvasgn`, not `send`).
    match_calls: HashSet<(usize, usize)>,
    /// `ignore_node`d ranges.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn is_conditional(node: &Node<'_>) -> bool {
    node.as_if_node().is_some() || node.as_unless_node().is_some()
}

/// The statements of a body, empty when there are none.
fn stmts<'pr>(s: &Option<StatementsNode<'pr>>) -> Vec<Node<'pr>> {
    s.as_ref()
        .map(|s| s.body().iter().collect())
        .unwrap_or_default()
}

/// Number of children of the Parser `begin` for a `ParenthesesNode` body.
fn paren_children(body: Option<Node<'_>>) -> usize {
    match body {
        None => 0,
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().count(),
            None => 1,
        },
    }
}

/// A Parser branch built from a body: `begin_type?`.
fn is_begin(body: &[Node<'_>]) -> bool {
    body.len() >= 2 || (body.len() == 1 && body[0].as_parentheses_node().is_some())
}

/// The source range of the Parser node for a non-empty body.
fn body_range(body: &[Node<'_>]) -> Option<(usize, usize)> {
    let first = body.first()?;
    let last = body.last()?;
    Some((
        first.location().start() as usize,
        last.location().end() as usize,
    ))
}

enum Else<'pr> {
    /// No `else` (or an empty one: Parser's `nil`).
    None,
    Body(Vec<Node<'pr>>),
    Elsif(IfNode<'pr>),
}

/// An `if`/`unless`/`elsif` as `IfNode` sees it.
struct Cond<'pr> {
    range: (usize, usize),
    keyword: &'pr [u8],
    predicate: Node<'pr>,
    /// The then body (`if_branch`, in source order).
    then: Vec<Node<'pr>>,
    else_: Else<'pr>,
    unless: bool,
}

impl<'pr> Cond<'pr> {
    fn of_if(node: &IfNode<'pr>) -> Option<Cond<'pr>> {
        let keyword = node.if_keyword_loc()?.as_slice();
        let else_ = match node.subsequent() {
            None => Else::None,
            Some(s) => match s.as_if_node() {
                Some(elsif) => Else::Elsif(elsif),
                None => match s.as_else_node() {
                    Some(e) => {
                        let body = stmts(&e.statements());
                        if body.is_empty() {
                            Else::None
                        } else {
                            Else::Body(body)
                        }
                    }
                    None => Else::None,
                },
            },
        };
        let l = node.location();
        Some(Cond {
            range: (l.start() as usize, l.end() as usize),
            keyword,
            predicate: node.predicate(),
            then: stmts(&node.statements()),
            else_,
            unless: false,
        })
    }

    fn of_unless(node: &UnlessNode<'pr>) -> Cond<'pr> {
        let body = node
            .else_clause()
            .map(|e| stmts(&e.statements()))
            .unwrap_or_default();
        let l = node.location();
        Cond {
            range: (l.start() as usize, l.end() as usize),
            keyword: node.unless_keyword_loc().as_slice(),
            predicate: node.predicate(),
            then: stmts(&node.statements()),
            else_: if body.is_empty() {
                Else::None
            } else {
                Else::Body(body)
            },
            unless: true,
        }
    }
}

impl Checker<'_> {
    fn mark(&mut self, node: &Node<'_>) {
        if is_conditional(node) {
            self.tight.insert(range(node));
        }
    }

    /// Appends a range's `source` as Parser's buffer holds it (UTF-8, LF).
    fn push_source(&self, out: &mut Vec<u8>, (b, e): (usize, usize)) {
        self.source.buffer_bytes(b, e, out);
    }

    fn on_normal_if_unless(&mut self, cond: &Cond<'_>, modifier: bool) {
        if modifier {
            return;
        }
        let (begin, end) = cond.range;
        if self.source.line_index().line_of(begin) != self.source.line_index().line_of(end) {
            return;
        }
        if matches!(cond.else_, Else::None) {
            return;
        }
        if cond.keyword == b"elsif" || is_begin(&cond.then) {
            return;
        }
        let multiline = self.settings.always_multiline || cannot_replace_to_ternary(cond);
        let keyword = String::from_utf8_lossy(cond.keyword);
        let message = if multiline {
            format!(
                "Favor multi-line `{keyword}` {}",
                MSG_SUFFIX.replace('%', &keyword)
            )
        } else {
            format!(
                "Favor the ternary operator (`?:`) {}",
                MSG_SUFFIX.replace('%', &keyword)
            )
        };
        let mut edits = None;
        if (self.enabled)(begin, end) && !self.ignored.iter().any(|&(b, e)| b <= begin && e >= end)
        {
            let replacement = if multiline {
                self.if_then_replacement(cond, None)
            } else {
                self.ternary_correction(cond)
            };
            edits = Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]);
            self.ignored.push(cond.range);
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: edits.is_some(),
            edits: edits.unwrap_or_default(),
            ..Default::default()
        });
    }

    fn ternary_correction(&self, cond: &Cond<'_>) -> Vec<u8> {
        let replaced = self.ternary_replacement(cond);
        if self.tight.contains(&cond.range) {
            let mut out = b"(".to_vec();
            out.extend_from_slice(&replaced);
            out.push(b')');
            out
        } else {
            replaced
        }
    }

    fn ternary_replacement(&self, cond: &Cond<'_>) -> Vec<u8> {
        let then = cond.then.first();
        let other = match &cond.else_ {
            Else::Body(b) => b.first(),
            _ => None,
        };
        let (first, second) = if cond.unless {
            (other, then)
        } else {
            (then, other)
        };
        let mut out = self.expr_replacement(Some(&cond.predicate));
        out.extend_from_slice(b" ? ");
        out.extend(self.expr_replacement(first));
        out.extend_from_slice(b" : ");
        out.extend(self.expr_replacement(second));
        out
    }

    fn expr_replacement(&self, node: Option<&Node<'_>>) -> Vec<u8> {
        let Some(node) = node else {
            return b"nil".to_vec();
        };
        let mut out = Vec::new();
        if requires_parentheses(node) {
            out.push(b'(');
            self.push_source(&mut out, range(node));
            out.push(b')');
        } else {
            self.push_source(&mut out, range(node));
        }
        out
    }

    /// `IfThenCorrector#replacement`.
    fn if_then_replacement(&self, cond: &Cond<'_>, indentation: Option<&[u8]>) -> Vec<u8> {
        let own;
        let indentation = match indentation {
            Some(i) => i,
            None => {
                own = vec![b' '; crate::cops::util::column(self.source, cond.range.0)];
                &own[..]
            }
        };
        let body_indent = vec![b' '; self.settings.width];
        let mut out = Vec::new();
        if cond.keyword == b"elsif" {
            out.extend_from_slice(indentation);
        }
        out.extend_from_slice(cond.keyword);
        out.push(b' ');
        self.push_source(&mut out, range(&cond.predicate));
        out.push(b'\n');
        out.extend_from_slice(indentation);
        out.extend_from_slice(&body_indent);
        match body_range(&cond.then) {
            Some(r) => self.push_source(&mut out, r),
            None => out.extend_from_slice(b"nil"),
        }
        out.push(b'\n');
        // `rewrite_else_branch`, on Parser's `else_branch` (the else body for
        // an `unless` too).
        match &cond.else_ {
            Else::None => out.extend_from_slice(b"end"),
            Else::Elsif(elsif) => match Cond::of_if(elsif) {
                Some(c) => out.extend(self.if_then_replacement(&c, Some(indentation))),
                None => out.extend_from_slice(b"end"),
            },
            Else::Body(body) => {
                out.extend_from_slice(indentation);
                out.extend_from_slice(b"else\n");
                out.extend_from_slice(indentation);
                out.extend_from_slice(&body_indent);
                if let Some(r) = body_range(body) {
                    self.push_source(&mut out, r);
                }
                out.push(b'\n');
                out.extend_from_slice(indentation);
                out.extend_from_slice(b"end");
            }
        }
        out
    }
}

fn cannot_replace_to_ternary(cond: &Cond<'_>) -> bool {
    match &cond.else_ {
        Else::Elsif(_) => true,
        Else::Body(body) => {
            body.len() >= 2
                || body[0]
                    .as_parentheses_node()
                    .is_some_and(|p| paren_children(p.body()) >= 2)
        }
        Else::None => false,
    }
}

/// `requires_parentheses?` on the Parser node for `node`.
fn requires_parentheses(node: &Node<'_>) -> bool {
    match node {
        // and or if rescue while until while_post until_post
        // match_pattern match_pattern_p
        Node::AndNode { .. }
        | Node::OrNode { .. }
        | Node::IfNode { .. }
        | Node::UnlessNode { .. }
        | Node::RescueModifierNode { .. }
        | Node::WhileNode { .. }
        | Node::UntilNode { .. }
        | Node::MatchRequiredNode { .. }
        | Node::MatchPredicateNode { .. } => true,
        // `assignment?`
        Node::LocalVariableWriteNode { .. }
        | Node::InstanceVariableWriteNode { .. }
        | Node::ClassVariableWriteNode { .. }
        | Node::GlobalVariableWriteNode { .. }
        | Node::ConstantWriteNode { .. }
        | Node::ConstantPathWriteNode { .. }
        | Node::MultiWriteNode { .. }
        | Node::LocalVariableOperatorWriteNode { .. }
        | Node::LocalVariableOrWriteNode { .. }
        | Node::LocalVariableAndWriteNode { .. }
        | Node::InstanceVariableOperatorWriteNode { .. }
        | Node::InstanceVariableOrWriteNode { .. }
        | Node::InstanceVariableAndWriteNode { .. }
        | Node::ClassVariableOperatorWriteNode { .. }
        | Node::ClassVariableOrWriteNode { .. }
        | Node::ClassVariableAndWriteNode { .. }
        | Node::GlobalVariableOperatorWriteNode { .. }
        | Node::GlobalVariableOrWriteNode { .. }
        | Node::GlobalVariableAndWriteNode { .. }
        | Node::ConstantOperatorWriteNode { .. }
        | Node::ConstantOrWriteNode { .. }
        | Node::ConstantAndWriteNode { .. }
        | Node::ConstantPathOperatorWriteNode { .. }
        | Node::ConstantPathOrWriteNode { .. }
        | Node::ConstantPathAndWriteNode { .. }
        | Node::CallOperatorWriteNode { .. }
        | Node::CallOrWriteNode { .. }
        | Node::CallAndWriteNode { .. }
        | Node::IndexOperatorWriteNode { .. }
        | Node::IndexOrWriteNode { .. }
        | Node::IndexAndWriteNode { .. } => true,
        Node::CallNode { .. } => {
            let call = node.as_call_node().unwrap();
            if call.block().is_some_and(|b| b.as_block_node().is_some()) {
                return false; // Parser `block`
            }
            // `assignment?` is `setter_method?` (`loc.operator`) on a send:
            // `a.b = 1`, `a[0] = 1`.
            if call.equal_loc().is_some() {
                return true;
            }
            // `method_call_with_changed_precedence?`
            if crate::cops::util::has_parser_args(&call)
                && call.opening_loc().is_none_or(|o| o.as_slice() != b"(")
                && !crate::cops::util::operator_method(call.name().as_slice())
            {
                return true;
            }
            // `keyword?` is only `prefix_not?` for a send.
            call.name().as_slice() == b"!"
                && call.message_loc().is_some_and(|m| m.as_slice() == b"not")
        }
        Node::SuperNode { .. } => {
            let s = node.as_super_node().unwrap();
            match s.block() {
                Some(b) if b.as_block_node().is_some() => false,
                b => (s.arguments().is_some() || b.is_some()) && s.lparen_loc().is_none(),
            }
        }
        Node::YieldNode { .. } => {
            let y = node.as_yield_node().unwrap();
            y.arguments().is_some() && y.lparen_loc().is_none()
        }
        Node::DefinedNode { .. } => node.as_defined_node().unwrap().lparen_loc().is_none(),
        Node::ReturnNode { .. } => wrapped_arguments(node.as_return_node().unwrap().arguments()),
        Node::BreakNode { .. } => wrapped_arguments(node.as_break_node().unwrap().arguments()),
        Node::NextNode { .. } => wrapped_arguments(node.as_next_node().unwrap().arguments()),
        Node::DefNode { .. } => node.as_def_node().unwrap().parameters().is_some_and(|p| {
            p.requireds().iter().next().is_some()
                || p.optionals().iter().next().is_some()
                || p.rest().is_some()
                || p.posts().iter().next().is_some()
                || p.keywords().iter().next().is_some()
                || p.keyword_rest().is_some()
                || p.block().is_some()
        }),
        _ => false,
    }
}

/// `arguments?` of a `break`/`next`/`return` (`WrappedArguments`).
fn wrapped_arguments(args: Option<ruby_prism::ArgumentsNode<'_>>) -> bool {
    let Some(args) = args else {
        return false;
    };
    match args.arguments().iter().next() {
        None => false,
        Some(first) => match first.as_parentheses_node() {
            Some(p) => paren_children(p.body()) > 0,
            None => true,
        },
    }
}

impl Checker<'_> {
    fn visit_and(&mut self, node: &AndNode<'_>) {
        self.mark(&node.left());
        self.mark(&node.right());
    }

    fn visit_or(&mut self, node: &OrNode<'_>) {
        self.mark(&node.left());
        self.mark(&node.right());
    }

    fn visit_match_write(&mut self, node: &MatchWriteNode<'_>) {
        let l = node.call().location();
        self.match_calls
            .insert((l.start() as usize, l.end() as usize));
    }

    fn visit_call(&mut self, node: &CallNode<'_>) {
        let l = node.location();
        let is_match = self
            .match_calls
            .contains(&(l.start() as usize, l.end() as usize));
        if !is_match {
            if let Some(r) = node.receiver() {
                self.mark(&r);
            }
            if let Some(args) = node.arguments().filter(|_| {
                !node.is_safe_navigation()
                    && crate::cops::util::operator_method(node.name().as_slice())
            }) {
                for a in args.arguments().iter() {
                    self.mark(&a);
                }
            }
        }
    }

    fn visit_constant_path(&mut self, node: &ConstantPathNode<'_>) {
        if let Some(p) = node.parent() {
            self.mark(&p);
        }
    }

    fn visit_constant_path_target(&mut self, node: &ConstantPathTargetNode<'_>) {
        if let Some(p) = node.parent() {
            self.mark(&p);
        }
    }

    fn visit_if(&mut self, node: &IfNode<'_>) {
        match Cond::of_if(node) {
            // A ternary.
            None => self.mark(&node.predicate()),
            Some(cond) => {
                let modifier = cond.keyword == b"if" && node.end_keyword_loc().is_none();
                self.on_normal_if_unless(&cond, modifier);
            }
        }
    }

    fn visit_unless(&mut self, node: &UnlessNode<'_>) {
        let cond = Cond::of_unless(node);
        self.on_normal_if_unless(&cond, node.end_keyword_loc().is_none());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, always_multiline: bool) -> Vec<(String, String, Option<String>)> {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let settings = Settings {
            always_multiline,
            width: 2,
        };
        check(
            &source,
            &NodeIndex::build(&result.node()),
            settings,
            &|_, _| true,
        )
        .into_iter()
        .map(|o| {
            (
                src[o.begin..o.end].to_string(),
                o.message.clone(),
                o.edits
                    .first()
                    .map(|e| String::from_utf8(e.replacement.clone()).unwrap()),
            )
        })
        .collect()
    }

    fn fix(src: &str) -> Option<String> {
        run(src, false).into_iter().next().and_then(|o| o.2)
    }

    #[test]
    fn ternary() {
        assert_eq!(
            fix("if cond then run else dont end").unwrap(),
            "cond ? run : dont"
        );
        assert_eq!(
            fix("if cond then else dont end").unwrap(),
            "cond ? nil : dont"
        );
        assert_eq!(
            fix("unless cond then run else dont end").unwrap(),
            "cond ? dont : run"
        );
        assert_eq!(
            fix("if check 1 then run 2 else dont_run 3 end").unwrap(),
            "(check 1) ? (run 2) : (dont_run 3)"
        );
        assert_eq!(fix("a + if c then 1 else 2 end").unwrap(), "(c ? 1 : 2)");
        assert_eq!(
            fix("x = if c then 1 else 2 end.to_s").unwrap(),
            "(c ? 1 : 2)"
        );
        assert_eq!(
            fix("if c then Foo else Bar end::Baz = 1").unwrap(),
            "(c ? Foo : Bar)"
        );
        assert_eq!(
            fix("loop { if not a then return() else break 1 end }").unwrap(),
            "(not a) ? return() : (break 1)"
        );
        assert!(run("if cond then run else end", false).is_empty());
        assert!(run("if cond then (a) else b end", false).is_empty());
        assert!(run("if cond then x; y else z end", false).is_empty());
    }

    #[test]
    fn nested() {
        let o = run(
            "if cond then foo else if cond2; bar else baz end; end",
            false,
        );
        assert_eq!(o.len(), 2);
        assert_eq!(
            o[0].2.as_deref(),
            Some("cond ? foo : (if cond2; bar else baz end)")
        );
        assert_eq!(o[1].2, None);
    }

    #[test]
    fn multiline() {
        let o = run("if cond; foo; else bar; baz; end", false);
        assert_eq!(
            o[0].1,
            "Favor multi-line `if` over single-line `if/then/else/end` constructs."
        );
        assert_eq!(
            o[0].2.as_deref(),
            Some("if cond\n  foo\nelse\n  bar; baz\nend")
        );
        assert_eq!(
            fix("x = if a then b elsif c then d; e end").unwrap(),
            "if a\n      b\n    elsif c\n      d; e\nend"
        );
        let o = run("unless cond then run else dont end", true);
        assert_eq!(
            o[0].2.as_deref(),
            Some("unless cond\n  run\nelse\n  dont\nend")
        );
    }
}
