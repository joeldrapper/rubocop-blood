//! `Style/NilComparison`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` (no `on_csend`) for `==`, `===`
//! and `nil?`. With `EnforcedStyle: predicate` it reports
//! `(send _ {:== :===} nil)` at the selector and replaces it with `.nil?`
//! (parenthesizing an operator-expression receiver); with `comparison` it
//! reports `(send _ :nil?)` and replaces `.nil?` with ` == nil`, wrapping
//! the call in parentheses when its parent is an operator expression or a
//! call it is the receiver of.
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser `send` is a `CallNode` without safe navigation (`&.` is a
//!   `csend`, which this cop never sees). A call with a literal block is a
//!   Parser `block` wrapping the `send`: the `send` keeps its range without
//!   the block ([`send_range`]), and its parent is then the `block` (never an
//!   operator expression nor a call), so it is not wrapped. A `&blk` is a
//!   Parser argument: `x.nil?(&b)` and `x.==(nil, &b)` do not match.
//! * The patterns' `nil` is a `NilNode` as the only argument; `(nil)` is a
//!   `begin` and does not match.
//! * `node.parent` is found on a stack of Prism ancestors. Prism's
//!   `StatementsNode` and `ArgumentsNode` are not Parser nodes: a lone
//!   statement's Parser parent is the enclosing construct (only a ternary
//!   `if`, possibly through its `ElseNode`, matters here; any other body
//!   construct is no operator expression), more statements make a `begin`.
//!   An argument's parent is the call (`a + x.nil?`), except the `=~` call
//!   inside a `MatchWriteNode`, which is Parser's `match_with_lvasgn`.
//! * `operator_send?` is a `send` (no `&.`; a `CallNode` with a literal
//!   block is a `block`) with an operator method other than `[]`/`[]=`.
//!   `operator_keyword?` is `AndNode`/`OrNode` (`&&`, `and`, `||`, `or`);
//!   `not x` is `(send x :!)`. A ternary is an `IfNode` without
//!   `if_keyword_loc`. `range`/`iflipflop`/`eflipflop` are `RangeNode` and
//!   `FlipFlopNode`.
//! * `assignment?` on a `send`/`csend` is rubocop-ast's `setter_method?`
//!   (`loc.operator`): `a.b = x.nil?`, `a&.b = x.nil?`, `a[0] = x.nil?` and
//!   even `a[x.nil?] = 1` wrap (the `[]=` exclusion in `operator_send?` is
//!   moot); a multiple assignment target (`CallTargetNode`,
//!   `IndexTargetNode`) has no operator, so `a[x.nil?], b = 1, 2` does not.
//!   On every other node `assignment?` (`lvasgn ivasgn cvasgn gvasgn casgn
//!   masgn op_asgn or_asgn and_asgn`) covers the variable, constant and constant path `*WriteNode`
//!   families and `MultiWriteNode`. `Call*WriteNode`/`Index*WriteNode` are
//!   `op_asgn`/`or_asgn`/`and_asgn` around a `send`: as their value the call
//!   is an assignment's child, as their receiver it is the receiver of the
//!   inner `send`; both wrap. Their index arguments are the `[]` send's
//!   (no wrap). `x.nil?::A = 1` (and `||=`, a `ConstantPathTargetNode` in a
//!   multiple assignment) is a `casgn` whose scope is the call: it wraps.
//! * `comment_before_dot?` uses `processed_source.contains_comment?`, which
//!   is line based: any comment starting on a line from the receiver's end
//!   to the dot suppresses the offense, including a trailing comment on a
//!   one-line `x.nil? # note` (an upstream quirk, reproduced).
//! * `receiver.source` (the parenthesized correction) is the buffer text
//!   ([`SourceFile::buffer_bytes`]): transcoded to UTF-8 from the magic
//!   comment's encoding, CRLF as LF.

use crate::config::Value;
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};
use std::collections::HashSet;

use super::util::{literal_block, operator_method, send_range};

pub const COP_NAME: &str = "Style/NilComparison";

const PREDICATE_MSG: &str = "Prefer the use of the `nil?` predicate.";
const EXPLICIT_MSG: &str = "Prefer the use of the `==` comparison.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NilComparison),
    notes: "0 diffs on the spec corpus, 5 real-world trees (own and default config) and EnforcedStyle: comparison (3434 offenses); -a/-A autocorrect 0 diffs on rails/mastodon/discourse (both styles) and the spec corpus; adversarial parent shapes and CRLF checked against upstream; ISO-8859-1 and Shift_JIS fixtures (LF, CRLF) 0 diffs and -A byte-identical in both styles",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NilComparison;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnforcedStyle {
    Predicate,
    Comparison,
}

#[derive(Debug, Clone, Copy)]
pub struct Config {
    pub style: EnforcedStyle,
}

impl super::NativeCop for NilComparison {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style`: `EnforcedStyle.to_sym`, which
        // must be one of `SupportedStyles` (upstream raises otherwise, so
        // the bridge reproduces it).
        let sym = |v: &Value| match v {
            Value::Str(s) | Value::Sym(s) => Some(s.clone()),
            _ => None,
        };
        let style = cop_config
            .get("EnforcedStyle")
            .and_then(sym)
            .ok_or("EnforcedStyle is not a string")?;
        let supported = cop_config
            .get("SupportedStyles")
            .and_then(|v| match v {
                // Upstream's `map(&:to_sym)` raises on any non-string entry.
                Value::Array(a) => a.iter().map(sym).collect::<Option<Vec<_>>>(),
                _ => None,
            })
            .ok_or("SupportedStyles is not an array of strings")?;
        if !supported.contains(&style) {
            return Err(format!("unsupported EnforcedStyle {style}"));
        }
        let style = match style.as_str() {
            "predicate" => EnforcedStyle::Predicate,
            "comparison" => EnforcedStyle::Comparison,
            _ => return Err(format!("unsupported EnforcedStyle {style}")),
        };
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Config { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comment_lines: HashSet<usize> = if self.style == EnforcedStyle::Comparison {
            let index = file.source.line_index();
            file.parse
                .comments()
                .map(|c| index.line_of(c.location().start() as usize))
                .collect()
        } else {
            HashSet::new()
        };
        check(file.source, &file.parse.node(), self, &comment_lines)
    }
}

/// Runs the cop over one parsed file; `comment_lines` holds the 0-based
/// line of each comment's start (only read in the comparison style).
pub fn check(
    source: &SourceFile,
    root: &Node<'_>,
    cfg: &Config,
    comment_lines: &HashSet<usize>,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        cfg,
        comment_lines,
        stack: vec![],
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a, 'pr> {
    source: &'a SourceFile,
    cfg: &'a Config,
    comment_lines: &'a HashSet<usize>,
    /// Prism ancestors of the node being visited, innermost last. The
    /// generated visitor calls `visit_branch_node_enter` only for children
    /// it reaches through `visit`; a typed field (`CallNode#arguments`,
    /// `IfNode#statements`, `MatchWriteNode#call`, a constant path
    /// assignment's `target`) skips it. The kinds this cop inspects push
    /// themselves in their own `visit_*`, and `enter` pushes `None` for them.
    stack: Vec<Option<Node<'pr>>>,
    offenses: Vec<Offense>,
}

/// The node kinds that push themselves on [`Checker::stack`].
fn self_pushed(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::StatementsNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::ConstantPathNode { .. }
            | Node::CallNode { .. }
    )
}

impl<'pr> Visit<'pr> for Checker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let entry = if self_pushed(&node) { None } else { Some(node) };
        self.stack.push(entry);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_statements_node(self, node);
        self.stack.pop();
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_arguments_node(self, node);
        self.stack.pop();
    }

    fn visit_constant_path_node(&mut self, node: &ruby_prism::ConstantPathNode<'pr>) {
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_constant_path_node(self, node);
        self.stack.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // `on_send` only: a `csend` is never checked.
        if !node.is_safe_navigation() {
            self.on_send(node);
        }
        self.stack.push(Some(node.as_node()));
        ruby_prism::visit_call_node(self, node);
        self.stack.pop();
    }
}

impl Checker<'_, '_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        let Some(receiver) = node.receiver() else {
            return;
        };
        let comparison = self.cfg.style == EnforcedStyle::Comparison;
        if comparison && self.comment_before_dot(node, &receiver) {
            return;
        }
        let matched = if comparison {
            nil_check(node)
        } else {
            nil_comparison(node)
        };
        if !matched {
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        let (sel_begin, sel_end) = (selector.start() as usize, selector.end() as usize);
        let recv_end = receiver.location().end() as usize;
        let (node_begin, node_end) = send_range(node);
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: if comparison {
                EXPLICIT_MSG
            } else {
                PREDICATE_MSG
            }
            .to_string(),
            begin: sel_begin,
            end: sel_end,
            correctable: true,
            ..Default::default()
        };
        if comparison {
            // `autocorrect_to_comparison`.
            let mut c = Corrector::new(self.source.raw.len());
            let _ = c.replace(recv_end, sel_end, " == nil");
            if self.parent_needs_parens(node) {
                let _ = c.wrap(node_begin, node_end, "(", ")");
            }
            offense.corrector = Some(c);
        } else {
            // `autocorrect_to_predicate`.
            let edit = if operator_expression(&receiver) {
                let loc = receiver.location();
                let mut replacement = b"(".to_vec();
                self.source.buffer_bytes(
                    loc.start() as usize,
                    loc.end() as usize,
                    &mut replacement,
                );
                replacement.extend_from_slice(b").nil?");
                Edit {
                    begin: node_begin,
                    end: node_end,
                    replacement,
                    replacement_json: None,
                }
            } else {
                Edit {
                    begin: recv_end,
                    end: node_end,
                    replacement: b".nil?".to_vec(),
                    replacement_json: None,
                }
            };
            offense.edits = vec![edit];
        }
        self.offenses.push(offense);
    }

    /// `comment_before_dot?`: a comment starting on any line from the
    /// receiver's end through the dot (`contains_comment?` is line based).
    fn comment_before_dot(&self, node: &CallNode<'_>, receiver: &Node<'_>) -> bool {
        let Some(dot) = node.call_operator_loc() else {
            return false;
        };
        let index = self.source.line_index();
        let first = index.line_of(receiver.location().end() as usize);
        let last = index.line_of(dot.end() as usize);
        (first..=last).any(|l| self.comment_lines.contains(&l))
    }

    /// `operator_expression?(node.parent) || receiver_of_parent?(node)`,
    /// with the Parser parent reconstructed from the Prism ancestors.
    fn parent_needs_parens(&self, node: &CallNode<'_>) -> bool {
        // The Parser parent of a send with a literal block is the `block`.
        if literal_block(node).is_some() {
            return false;
        }
        let ancestors: Vec<&Node<'_>> = self.stack.iter().rev().flatten().take(3).collect();
        let at = |i: usize| ancestors.get(i - 1).copied();
        let Some(parent) = at(1) else {
            return false;
        };
        if let Some(stmts) = parent.as_statements_node() {
            // More than one statement is a Parser `begin`.
            if stmts.body().iter().count() != 1 {
                return false;
            }
            return match at(2) {
                Some(g) if g.as_if_node().is_some() => is_ternary(g),
                Some(g) if g.as_else_node().is_some() => at(3).is_some_and(is_ternary),
                _ => false,
            };
        }
        if parent.as_arguments_node().is_some() {
            return match at(2).and_then(|g| g.as_call_node()) {
                Some(call) => {
                    (operator_send(&call) || setter(&call))
                        && !at(3).is_some_and(|m| m.as_match_write_node().is_some())
                }
                None => false,
            };
        }
        if let Some(path) = parent.as_constant_path_node() {
            // `x.nil?::A = 1` (and the operator forms) is a `casgn`.
            let loc = path.location();
            let same = |t: ruby_prism::ConstantPathNode<'_>| t.location().start() == loc.start();
            return match at(2) {
                Some(g) => {
                    g.as_constant_path_write_node()
                        .is_some_and(|w| same(w.target()))
                        || g.as_constant_path_operator_write_node()
                            .is_some_and(|w| same(w.target()))
                        || g.as_constant_path_or_write_node()
                            .is_some_and(|w| same(w.target()))
                        || g.as_constant_path_and_write_node()
                            .is_some_and(|w| same(w.target()))
                }
                None => false,
            };
        }
        // A `CallNode` parent: the call is its receiver (`call_type?`).
        parent.as_call_node().is_some()
            || parent.as_call_target_node().is_some()
            || parent.as_index_target_node().is_some()
            || parent.as_constant_path_target_node().is_some()
            || operator_expression(parent)
    }
}

/// `(send _ {:== :===} nil)`.
fn nil_comparison(node: &CallNode<'_>) -> bool {
    if !matches!(node.name().as_slice(), b"==" | b"===") || has_block_pass(node) {
        return false;
    }
    let Some(args) = node.arguments() else {
        return false;
    };
    let mut args = args.arguments().iter();
    matches!((args.next(), args.next()), (Some(a), None) if a.as_nil_node().is_some())
}

/// `(send _ :nil?)`.
fn nil_check(node: &CallNode<'_>) -> bool {
    node.name().as_slice() == b"nil?" && node.arguments().is_none() && !has_block_pass(node)
}

fn has_block_pass(node: &CallNode<'_>) -> bool {
    node.block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
}

/// A ternary `if` (`loc.question`).
fn is_ternary(node: &Node<'_>) -> bool {
    node.as_if_node()
        .is_some_and(|i| i.if_keyword_loc().is_none())
}

/// `operator_send?` on the `send` itself (a literal block around it is the
/// caller's concern).
fn operator_send(call: &CallNode<'_>) -> bool {
    let name = call.name();
    let name = name.as_slice();
    !call.is_safe_navigation() && operator_method(name) && name != b"[]" && name != b"[]="
}

/// A `send`/`csend`'s `assignment?` (`setter_method?`, `loc.operator`):
/// `a.b = v`, `a&.b = v`, `a[i] = v`; not a multiple assignment target.
fn setter(call: &CallNode<'_>) -> bool {
    call.equal_loc().is_some()
}

/// `operator_expression?` for the Parser node a Prism node stands for.
fn operator_expression(node: &Node<'_>) -> bool {
    if let Some(call) = node.as_call_node() {
        // A call with a literal block is a Parser `block`.
        return (literal_block(&call).is_none() && operator_send(&call)) || setter(&call);
    }
    node.as_and_node().is_some()
        || node.as_or_node().is_some()
        || is_ternary(node)
        || node.as_range_node().is_some()
        || node.as_flip_flop_node().is_some()
        || is_assignment(node)
}

/// `assignment?`: `lvasgn ivasgn cvasgn gvasgn casgn masgn op_asgn or_asgn
/// and_asgn`.
fn is_assignment(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The corrected source of each offense, in order.
    fn run(src: &str, style: EnforcedStyle) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let index = file.line_index();
        let lines = result
            .comments()
            .map(|c| index.line_of(c.location().start() as usize))
            .collect();
        let mut offs = check(&file, &result.node(), &Config { style }, &lines);
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let out = match &o.corrector {
                    Some(c) => c.rewrite(src.as_bytes()),
                    None => {
                        let mut out = src.as_bytes().to_vec();
                        for e in o.edits.iter().rev() {
                            out.splice(e.begin..e.end, e.replacement.iter().copied());
                        }
                        out
                    }
                };
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect()
    }

    fn one(src: &str, style: EnforcedStyle) -> String {
        let r = run(src, style);
        assert_eq!(r.len(), 1, "{src:?}: {r:?}");
        r[0].1.clone()
    }

    #[test]
    fn predicate() {
        use EnforcedStyle::Predicate as P;
        assert_eq!(one("x == nil\n", P), "x.nil?\n");
        assert_eq!(one("x === nil\n", P), "x.nil?\n");
        assert_eq!(one("x.==(nil)\n", P), "x.nil?\n");
        assert_eq!(one("!x == nil\n", P), "(!x).nil?\n");
        assert_eq!(one("a + b == nil\n", P), "(a + b).nil?\n");
        assert_eq!(one("a[0] == nil\n", P), "a[0].nil?\n");
        assert!(run("x&.==(nil)\nx == (nil)\nx.==(nil, &b)\nx.nil?\n", P).is_empty());
    }

    #[test]
    fn comparison() {
        use EnforcedStyle::Comparison as C;
        assert_eq!(one("x.nil?\n", C), "x == nil\n");
        assert_eq!(one("x\n  .nil?\n", C), "x == nil\n");
        assert_eq!(one("!x.nil?\n", C), "!(x == nil)\n");
        assert_eq!(one("ary << x.nil?\n", C), "ary << (x == nil)\n");
        assert_eq!(one("x.nil?.to_s\n", C), "(x == nil).to_s\n");
        assert_eq!(one("x.nil?&.to_s\n", C), "(x == nil)&.to_s\n");
        assert_eq!(one("foo(x.nil?)\n", C), "foo(x == nil)\n");
        assert_eq!(one("a = x.nil?\n", C), "a = (x == nil)\n");
        assert_eq!(one("a.b = x.nil?\n", C), "a.b = (x == nil)\n");
        assert_eq!(one("a&.b = x.nil?\n", C), "a&.b = (x == nil)\n");
        assert_eq!(one("a[x.nil?] = 1\n", C), "a[(x == nil)] = 1\n");
        assert_eq!(one("a.[]=(x.nil?, 1)\n", C), "a.[]=(x == nil, 1)\n");
        assert_eq!(one("a.b=(x.nil?)\n", C), "a.b=(x == nil)\n");
        assert_eq!(one("x.nil?.a, b = 1, 2\n", C), "(x == nil).a, b = 1, 2\n");
        assert_eq!(
            one("a = <<~A.nil?\n  hi\nA\n", C),
            "a = (<<~A == nil)\n  hi\nA\n"
        );
        assert_eq!(one("a[x.nil?], b = 1, 2\n", C), "a[x == nil], b = 1, 2\n");
        assert_eq!(one("/(?<q>.)/ =~ x.nil?\n", C), "/(?<q>.)/ =~ x == nil\n");
        assert_eq!(one("a[0] ||= x.nil?\n", C), "a[0] ||= (x == nil)\n");
        assert_eq!(one("a[x.nil?] += 1\n", C), "a[x == nil] += 1\n");
        assert_eq!(one("c ? x.nil? : 1\n", C), "c ? (x == nil) : 1\n");
        assert_eq!(one("c ? 1 : x.nil?\n", C), "c ? 1 : (x == nil)\n");
        assert_eq!(one("if c then x.nil? end\n", C), "if c then x == nil end\n");
        assert_eq!(one("a && x.nil?\n", C), "a && (x == nil)\n");
        assert_eq!(one("(x.nil?)\n", C), "(x == nil)\n");
        assert_eq!(one("x.nil?..1\n", C), "(x == nil)..1\n");
        assert_eq!(one("x.nil?::A = 1\n", C), "(x == nil)::A = 1\n");
        assert_eq!(one("x.nil? { }\n", C), "x == nil { }\n");
        assert!(run("x # c\n  .nil?\nx.nil? # c\nx&.nil?\nnil?\nx.nil?(&b)\n", C).is_empty());
    }
}
