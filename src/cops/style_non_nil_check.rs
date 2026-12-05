//! `Style/NonNilCheck`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks the `send`s `x != nil` (always) and,
//! with `IncludeSemanticChanges`, `!x.nil?` and an `x.nil?` whose parent is
//! an `unless` whose condition is some `nil?` send. The last case is a
//! quirk reproduced here: the `nil?` send need not be the condition, the
//! sole statement of either branch counts too (`unless a.nil?; b.nil?; end`
//! reports `b.nil?`). Nothing is reported when `IncludeSemanticChanges` is
//! off and `Style/NilComparison` is enabled with `EnforcedStyle:
//! comparison`. The last expression of a predicate method's body is
//! ignored (`ignored_node?`, identity), looking into one level of
//! parentheses only when they are the whole body.
//!
//! Parser-vs-Prism mapping:
//!
//! * A call with a literal block is a Parser `block` node, so it is neither
//!   a matched `send` child nor the ignored last expression; the send itself
//!   is still checked, with its range ending before the block.
//! * Parser's `begin` for a parenthesized expression is Prism's
//!   `ParenthesesNode`; a multi-statement def body is a `begin` too. A body
//!   with `rescue`/`ensure` is a `rescue`/`ensure` node (never a send).
//! * `csend` is not visited (no `on_csend`) and never matches `send`.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, DefNode, Node, UnlessNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/NonNilCheck";

const MSG_FOR_REDUNDANCY: &str = "Explicit non-nil checks are usually redundant.";

/// rubocop-ast's `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&NonNilCheck),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            IncludeSemanticChanges true, NilComparison comparison (enabled/disabled, with and \
            without IncludeSemanticChanges), repo autocorrect -a/-A; spec-corpus -A, cargo \
            test and clippy not yet run; reproduces the `unless a.nil?; b.nil?; end` quirk",
};

pub struct NonNilCheck;

struct Configured {
    semantic: bool,
    /// `!include_semantic_changes? && nil_comparison_style == 'comparison'`.
    disabled: bool,
}

impl super::NativeCop for NonNilCheck {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let semantic = cop_config
            .get("IncludeSemanticChanges")
            .is_some_and(|v| v.truthy());
        let comparison = config.for_cop("Style/NilComparison").is_some_and(|c| {
            c.get("Enabled").is_some_and(|v| v.truthy())
                && c.get("EnforcedStyle").and_then(|v| v.as_str()) == Some("comparison")
        });
        Ok(Box::new(Configured {
            semantic,
            disabled: !semantic && comparison,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.disabled {
            return vec![];
        }
        let mut v = Checker {
            src: &file.source.raw,
            semantic: self.semantic,
            ignored: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    semantic: bool,
    /// Ranges of the plain sends `on_def` ignored.
    ignored: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A Parser `send` (not `csend`, not wrapped in a `block`).
fn plain_send(call: &CallNode<'_>) -> bool {
    !call.is_safe_navigation() && super::util::literal_block(call).is_none()
}

/// `(send _ :nil?)`: a `nil?` send without arguments.
fn nil_check<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    (plain_send(&call) && call.name().as_slice() == b"nil?" && !super::util::has_parser_args(&call))
        .then_some(call)
}

/// `node.operator_keyword? || (send_type? && operator_method?) || ternary
/// || range/flip-flop || assignment?`.
fn operator_expression(node: &Node<'_>) -> bool {
    if let Some(call) = node.as_call_node() {
        return plain_send(&call) && OPERATOR_METHODS.contains(&call.name().as_slice());
    }
    if let Some(i) = node.as_if_node() {
        return i.if_keyword_loc().is_none();
    }
    matches!(
        node,
        Node::AndNode { .. }
            | Node::OrNode { .. }
            | Node::RangeNode { .. }
            | Node::FlipFlopNode { .. }
            | Node::LocalVariableWriteNode { .. }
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
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::MultiWriteNode { .. }
    )
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

impl Checker<'_> {
    /// A node's source as upstream's buffer has it (`\r\n` normalized).
    fn source(&self, node: &Node<'_>) -> Vec<u8> {
        let (b, e) = range(node);
        self.source_range(b, e)
    }

    fn source_range(&self, b: usize, e: usize) -> Vec<u8> {
        let raw = &self.src[b..e];
        let mut out = Vec::with_capacity(raw.len());
        for (i, &c) in raw.iter().enumerate() {
            if c == b'\r' && raw.get(i + 1) == Some(&b'\n') {
                continue;
            }
            out.push(c);
        }
        out
    }

    fn receiver_source_or_self(&self, call: &CallNode<'_>) -> Vec<u8> {
        call.receiver()
            .map_or_else(|| b"self".to_vec(), |r| self.source(&r))
    }

    fn add(&mut self, call: &CallNode<'_>, message: String, edits: Vec<Edit>) {
        let (begin, end) = super::util::send_range(call);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits,
            ..Default::default()
        });
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        // A call with a literal block still has its `send` visited; only
        // a plain send (its range is the whole call) can be the ignored one.
        if call.is_safe_navigation() || self.ignored.contains(&range(&call.as_node())) {
            return;
        }
        let (begin, end) = super::util::send_range(call);
        match call.name().as_slice() {
            b"!=" => {
                let Some(recv) = call.receiver() else {
                    return;
                };
                let Some(args) = call.arguments() else {
                    return;
                };
                let args = args.arguments();
                if args.len() != 1
                    || call
                        .block()
                        .is_some_and(|b| b.as_block_argument_node().is_some())
                    || args.iter().next().and_then(|a| a.as_nil_node()).is_none()
                {
                    return;
                }
                let recv_src = self.source(&recv);
                let replacement = if operator_expression(&recv) {
                    let mut s = b"!(".to_vec();
                    s.extend_from_slice(&recv_src);
                    s.extend_from_slice(b").nil?");
                    s
                } else {
                    let mut s = b"!".to_vec();
                    s.extend_from_slice(&recv_src);
                    s.extend_from_slice(b".nil?");
                    s
                };
                let (message, replacement) = if self.semantic {
                    (MSG_FOR_REDUNDANCY.to_string(), recv_src)
                } else {
                    let current = self.source_range(begin, end);
                    (
                        format!(
                            "Prefer `{}` over `{}`.",
                            String::from_utf8_lossy(&replacement),
                            String::from_utf8_lossy(&current)
                        ),
                        replacement,
                    )
                };
                let edits = vec![Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                }];
                self.add(call, message, edits);
            }
            b"!" if self.semantic => {
                if super::util::has_parser_args(call) {
                    return;
                }
                let Some(inner) = call.receiver().as_ref().and_then(nil_check) else {
                    return;
                };
                let replacement = self.receiver_source_or_self(&inner);
                let edits = vec![Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                }];
                self.add(call, MSG_FOR_REDUNDANCY.to_string(), edits);
            }
            _ => {}
        }
    }

    /// `unless_and_nil_check?` for the `nil?` sends whose Parser parent is
    /// this `unless`: its condition and each branch's sole statement.
    fn on_unless(&mut self, node: &UnlessNode<'_>) {
        if !self.semantic || nil_check(&node.predicate()).is_none() {
            return;
        }
        let kw = node.unless_keyword_loc();
        let mut candidates = vec![node.predicate()];
        for stmts in [
            node.statements(),
            node.else_clause().and_then(|e| e.statements()),
        ]
        .into_iter()
        .flatten()
        {
            let body = stmts.body();
            if body.len() == 1 {
                candidates.extend(body.iter());
            }
        }
        for cand in candidates {
            let Some(call) = nil_check(&cand) else {
                continue;
            };
            if self.ignored.contains(&range(&cand)) {
                continue;
            }
            let (begin, end) = range(&cand);
            let edits = vec![
                Edit {
                    begin: kw.start() as usize,
                    end: kw.end() as usize,
                    replacement: b"if".to_vec(),
                    replacement_json: None,
                },
                Edit {
                    begin,
                    end,
                    replacement: self.receiver_source_or_self(&call),
                    replacement_json: None,
                },
            ];
            self.add(&call, MSG_FOR_REDUNDANCY.to_string(), edits);
        }
    }

    /// `on_def`: ignore the body's last expression of a predicate method.
    fn on_def(&mut self, node: &DefNode<'_>) {
        if !node.name().as_slice().ends_with(b"?") {
            return;
        }
        let Some(body) = node.body() else {
            return;
        };
        let last = match body.as_statements_node() {
            Some(stmts) => {
                let list = stmts.body();
                let Some(last) = list.iter().last() else {
                    return;
                };
                if list.len() > 1 {
                    last
                } else if let Some(p) = last.as_parentheses_node() {
                    // Parser's `begin` for the parentheses: its last child.
                    let Some(b) = p.body() else {
                        return;
                    };
                    match b.as_statements_node() {
                        Some(s) => match s.body().iter().last() {
                            Some(n) => n,
                            None => return,
                        },
                        None => b,
                    }
                } else {
                    last
                }
            }
            None => body,
        };
        if let Some(call) = last.as_call_node()
            && plain_send(&call)
        {
            self.ignored.insert(range(&last));
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_unless(node);
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}
