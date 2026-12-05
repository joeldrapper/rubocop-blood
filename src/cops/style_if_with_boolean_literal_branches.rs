//! `Style/IfWithBooleanLiteralBranches`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(if #return_boolean_value? <true
//! false>)` on every `if`-type node (`if`, `unless`, ternaries, `elsif`)
//! whose Parser parent is not an `elsif`, and replaces the node with the
//! condition's source (prefixed with `!`, and parenthesized for `and`/`or`
//! and comparison conditions, when the truthy branch is `false`).
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `if` for `unless c; a; else; b; end` is `(if c b a)`; the
//!   pattern is unordered, but `if_branch` (which decides the `!`) is the
//!   `unless` body for `unless` nodes, i.e. Prism's `statements` for both.
//! * A branch is a direct child only when it holds exactly one statement
//!   (otherwise it is a `begin`); parentheses are Parser's `begin`
//!   (`ParenthesesNode`), whose `children.first` is the first statement.
//! * `assume_boolean_value?` wants a `send`: a call that is not `&.` and has
//!   no literal block (`&blk` is an argument in Parser).
//! * `multiple_elsif?`: the node's Parser parent is an `elsif`, i.e. the node
//!   is that `elsif`'s condition, the single statement of either branch, or
//!   its `subsequent` `elsif`.
//! * An `elsif` node's Parser range runs from the `elsif` keyword to the end
//!   of its else branch; the outer `end` belongs to the outer `if`.

use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, IfNode, Location, Node, StatementsNode, UnlessNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/IfWithBooleanLiteralBranches";

/// `RuboCop::AST::Node::COMPARISON_OPERATORS`.
const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

const MSG_FOR_ELSIF: &str =
    "Use `else` instead of redundant `elsif` with boolean literal branches.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IfWithBooleanLiteralBranches),
    notes: "0 diffs incl. -a/-A corrections: spec corpus, 5 repos src/default, rubocop spec suite (70 offenses), AllowedMethods variants (default, [], operators/predicates/`!`) on the default repos, -a/-A on the repos and the spec mini corpus, edge cases (elsif single/multiple/nested, unless, ternaries, `&.`, blocks/numblock/itblock/`&blk`, `!!`/`not not`, and/or/parens, heredoc conditions, comments, CRLF, ISO-8859-1, Shift_JIS); quirks kept: `(a; b)` checks only `a`, `&&` checks only its rhs, an `if` that is a direct child of an `elsif` is skipped",
};

pub struct IfWithBooleanLiteralBranches;

struct Configured {
    allowed: Vec<String>,
}

impl super::NativeCop for IfWithBooleanLiteralBranches {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allowed = super::mixins::allowed_methods::AllowedMethods::from_config(cop_config)?;
        Ok(Box::new(Configured {
            allowed: allowed.methods().to_vec(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            allowed: &self.allowed,
            elsif_children: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    allowed: &'a [String],
    /// Ranges of the `if`-type nodes whose Parser parent is an `elsif`.
    elsif_children: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// The single node of a branch, if the branch has exactly one.
fn single(stmts: Option<StatementsNode<'_>>) -> Option<Node<'_>> {
    let body = stmts?.body();
    if body.len() != 1 {
        return None;
    }
    body.iter().next()
}

fn boolean(node: &Option<Node<'_>>) -> Option<bool> {
    match node {
        Some(Node::TrueNode { .. }) => Some(true),
        Some(Node::FalseNode { .. }) => Some(false),
        _ => None,
    }
}

/// A call Parser makes a `send` of (not `csend`, not wrapped in a `block`).
fn send<'a>(node: &Node<'a>) -> Option<CallNode<'a>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() {
        return None;
    }
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_none()
    {
        return None;
    }
    Some(call)
}

/// Parser's argument count, a `&blk` included.
fn arg_count(call: &CallNode<'_>) -> usize {
    call.arguments().map_or(0, |a| a.arguments().len()) + usize::from(call.block().is_some())
}

fn is_comparison(call: &CallNode<'_>) -> bool {
    COMPARISON_OPERATORS.contains(&call.name().as_slice())
}

/// `(send (send _ :!) :!)`.
fn double_negative(call: &CallNode<'_>) -> bool {
    if call.name().as_slice() != b"!" || arg_count(call) != 0 {
        return false;
    }
    let Some(inner) = call.receiver().as_ref().and_then(send) else {
        return false;
    };
    inner.name().as_slice() == b"!" && arg_count(&inner) == 0
}

impl Checker<'_, '_> {
    fn allowed_method(&self, name: &[u8]) -> bool {
        self.allowed.iter().any(|m| m.as_bytes() == name)
    }

    fn return_boolean_value(&self, cond: Option<&Node<'_>>) -> bool {
        let Some(cond) = cond else {
            return false;
        };
        match cond {
            Node::ParenthesesNode { .. } => {
                let paren = cond.as_parentheses_node().unwrap();
                let first = paren.body().and_then(|b| match b.as_statements_node() {
                    Some(s) => s.body().iter().next(),
                    None => Some(b),
                });
                self.return_boolean_value(first.as_ref())
            }
            Node::OrNode { .. } => {
                let or = cond.as_or_node().unwrap();
                self.return_boolean_value(Some(&or.left()))
                    && self.return_boolean_value(Some(&or.right()))
            }
            Node::AndNode { .. } => {
                self.return_boolean_value(Some(&cond.as_and_node().unwrap().right()))
            }
            _ => self.assume_boolean_value(cond),
        }
    }

    fn assume_boolean_value(&self, cond: &Node<'_>) -> bool {
        let Some(call) = send(cond) else {
            return false;
        };
        let name = call.name();
        let name = name.as_slice();
        if self.allowed_method(name) {
            return false;
        }
        is_comparison(&call) || name.ends_with(b"?") || double_negative(&call)
    }

    /// `replacement_condition`.
    fn replacement(&self, cond: &Node<'_>, opposite: bool) -> String {
        let (b, e) = range(&cond.location());
        let source = self.file.source.text(b, e);
        if !opposite {
            return source.into_owned();
        }
        let require_parentheses = matches!(cond, Node::AndNode { .. } | Node::OrNode { .. })
            || send(cond).is_some_and(|c| is_comparison(&c));
        if require_parentheses {
            format!("!({source})")
        } else {
            format!("!{source}")
        }
    }

    /// Checks one `if`-type node. `if_branch` is Prism's `statements`
    /// (Parser's `if_branch` for both `if` and `unless`), `other` the else
    /// branch; `node_range` is the Parser node's range.
    #[allow(clippy::too_many_arguments)]
    fn check(
        &mut self,
        node_range: (usize, usize),
        cond: Node<'_>,
        if_branch: Option<Node<'_>>,
        other: Option<Node<'_>>,
        keyword: Option<Location<'_>>,
        unless: bool,
    ) {
        if self.elsif_children.contains(&node_range) {
            return;
        }
        let (Some(a), Some(b)) = (boolean(&if_branch), boolean(&other)) else {
            return;
        };
        if a == b || !self.return_boolean_value(Some(&cond)) {
            return;
        }
        let src = self.file.source;
        let elsif = keyword.as_ref().is_some_and(|k| k.as_slice() == b"elsif");
        let ((begin, end), message) = match &keyword {
            None => (
                (cond.location().end() as usize, node_range.1),
                "Remove redundant ternary operator with boolean literal branches.".to_string(),
            ),
            Some(k) => {
                let message = if elsif {
                    MSG_FOR_ELSIF.to_string()
                } else {
                    format!(
                        "Remove redundant `{}` with boolean literal branches.",
                        String::from_utf8_lossy(k.as_slice())
                    )
                };
                (range(k), message)
            }
        };
        // `opposite_condition?`.
        let opposite = if unless { a } else { !a };
        let replacement = self.replacement(&cond, opposite);
        let (nb, ne) = node_range;
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            ..Default::default()
        };
        if elsif {
            let branch = if_branch.expect("matched");
            let col = super::util::column(src, branch.location().start() as usize);
            let mut c = Corrector::new(src.raw.len());
            c.insert_before(nb, ne, "else\n").expect("fresh corrector");
            c.replace(nb, ne, format!("{}{replacement}", " ".repeat(col)))
                .expect("same range");
            offense.corrector = Some(c);
        } else {
            offense.edits = vec![Edit {
                begin: nb,
                end: ne,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }];
        }
        self.offenses.push(offense);
    }

    fn on_if(&mut self, node: &IfNode<'_>) {
        let keyword = node.if_keyword_loc();
        let else_node = node.subsequent().and_then(|s| s.as_else_node());
        let else_branch = else_node.as_ref().and_then(|e| single(e.statements()));
        let mut node_range = range(&node.location());
        let elsif = keyword.as_ref().is_some_and(|k| k.as_slice() == b"elsif");
        if elsif {
            // The Parser range ends with the else branch (or the body).
            if let Some(last) = &else_branch {
                node_range = (node_range.0, last.location().end() as usize);
            }
            self.mark_elsif_children(node);
        }
        self.check(
            node_range,
            node.predicate(),
            single(node.statements()),
            else_branch,
            keyword,
            false,
        );
    }

    /// Records the `if`-type nodes whose Parser parent is the `elsif` node.
    fn mark_elsif_children(&mut self, node: &IfNode<'_>) {
        let mut children = vec![Some(node.predicate()), single(node.statements())];
        match node.subsequent() {
            Some(Node::ElseNode { .. }) => {
                let e = node.subsequent().unwrap().as_else_node().unwrap();
                children.push(single(e.statements()));
            }
            other => children.push(other),
        }
        for child in children.into_iter().flatten() {
            match &child {
                Node::IfNode { .. } => {
                    let n = child.as_if_node().unwrap();
                    let mut r = range(&n.location());
                    if n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif")
                        && let Some(last) = n
                            .subsequent()
                            .and_then(|s| s.as_else_node())
                            .and_then(|e| single(e.statements()))
                    {
                        r.1 = last.location().end() as usize;
                    }
                    self.elsif_children.insert(r);
                }
                Node::UnlessNode { .. } => {
                    self.elsif_children.insert(range(&child.location()));
                }
                _ => {}
            }
        }
    }

    fn on_unless(&mut self, node: &UnlessNode<'_>) {
        let else_branch = node.else_clause().and_then(|e| single(e.statements()));
        self.check(
            range(&node.location()),
            node.predicate(),
            single(node.statements()),
            else_branch,
            Some(node.unless_keyword_loc()),
            true,
        );
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.on_if(node);
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_unless(node);
        ruby_prism::visit_unless_node(self, node);
    }
}
