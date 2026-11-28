//! `Style/RedundantConditional`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(if (send _ OP _) true false)` and its
//! inverse on every non-modifier `if` (ternaries, `unless` and `elsif`
//! included), and replaces the node with the condition's source (wrapped in
//! `!(...)` when inverted).
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `if` for `unless c; a; else; b; end` is `(if c b a)`: the
//!   branches are swapped, so `unless x == y; true; else; false; end` is
//!   the inverted form.
//! * The condition is a `send` (not `csend`, not a call with a literal
//!   block) with exactly one Parser argument (a `&blk` counts).
//! * An `elsif` node's Parser range runs from the `elsif` keyword to the end
//!   of its else branch (the `false`/`true` node here); the outer `end`
//!   belongs to the outer `if`. Its replacement is
//!   `"else\n#{indentation(node)}#{expression}"` (`Alignment#indentation`:
//!   the keyword's character column plus the configured indentation width),
//!   and the message gets that text after a newline.

use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, IfNode, Node, StatementsNode, UnlessNode, Visit};

pub const COP_NAME: &str = "Style/RedundantConditional";

/// `RuboCop::AST::Node::COMPARISON_OPERATORS`.
const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&RedundantConditional),
    notes: "zero diffs: spec corpus, real-world corpus (default and own config), \
            IndentationWidth variants, autocorrect -a/-A (rubocop spec suite: 53 offenses)",
};

pub struct RedundantConditional;

struct Configured {
    /// `configured_indentation_width`.
    width: usize,
}

impl super::NativeCop for RedundantConditional {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['IndentationWidth'] ||
        //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let width_value = [
            cop_config.get("IndentationWidth"),
            config
                .for_cop("Layout/IndentationWidth")
                .and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        let width = match width_value {
            None => 2,
            Some(Value::Int(i)) if *i >= 0 => *i as usize,
            Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
        };
        Ok(Box::new(Configured { width }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            width: self.width,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    width: usize,
    offenses: Vec<Offense>,
}

/// The single node of a branch, if the branch has exactly one.
fn single(stmts: Option<StatementsNode<'_>>) -> Option<Node<'_>> {
    let body = stmts?.body();
    if body.len() != 1 {
        return None;
    }
    body.iter().next()
}

/// `true` for a `true` node, `false` for a `false` node.
fn boolean(node: &Option<Node<'_>>) -> Option<bool> {
    match node {
        Some(Node::TrueNode { .. }) => Some(true),
        Some(Node::FalseNode { .. }) => Some(false),
        _ => None,
    }
}

/// `(send _ COMPARISON_OPERATOR _)`.
fn comparison(cond: &Node<'_>) -> bool {
    let Some(call) = cond.as_call_node() else {
        return false;
    };
    is_comparison_send(&call)
}

fn is_comparison_send(call: &CallNode<'_>) -> bool {
    if call.is_safe_navigation() || !COMPARISON_OPERATORS.contains(&call.name().as_slice()) {
        return false;
    }
    let mut args = call.arguments().map_or(0, |a| a.arguments().len());
    match call.block() {
        Some(b) if b.as_block_argument_node().is_some() => args += 1,
        Some(_) => return false,
        None => {}
    }
    args == 1
}

impl Checker<'_, '_> {
    /// `if_branch` and `else_branch` in Parser's sense; returns whether the
    /// node is inverted, or `None` when it is no offense.
    fn inverted(if_branch: Option<Node<'_>>, else_branch: Option<Node<'_>>) -> Option<bool> {
        match (boolean(&if_branch)?, boolean(&else_branch)?) {
            (true, false) => Some(false),
            (false, true) => Some(true),
            _ => None,
        }
    }

    fn add(
        &mut self,
        cond: &Node<'_>,
        inverted: bool,
        begin: usize,
        end: usize,
        elsif_keyword: Option<usize>,
    ) {
        let src = self.file.source;
        let loc = cond.location();
        let condition = src.text(loc.start() as usize, loc.end() as usize);
        let expression = if inverted {
            format!("!({condition})")
        } else {
            condition.into_owned()
        };
        let (replacement, msg) = match elsif_keyword {
            Some(kw) => {
                let col = super::util::column(src, kw);
                let r = format!("else\n{}{expression}", " ".repeat(col + self.width));
                let m = format!("\n{r}");
                (r, m)
            }
            None => (expression.clone(), expression),
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("This conditional expression can just be replaced by `{msg}`."),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    fn on_if(&mut self, node: &IfNode<'_>) {
        // `modifier_form?`: an `if` keyword with no `end` and no `then`, and
        // not an `elsif`; such a node has no else branch, so it never matches.
        let cond = node.predicate();
        if !comparison(&cond) {
            return;
        }
        let Some(else_node) = node.subsequent().and_then(|s| s.as_else_node()) else {
            return;
        };
        let else_branch = single(else_node.statements());
        let Some(inverted) = Self::inverted(single(node.statements()), else_branch) else {
            return;
        };
        let elsif = node
            .if_keyword_loc()
            .filter(|k| k.as_slice() == b"elsif")
            .map(|k| k.start() as usize);
        let loc = node.location();
        let (begin, end) = match elsif {
            // The else branch's single node ends the Parser range.
            Some(kw) => {
                let last = single(else_node.statements()).expect("matched");
                (kw, last.location().end() as usize)
            }
            None => (loc.start() as usize, loc.end() as usize),
        };
        self.add(&cond, inverted, begin, end, elsif);
    }

    fn on_unless(&mut self, node: &UnlessNode<'_>) {
        let cond = node.predicate();
        if !comparison(&cond) {
            return;
        }
        let Some(else_node) = node.else_clause() else {
            return;
        };
        // Parser's `(if cond else_body unless_body)`.
        let Some(inverted) =
            Self::inverted(single(else_node.statements()), single(node.statements()))
        else {
            return;
        };
        let loc = node.location();
        self.add(
            &cond,
            inverted,
            loc.start() as usize,
            loc.end() as usize,
            None,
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
