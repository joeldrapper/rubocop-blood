//! `Lint/RegexpAsCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `match_current_line` node
//! that has a `conditional?` ancestor (`if`, `while`, `until`, `case`,
//! `case_match`) and is not inside one it already flagged
//! (`part_of_ignored_node?`). The correction replaces the node with
//! `<src> =~ $_`, or, when its parent is a `!` send, replaces that send with
//! `!(<src> =~ $_)`. Parser-vs-Prism mapping:
//!
//! * `match_current_line` is what Parser's `check_condition` makes of a
//!   `regexp` in condition position. Prism's MatchLastLineNode /
//!   InterpolatedMatchLastLineNode almost agree, but Prism also converts
//!   inside a `begin ... end` (kwbegin) and in a pattern guard
//!   (`in x if /re/`), where Parser does not. So the cop does not trust
//!   Prism's choice: it re-runs `check_condition` itself on Prism's tree,
//!   from the places Parser calls it (the predicate of an `if`/`unless`/
//!   ternary/`elsif`/modifier IfNode or UnlessNode that is not a guard, of
//!   any WhileNode/UntilNode, and the receiver of a prefix `!`/`not`
//!   CallNode, Parser's `not_op`), descending as Parser does: a
//!   ParenthesesNode with exactly one statement (Parser's one-child
//!   `begin`), AndNode/OrNode (both sides), FlipFlopNode (both ends). Any
//!   regexp node it reaches (MatchLastLine or RegularExpression, plain or
//!   interpolated) is a `match_current_line`.
//! * `conditional?` ancestors: IfNode/UnlessNode (not a pattern guard, which
//!   is Parser's `if_guard`/`unless_guard`), WhileNode/UntilNode without the
//!   `begin_modifier` flag (with it Parser makes `while_post`/`until_post`,
//!   which are not conditionals), CaseNode and CaseMatchNode.
//! * Parent `!` send: the regexp is the direct receiver of the prefix
//!   `!`/`not` CallNode (`not(/re/)` too; `!(/re/)` has a `begin` parent).
//!   `/re/.!` is a method call Parser never converts.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallNode, CaseMatchNode, CaseNode, IfNode, InNode, InterpolatedMatchLastLineNode,
    InterpolatedRegularExpressionNode, MatchLastLineNode, Node, RegularExpressionNode, UnlessNode,
    UntilNode, Visit, WhileNode,
};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/RegexpAsCondition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RegexpAsCondition),
    notes: "Verified: spec corpus, 5 repos (own + default config), edge files at Ruby 2.7 and 3.4 (CRLF, Shift_JIS, binary, UTF-8; offenses and -a/-A output), autocorrect a/A on rails/mastodon/discourse and A on specs. No config options.",
};

const MSG: &str =
    "Do not use regexp literal as a condition. The regexp literal matches `$_` implicitly.";

pub struct RegexpAsCondition;

pub struct Cfg;

impl super::NativeCop for RegexpAsCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            source: file.source,
            offenses: vec![],
            converted: HashMap::new(),
            conditionals: 0,
            guards: vec![],
            ignored: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s> {
    source: &'s crate::source::SourceFile,
    offenses: Vec<Offense>,
    /// Regexps Parser makes `match_current_line`, by range, with the range
    /// of their parent `!` send if they have one.
    converted: HashMap<(usize, usize), Option<(usize, usize)>>,
    /// `conditional?` ancestors of the current node.
    conditionals: usize,
    /// Start offsets of IfNode/UnlessNode pattern guards.
    guards: Vec<usize>,
    /// Ranges of flagged nodes (`ignore_node`).
    ignored: Vec<(usize, usize)>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn regexp(node: &Node<'_>) -> bool {
    node.as_match_last_line_node().is_some()
        || node.as_interpolated_match_last_line_node().is_some()
        || node.as_regular_expression_node().is_some()
        || node.as_interpolated_regular_expression_node().is_some()
}

impl Walker<'_> {
    /// Parser's `check_condition`, recording the regexps it converts.
    fn check_condition(&mut self, cond: &Node<'_>, not_send: Option<(usize, usize)>) {
        if regexp(cond) {
            self.converted.insert(range(cond), not_send);
        } else if let Some(p) = cond.as_parentheses_node() {
            if let Some(body) = p.body() {
                match body.as_statements_node() {
                    Some(s) => {
                        let body = s.body();
                        if body.len() == 1 {
                            self.check_condition(&body.iter().next().unwrap(), None);
                        }
                    }
                    None => self.check_condition(&body, None),
                }
            }
        } else if let Some(a) = cond.as_and_node() {
            self.check_condition(&a.left(), None);
            self.check_condition(&a.right(), None);
        } else if let Some(o) = cond.as_or_node() {
            self.check_condition(&o.left(), None);
            self.check_condition(&o.right(), None);
        } else if let Some(f) = cond.as_flip_flop_node() {
            if let Some(l) = f.left() {
                self.check_condition(&l, None);
            }
            if let Some(r) = f.right() {
                self.check_condition(&r, None);
            }
        }
    }

    fn on_regexp(&mut self, node: &Node<'_>) {
        let r = range(node);
        let Some(&not_send) = self.converted.get(&r) else {
            return;
        };
        if self.conditionals == 0 {
            return;
        }
        if self.ignored.iter().any(|&(b, e)| b <= r.0 && e >= r.1) {
            return;
        }
        // `node.source` as Parser's buffer holds it (transcoded, binary
        // kept, CRLF as LF), like the unchanged parts of the file.
        let mut src = Vec::new();
        self.source.buffer_bytes(r.0, r.1, &mut src);
        let (begin, end, replacement) = match not_send {
            Some((b, e)) => {
                let mut out = b"!(".to_vec();
                out.extend_from_slice(&src);
                out.extend_from_slice(b" =~ $_)");
                (b, e, out)
            }
            None => {
                src.extend_from_slice(b" =~ $_");
                (r.0, r.1, src)
            }
        };
        let edit = Edit {
            begin,
            end,
            replacement,
            replacement_json: None,
        };
        if !self.offenses.iter().any(|o| o.begin == r.0 && o.end == r.1) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                r.0,
                r.1,
                Some(vec![edit]),
            ));
        }
        self.ignored.push(r);
    }

    fn is_guard(&self, node: &Node<'_>) -> bool {
        self.guards.contains(&(node.location().start() as usize))
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        let pattern = node.pattern();
        if pattern.as_if_node().is_some() || pattern.as_unless_node().is_some() {
            self.guards.push(pattern.location().start() as usize);
        }
        ruby_prism::visit_in_node(self, node);
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        if self.is_guard(&node.as_node()) {
            ruby_prism::visit_if_node(self, node);
            return;
        }
        self.check_condition(&node.predicate(), None);
        self.conditionals += 1;
        ruby_prism::visit_if_node(self, node);
        self.conditionals -= 1;
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        if self.is_guard(&node.as_node()) {
            ruby_prism::visit_unless_node(self, node);
            return;
        }
        self.check_condition(&node.predicate(), None);
        self.conditionals += 1;
        ruby_prism::visit_unless_node(self, node);
        self.conditionals -= 1;
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        self.check_condition(&node.predicate(), None);
        let cond = usize::from(!node.is_begin_modifier());
        self.conditionals += cond;
        ruby_prism::visit_while_node(self, node);
        self.conditionals -= cond;
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        self.check_condition(&node.predicate(), None);
        let cond = usize::from(!node.is_begin_modifier());
        self.conditionals += cond;
        ruby_prism::visit_until_node(self, node);
        self.conditionals -= cond;
    }

    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        self.conditionals += 1;
        ruby_prism::visit_case_node(self, node);
        self.conditionals -= 1;
    }

    fn visit_case_match_node(&mut self, node: &CaseMatchNode<'pr>) {
        self.conditionals += 1;
        ruby_prism::visit_case_match_node(self, node);
        self.conditionals -= 1;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // Parser's `not_op`: a prefix `!x` or `not x` (no dot, the selector
        // before the receiver).
        if node.name().as_slice() == b"!"
            && node.call_operator_loc().is_none()
            && let (Some(recv), Some(msg)) = (node.receiver(), node.message_loc())
            && msg.start() < recv.location().start()
        {
            let send = range(&node.as_node());
            let direct = regexp(&recv).then_some(send);
            self.check_condition(&recv, direct);
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_match_last_line_node(&mut self, node: &MatchLastLineNode<'pr>) {
        self.on_regexp(&node.as_node());
        ruby_prism::visit_match_last_line_node(self, node);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.on_regexp(&node.as_node());
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }

    fn visit_regular_expression_node(&mut self, node: &RegularExpressionNode<'pr>) {
        self.on_regexp(&node.as_node());
        ruby_prism::visit_regular_expression_node(self, node);
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.on_regexp(&node.as_node());
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }
}
