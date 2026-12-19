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

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, IfNode, InNode, Node, UnlessNode, UntilNode, WhileNode};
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
        let nodes = file.nodes();
        // Only regexps are flagged.
        if nodes.ids_of(Kind::MatchLastLineNode).is_empty()
            && nodes.ids_of(Kind::InterpolatedMatchLastLineNode).is_empty()
            && nodes.ids_of(Kind::RegularExpressionNode).is_empty()
            && nodes
                .ids_of(Kind::InterpolatedRegularExpressionNode)
                .is_empty()
        {
            return vec![];
        }
        // The old walk's `conditionals += n` around a node's children, undone
        // when the walk leaves it: (end of the node's subtree, n).
        let mut open: Vec<(u32, usize)> = vec![];
        for id in nodes.ids_of_any(&[
            Kind::InNode,
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::WhileNode,
            Kind::UntilNode,
            Kind::CaseNode,
            Kind::CaseMatchNode,
            Kind::CallNode,
            Kind::MatchLastLineNode,
            Kind::InterpolatedMatchLastLineNode,
            Kind::RegularExpressionNode,
            Kind::InterpolatedRegularExpressionNode,
        ]) {
            while let Some(&(end, n)) = open.last()
                && end <= id
            {
                w.conditionals -= n;
                open.pop();
            }
            let node = nodes.node(id);
            let n = match nodes.kind(id) {
                Kind::InNode => {
                    w.on_in(&node.as_in_node().unwrap());
                    0
                }
                Kind::IfNode => w.on_if(&node.as_if_node().unwrap()),
                Kind::UnlessNode => w.on_unless(&node.as_unless_node().unwrap()),
                Kind::WhileNode => w.on_while(&node.as_while_node().unwrap()),
                Kind::UntilNode => w.on_until(&node.as_until_node().unwrap()),
                Kind::CaseNode | Kind::CaseMatchNode => 1,
                Kind::CallNode => {
                    w.on_call(&node.as_call_node().unwrap());
                    0
                }
                _ => {
                    w.on_regexp(node);
                    0
                }
            };
            if n > 0 {
                w.conditionals += n;
                open.push((nodes.subtree(id).end, n));
            }
        }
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

impl Walker<'_> {
    fn on_in(&mut self, node: &InNode<'_>) {
        let pattern = node.pattern();
        if pattern.as_if_node().is_some() || pattern.as_unless_node().is_some() {
            self.guards.push(pattern.location().start() as usize);
        }
    }

    /// Checks an `if`; returns how much it adds to `conditionals` while its
    /// children are visited.
    fn on_if(&mut self, node: &IfNode<'_>) -> usize {
        if self.is_guard(&node.as_node()) {
            return 0;
        }
        self.check_condition(&node.predicate(), None);
        1
    }

    fn on_unless(&mut self, node: &UnlessNode<'_>) -> usize {
        if self.is_guard(&node.as_node()) {
            return 0;
        }
        self.check_condition(&node.predicate(), None);
        1
    }

    fn on_while(&mut self, node: &WhileNode<'_>) -> usize {
        self.check_condition(&node.predicate(), None);
        usize::from(!node.is_begin_modifier())
    }

    fn on_until(&mut self, node: &UntilNode<'_>) -> usize {
        self.check_condition(&node.predicate(), None);
        usize::from(!node.is_begin_modifier())
    }

    fn on_call(&mut self, node: &CallNode<'_>) {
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
    }
}
