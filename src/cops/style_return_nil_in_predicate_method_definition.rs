//! `Style/ReturnNilInPredicateMethodDefinition`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), `on_def`/`on_defs` on the Parser gem's AST, for
//! a method whose name ends with `?` and is neither in `AllowedMethods` nor
//! matched by `AllowedPatterns`, with a body:
//!
//! * every `return`/`return nil` among the body's *descendants* (the body
//!   itself excluded: `def foo?; return; end`, whose body is the `return`,
//!   has no offense; nested `def`s, blocks and lambdas are searched too) is
//!   replaced with `return false`, or `(return false)` when its Parser parent
//!   is a `&&`/`||` (not `and`/`or`) or a ternary. `return(nil)` is
//!   `(return (begin (nil)))` and does not match.
//! * the implicit return values: the body, or the last child of a Parser
//!   `begin` body (several statements, or parentheses; not `kwbegin`,
//!   `rescue` or `ensure`), if it is a `nil` (replaced with `false`) or an
//!   `if`/`unless`/ternary/modifier, whose branches are handled the same way
//!   recursively.
//!
//! In Prism a Parser `begin` is a `StatementsNode` slot with several
//! statements or a `ParenthesesNode`; a slot with one statement is that
//! statement.

use super::mixins::allowed_methods::AllowedMethods;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/ReturnNilInPredicateMethodDefinition";
pub const COP: super::Cop = super::Cop {
    native: Some(&ReturnNilInPredicateMethodDefinition),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus (AllowedMethods, AllowedPatterns), 13 corpus dirs, real-world and spec difftests, AllowedMethods/AllowedPatterns/deprecated IgnoredMethods/ExcludedMethods/IgnoredPatterns (string, regexp, symbol, scalar, nil entries)/SafeAutoCorrect variants on the default repos and edge cases (return in &&/and/ternary/args/blocks/numblock/itblock/lambdas/nested defs, return(nil), rescue/ensure/kwbegin bodies, elsif/unless/ternary/parenthesised branches, endless defs, heredocs, CRLF, Latin-1/Shift_JIS names vs allow lists, Ruby 2.7/3.4); non-string/invalid patterns go to the bridge",
};

const MSG: &str = "Return `false` instead of `nil` in predicate methods.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct ReturnNilInPredicateMethodDefinition;

impl super::NativeCop for ReturnNilInPredicateMethodDefinition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            allowed: AllowedMethods::from_config(cop_config)?,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    allowed: AllowedMethods,
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            source: file.source,
            allowed: &self.allowed,
            safe: self.safe,
            seen: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    source: &'a crate::source::SourceFile,
    allowed: &'a AllowedMethods,
    safe: bool,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A Parser node as `last_node_of_type` sees it.
enum View<'pr> {
    /// A node that is not a Parser `begin`.
    Single(Node<'pr>),
    /// A Parser `begin`, with its last child.
    Begin(Option<Node<'pr>>),
}

fn view_node<'pr>(node: Node<'pr>) -> View<'pr> {
    match node.as_parentheses_node() {
        Some(p) => View::Begin(match p.body() {
            None => None,
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().last(),
                None => Some(b),
            },
        }),
        None => View::Single(node),
    }
}

/// The Parser node of a statements slot (`nil` when empty).
fn view_slot<'pr>(stmts: Option<StatementsNode<'pr>>) -> Option<View<'pr>> {
    let stmts = stmts?;
    let body = stmts.body();
    match body.len() {
        0 => None,
        1 => Some(view_node(body.iter().next().unwrap())),
        _ => Some(View::Begin(body.iter().last())),
    }
}

fn is_if(n: &Node<'_>) -> bool {
    n.as_if_node().is_some() || n.as_unless_node().is_some()
}

impl Walker<'_> {
    fn add(&mut self, begin: usize, end: usize, replacement: &str) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: replacement.as_bytes().to_vec(),
                replacement_json: None,
            }],
            correction_safe: self.safe,
            ..Default::default()
        });
    }

    /// `handle_implicit_return_values`: `last_node_of_type(node, :if)` and
    /// `last_node_of_type(node, :nil)` are both the node itself, or the last
    /// child of a Parser `begin`.
    fn implicit(&mut self, view: Option<View<'_>>) {
        let n = match view {
            Some(View::Single(n) | View::Begin(Some(n))) => n,
            _ => return,
        };
        if is_if(&n) {
            self.handle_if(&n);
        } else if n.as_nil_node().is_some() {
            let l = n.location();
            self.add(l.start() as usize, l.end() as usize, "false");
        }
    }

    /// `handle_if`: both branches (`unless` swaps them; both are handled).
    fn handle_if(&mut self, n: &Node<'_>) {
        if let Some(i) = n.as_if_node() {
            self.implicit(view_slot(i.statements()));
            match i.subsequent() {
                None => {}
                Some(s) => match s.as_else_node() {
                    Some(e) => self.implicit(view_slot(e.statements())),
                    None => self.implicit(Some(View::Single(s))),
                },
            }
        } else if let Some(u) = n.as_unless_node() {
            self.implicit(view_slot(u.statements()));
            if let Some(e) = u.else_clause() {
                self.implicit(view_slot(e.statements()));
            }
        }
    }

    fn on_def(&mut self, node: &ruby_prism::DefNode<'_>) {
        // Parser's buffer is UTF-8: a name in a Latin-1/Shift_JIS file is
        // compared with `AllowedMethods`/`AllowedPatterns` re-encoded.
        let name = self.source.decode_bytes(node.name().as_slice());
        if !name.ends_with('?') || self.allowed.allowed(&name) {
            return;
        }
        let Some(body) = node.body() else { return };
        // The Parser body: a single statement is the body itself, which
        // `each_descendant` skips.
        let single = match body.as_statements_node() {
            Some(s) if s.body().len() == 1 => s.body().iter().next(),
            Some(_) => None,
            None => node.body(),
        };
        let excluded = single
            .filter(|n| n.as_return_node().is_some())
            .map(|n| n.location().start() as usize);
        let mut rs = Returns {
            excluded,
            parens: HashSet::new(),
            found: vec![],
        };
        rs.visit(&body);
        for (b, e, parens) in rs.found {
            self.add(
                b,
                e,
                if parens {
                    "(return false)"
                } else {
                    "return false"
                },
            );
        }
        let view = match body.as_statements_node() {
            Some(s) => view_slot(Some(s)),
            // An implicit `begin` with `rescue`/`ensure`: Parser `rescue` or
            // `ensure`, no implicit return values.
            None if body.as_begin_node().is_some() => None,
            None => Some(view_node(body)),
        };
        self.implicit(view);
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}

/// Collects the `return_nil?` descendants of a body.
struct Returns {
    excluded: Option<usize>,
    /// Starts of returns whose Parser parent is `&&`/`||` or a ternary.
    parens: HashSet<usize>,
    found: Vec<(usize, usize, bool)>,
}

impl Returns {
    fn mark(&mut self, n: Option<Node<'_>>) {
        if let Some(n) = n
            && n.as_return_node().is_some()
        {
            self.parens.insert(n.location().start() as usize);
        }
    }

    fn mark_single(&mut self, s: Option<StatementsNode<'_>>) {
        if let Some(s) = s
            && s.body().len() == 1
        {
            self.mark(s.body().iter().next());
        }
    }
}

impl<'pr> Visit<'pr> for Returns {
    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'pr>) {
        if node.operator_loc().as_slice() == b"&&" {
            self.mark(Some(node.left()));
            self.mark(Some(node.right()));
        }
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'pr>) {
        if node.operator_loc().as_slice() == b"||" {
            self.mark(Some(node.left()));
            self.mark(Some(node.right()));
        }
        ruby_prism::visit_or_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        if node.if_keyword_loc().is_none() {
            self.mark(Some(node.predicate()));
            self.mark_single(node.statements());
            if let Some(e) = node.subsequent().and_then(|s| s.as_else_node()) {
                self.mark_single(e.statements());
            }
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_return_node(&mut self, node: &ruby_prism::ReturnNode<'pr>) {
        let l = node.location();
        let start = l.start() as usize;
        if self.excluded != Some(start) {
            let nil = match node.arguments() {
                None => true,
                Some(a) => {
                    let args = a.arguments();
                    args.len() == 1 && args.iter().next().unwrap().as_nil_node().is_some()
                }
            };
            if nil {
                let parens = self.parens.contains(&start);
                self.found.push((start, l.end() as usize, parens));
            }
        }
        ruby_prism::visit_return_node(self, node);
    }
}
