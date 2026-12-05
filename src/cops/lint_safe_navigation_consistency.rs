//! `Lint/SafeNavigationConsistency`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_and`/`on_or` for every `and`/`or`
//! node, collects its operands (descending only through nested `and`/`or`
//! sides; a parenthesized side is a `begin` and dropped), groups the `send`/
//! `csend` operands by their receiver's *source text* (not a structural
//! comparison; `""` for receiverless calls, a group that never has a
//! `csend` and so never reports) and reports the operands whose dot
//! disagrees with the group's first safe navigation. Parser-vs-Prism mapping:
//!
//! * `and`/`or` = AndNode/OrNode (`&&`/`and`, `||`/`or`); their direct
//!   children are Parser's `lhs`/`rhs`.
//! * `send`/`csend` = a CallNode without a literal block (one with a
//!   BlockNode is a Parser `block`, not an operand); `csend` = `&.`.
//!   Prism's MatchWriteNode (`/(?<x>)/ =~ y`) is Parser's
//!   `match_with_lvasgn`, not a call.
//! * An operand's Parser parent is always the `and`/`or` holding it, so
//!   `operand_in_and?`/`operand_in_or?` are that node's type and
//!   `receiver_name_as_key`'s `call_type?` parent branch is dead.
//! * `logical_path`/`guaranteed_by?` walk the and/or chain from the guard up
//!   to its lowest common and/or ancestor with the operand, kept here as
//!   each operand's chain of (node, type, side) from the root.
//! * Offenses of an inner `and`/`or` at a range an enclosing one already
//!   reported are dropped (`current_offense_locations`): roots are visited
//!   outermost first, as the Commissioner does.
//! * `nil_methods` is shared with `Lint/SafeNavigationChain`
//!   (`util::nil_methods`).

use super::util::{literal_block, nil_methods, offense, operator_method};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/SafeNavigationConsistency";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SafeNavigationConsistency),
    notes: "0 diffs: spec corpus, 5 repos src+default, AllowedMethods/IgnoredMethods/ExcludedMethods \
            (incl. regexp) variants, -a/-A difftests; nil.methods hardcoded as in \
            Lint/SafeNavigationChain; unknown `require`s go to the bridge",
};

const USE_DOT_MSG: &str = "Use `.` instead of unnecessary `&.`.";
const USE_SAFE_NAVIGATION_MSG: &str = "Use `&.` for consistency with safe navigation.";

pub struct SafeNavigationConsistency;

pub struct Cfg {
    nil_methods: HashSet<Vec<u8>>,
}

impl super::NativeCop for SafeNavigationConsistency {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let nil_methods = nil_methods(cop_config, config)?;
        Ok(Box::new(Cfg { nil_methods }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            cfg: self,
            offenses: vec![],
            seen: HashSet::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// One `and`/`or` on an operand's path from the root: its range (identity),
/// whether it is an `and`, and whether the path continues on its `lhs`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Step {
    id: (u32, u32),
    and: bool,
    lhs: bool,
}

struct Operand<'pr> {
    call: CallNode<'pr>,
    chain: Vec<Step>,
}

impl Operand<'_> {
    fn csend(&self) -> bool {
        self.call.is_safe_navigation()
    }

    fn in_and(&self) -> bool {
        self.chain.last().is_some_and(|s| s.and)
    }

    fn dot(&self) -> Option<ruby_prism::Location<'_>> {
        self.call.call_operator_loc()
    }

    fn operator_method(&self) -> bool {
        operator_method(self.call.name().as_slice())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Truth {
    Truthy,
    Falsey,
    Unknown,
}

struct Walker<'a> {
    src: &'a [u8],
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

/// `(and|or lhs rhs)` as (is_and, lhs, rhs).
fn logical<'pr>(node: &Node<'pr>) -> Option<(bool, Node<'pr>, Node<'pr>)> {
    if let Some(a) = node.as_and_node() {
        Some((true, a.left(), a.right()))
    } else {
        node.as_or_node().map(|o| (false, o.left(), o.right()))
    }
}

/// `collect_operands`/`operand_nodes`.
fn collect<'pr>(node: &Node<'pr>, chain: &mut Vec<Step>, out: &mut Vec<Operand<'pr>>) {
    let Some((and, lhs, rhs)) = logical(node) else {
        return;
    };
    let loc = node.location();
    let id = (loc.start(), loc.end());
    for (side, is_lhs) in [(lhs, true), (rhs, false)] {
        chain.push(Step {
            id,
            and,
            lhs: is_lhs,
        });
        if logical(&side).is_some() {
            collect(&side, chain, out);
        } else if let Some(call) = side.as_call_node()
            && literal_block(&call).is_none()
        {
            out.push(Operand {
                call,
                chain: chain.clone(),
            });
        }
        chain.pop();
    }
}

impl Walker<'_> {
    /// `receiver_name_as_key`: the receiver's source (Parser's buffer
    /// source, CRLF folded), or `""`.
    fn key<'pr>(&self, op: &Operand<'pr>) -> Vec<u8> {
        let Some(r) = op.call.receiver() else {
            return vec![];
        };
        let l = r.location();
        let text = &self.src[l.start() as usize..l.end() as usize];
        let mut out = Vec::with_capacity(text.len());
        for (i, &b) in text.iter().enumerate() {
            if !(b == b'\r' && text.get(i + 1) == Some(&b'\n')) {
                out.push(b);
            }
        }
        out
    }

    fn nilable<'pr>(&self, op: &Operand<'pr>) -> bool {
        op.csend() || self.cfg.nil_methods.contains(op.call.name().as_slice())
    }

    fn on_logical<'pr>(&mut self, node: &Node<'pr>) {
        let mut ops = vec![];
        collect(node, &mut vec![], &mut ops);
        let mut groups: Vec<(Vec<u8>, Vec<usize>)> = vec![];
        for (i, op) in ops.iter().enumerate() {
            let k = self.key(op);
            match groups.iter_mut().find(|(g, _)| *g == k) {
                Some((_, v)) => v.push(i),
                None => groups.push((k, vec![i])),
            }
        }
        for (_, group) in &groups {
            let group: Vec<&Operand<'pr>> = group.iter().map(|&i| &ops[i]).collect();
            let Some((dot_op, begin)) = self.find_consistent_parts(&group) else {
                continue;
            };
            for (i, op) in group.iter().enumerate().skip(begin) {
                if self.correction_needed(op, i, dot_op, &group) {
                    self.register_offense(op, dot_op);
                }
            }
        }
    }

    /// `find_consistent_parts`: the dot operator and where the rest begins.
    fn find_consistent_parts<'pr>(&self, group: &[&Operand<'pr>]) -> Option<(&'static str, usize)> {
        let first = |f: &dyn Fn(&Operand<'pr>) -> bool| group.iter().position(|o| f(o));
        let csend_in_and = first(&|o| o.in_and() && o.csend());
        let csend_in_or = first(&|o| !o.in_and() && o.csend());
        let send_in_and = first(&|o| o.in_and() && !self.nilable(o));
        let send_in_or = first(&|o| !o.in_and() && !self.nilable(o));

        if let (Some(a), Some(o)) = (csend_in_and, csend_in_or)
            && a < o
        {
            return None;
        }
        if let Some(ca) = csend_in_and {
            let i = send_in_and.map_or(ca, |s| s.min(ca));
            return Some((".", i + 1));
        }
        match (send_in_or, csend_in_or, send_in_and) {
            (Some(so), Some(co), _) => Some(if so < co {
                (".", so + 1)
            } else {
                ("&.", co + 1)
            }),
            (_, Some(co), Some(sa)) if sa < co => Some((".", co)),
            _ => None,
        }
    }

    fn correction_needed<'pr>(
        &self,
        op: &Operand<'pr>,
        idx: usize,
        dot_op: &str,
        group: &[&Operand<'pr>],
    ) -> bool {
        // `already_appropriate_call?`
        if op.csend() && dot_op == "&." {
            return false;
        }
        let dot = op.dot().is_some_and(|d| d.as_slice() == b".");
        if (dot || op.operator_method()) && dot_op == "." {
            return false;
        }
        dot_op == "&." || group[..idx].iter().any(|g| guaranteed_by(g, op))
    }

    fn register_offense<'pr>(&mut self, op: &Operand<'pr>, dot_op: &str) {
        let operator = op.operator_method();
        let range = if operator {
            let l = op.call.location();
            (l.start() as usize, l.end() as usize)
        } else {
            // Upstream's `add_offense(nil)` would raise; a receiver call
            // without an operator always has a dot.
            let Some(d) = op.dot() else { return };
            (d.start() as usize, d.end() as usize)
        };
        if !self.seen.insert(range) {
            return;
        }
        let message = if dot_op == "." {
            USE_DOT_MSG
        } else {
            USE_SAFE_NAVIGATION_MSG
        };
        let edits = (!operator).then(|| {
            vec![Edit {
                begin: range.0,
                end: range.1,
                replacement: dot_op.as_bytes().to_vec(),
                replacement_json: None,
            }]
        });
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message.to_string(),
            range.0,
            range.1,
            edits,
        ));
    }
}

/// `guaranteed_by?`: `guard` precedes `op` in the same root, so their
/// chains share a prefix ending at their lowest common `and`/`or`.
fn guaranteed_by(guard: &Operand<'_>, op: &Operand<'_>) -> bool {
    let common = guard
        .chain
        .iter()
        .zip(&op.chain)
        .take_while(|(a, b)| a.id == b.id)
        .count();
    let Some(lca) = common.checked_sub(1).map(|i| guard.chain[i]) else {
        return false;
    };
    let mut truth = if lca.and {
        Truth::Truthy
    } else {
        Truth::Falsey
    };
    // `path[0...-1].reverse_each`: from below the common node down to the
    // guard's parent (`child_truthiness`).
    for step in &guard.chain[common..] {
        let deciding = if step.and {
            Truth::Truthy
        } else {
            Truth::Falsey
        };
        if step.lhs {
            truth = if truth == deciding {
                deciding
            } else {
                Truth::Unknown
            };
        } else if truth == deciding {
            truth = deciding;
        } else {
            return false;
        }
    }
    !guard.csend() || truth == Truth::Truthy
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'pr>) {
        self.on_logical(&node.as_node());
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'pr>) {
        self.on_logical(&node.as_node());
        ruby_prism::visit_or_node(self, node);
    }
}
