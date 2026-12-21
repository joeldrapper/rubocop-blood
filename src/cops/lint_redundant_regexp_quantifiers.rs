//! `Lint/RedundantRegexpQuantifiers`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) skips a regexp with `#{}` (`interpolation?`:
//! a `begin` child; `#@var` is not one) and walks `node.parsed_tree`
//! (regexp_parser 2.13.4, see `Ext::RegexpNode`): for each expression, in
//! pre-order and not yet `seen`, that is a passive group (`(?:...)`, or the
//! implicit one chained quantifiers make) with exactly one child that is not
//! free space and a greedy `?`/`*`/`+` (or `{0,1}`, `{0,}`, `{1,}`)
//! quantifier, it walks the group's descendants in pre-order, marking each
//! `seen`, stopping at the first that is neither such a group, a character
//! set nor terminal, and reports each one with such a quantifier from its
//! quantifier to the group's. The correction removes the outer quantifier
//! and replaces the inner one with the merged quantifier.
//!
//! The tree, its quantifier positions (`loc.quantifier`: `loc.begin.end_pos
//! + q.ts`, the quantifier text's length long) and the regexp text with
//! Parser's `str` splitting and `#@var` offsets come from
//! [`super::style_redundant_regexp_escape::regexp_tree`] and its
//! `regexp_source`.

use super::nodes::Kind as NodeKind;
use super::style_redundant_regexp_escape::regexp_source::{Buffer, Regexp};
use super::style_redundant_regexp_escape::regexp_tree::{GroupKind, Kind, Mode, Tree};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/RedundantRegexpQuantifiers";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantRegexpQuantifiers),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, real-world corpus (src/default), Severity/AutoCorrect \
            variant, edge files (CRLF, BOM, binary/EUC-JP, x mode, #@var, chained \
            quantifiers); native autocorrect (-a/-A 0 diffs). Tree from \
            style_redundant_regexp_escape::regexp_tree.",
};

pub struct RedundantRegexpQuantifiers;

impl super::NativeCop for RedundantRegexpQuantifiers {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        let ids = nodes.ids_of_any(&[
            NodeKind::RegularExpressionNode,
            NodeKind::MatchLastLineNode,
            NodeKind::InterpolatedRegularExpressionNode,
            NodeKind::InterpolatedMatchLastLineNode,
        ]);
        if ids.is_empty() {
            return vec![];
        }
        let buf = Buffer::new(file.source);
        let mut v = Walker {
            buf: &buf,
            raw_len: file.source.raw.len(),
            offenses: vec![],
            seen: HashSet::new(),
        };
        for id in ids {
            v.on_regexp(nodes.node(id));
        }
        v.offenses
    }
}

struct Walker<'b, 's> {
    buf: &'b Buffer<'s>,
    raw_len: usize,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

/// `redundant_group?`: a passive group with exactly one child that is not
/// free space.
fn redundant_group(tree: &Tree, id: usize) -> bool {
    let e = &tree.exprs[id];
    e.kind == Kind::Group(GroupKind::Passive)
        && e.children
            .iter()
            .filter(|&&c| !matches!(tree.exprs[c].kind, Kind::WhiteSpace | Kind::Comment))
            .count()
            == 1
}

/// `redundantly_quantifiable?`.
fn redundantly_quantifiable(tree: &Tree, id: usize) -> bool {
    let k = tree.exprs[id].kind;
    redundant_group(tree, id) || k == Kind::Set || k.terminal()
}

/// `mergeable_quantifier`.
fn mergeable_quantifier(tree: &Tree, id: usize) -> Option<&'static str> {
    let q = tree.exprs[id].quantifier.as_ref()?;
    if q.mode != Mode::Greedy {
        return None;
    }
    match (q.min, q.max) {
        (0, -1) => Some("*"),
        (0, 1) => Some("?"),
        (1, -1) => Some("+"),
        _ => None,
    }
}

/// Descendants in pre-order (`expr.each_expression`).
fn descendants(tree: &Tree, id: usize) -> Vec<usize> {
    let mut out = vec![];
    let mut stack: Vec<usize> = tree.exprs[id].children.iter().rev().copied().collect();
    while let Some(i) = stack.pop() {
        out.push(i);
        stack.extend(tree.exprs[i].children.iter().rev());
    }
    out
}

impl Walker<'_, '_> {
    fn check(&mut self, re: &Regexp) {
        let Some(tree) = re.parse() else {
            return;
        };
        let mut seen = HashSet::new();
        for expr in tree.each_expression() {
            if seen.contains(&expr) || !redundant_group(&tree, expr) {
                continue;
            }
            let Some(outer) = mergeable_quantifier(&tree, expr) else {
                continue;
            };
            for sub in descendants(&tree, expr) {
                seen.insert(sub);
                if !redundantly_quantifiable(&tree, sub) {
                    break;
                }
                if let Some(inner) = mergeable_quantifier(&tree, sub) {
                    let replacement = if inner == outer { inner } else { "*" };
                    self.add(re, &tree, expr, sub, replacement);
                }
            }
        }
    }

    fn add(&mut self, re: &Regexp, tree: &Tree, group: usize, child: usize, replacement: &str) {
        let (Some(gq), Some(cq)) = (&tree.exprs[group].quantifier, &tree.exprs[child].quantifier)
        else {
            return;
        };
        let range = |ts: usize, len: usize| re.char_range(self.buf, ts, len);
        let (Some(c), Some(g)) = (range(cq.ts, cq.text.len()), range(gq.ts, gq.text.len())) else {
            return;
        };
        let (begin, end) = (c.0, g.1);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let mut corrector = Corrector::new(self.raw_len);
        let ok = corrector.replace(g.0, g.1, "").is_ok()
            && corrector.replace(c.0, c.1, replacement).is_ok();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message: format!(
                "Replace redundant quantifiers `{}` and `{}` with a single `{}`.",
                cq.text, gq.text, replacement
            ),
            begin,
            end,
            correctable: true,
            corrector: ok.then_some(corrector),
            ..Default::default()
        });
    }
}

/// `interpolation?`: a `#{}` part (a `begin` child).
fn interpolation<'pr>(mut parts: impl Iterator<Item = ruby_prism::Node<'pr>>) -> bool {
    parts.any(|p| p.as_embedded_statements_node().is_some())
}

impl Walker<'_, '_> {
    /// `on_regexp` for each regexp kind.
    fn on_regexp(&mut self, node: &ruby_prism::Node<'_>) {
        if let Some(node) = node.as_regular_expression_node() {
            let re = Regexp::literal(
                self.buf,
                &node.opening_loc(),
                &node.content_loc(),
                &node.closing_loc(),
            );
            self.check(&re);
        } else if let Some(node) = node.as_match_last_line_node() {
            let re = Regexp::literal(
                self.buf,
                &node.opening_loc(),
                &node.content_loc(),
                &node.closing_loc(),
            );
            self.check(&re);
        } else if let Some(node) = node.as_interpolated_regular_expression_node() {
            if !interpolation(node.parts().iter()) {
                let re = Regexp::interpolated(
                    self.buf,
                    &node.opening_loc(),
                    node.parts().iter(),
                    &node.closing_loc(),
                );
                self.check(&re);
            }
        } else if let Some(node) = node.as_interpolated_match_last_line_node()
            && !interpolation(node.parts().iter())
        {
            let re = Regexp::interpolated(
                self.buf,
                &node.opening_loc(),
                node.parts().iter(),
                &node.closing_loc(),
            );
            self.check(&re);
        }
    }
}
