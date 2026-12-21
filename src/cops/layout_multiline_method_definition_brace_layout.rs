//! `Layout/MultilineMethodDefinitionBraceLayout` (rubocop 1.92.3), on Prism's AST.
//!
//! Upstream's `on_def`/`on_defs` call
//! `MultilineLiteralBraceLayout#check_brace_layout(node.arguments)`, ported in
//! [`super::mixins::multiline_literal_brace_layout`]. Parser's `args` node of a
//! `def`/`defs` (endless ones included) is Prism's `DefNode` parameter list:
//! its `loc.begin`/`loc.end` are the `lparen_loc`/`rparen_loc` (absent for
//! `def foo a, b`, which is ignored as implicit), its source range spans the
//! parentheses, and its children are the parameters in source order (Prism's
//! `ParametersNode` groups them by kind): `arg`, `optarg` (`a = 1`), `restarg`
//! (`*a`, `*`), `kwarg` (`a:`), `kwoptarg`, `kwrestarg` (`**a`, `**`),
//! `kwnilarg` (`**nil`), `blockarg` (`&b`, `&`), `forward_arg` (`...`) and
//! `mlhs` (`(a, b)`), whose Prism ranges are Parser's.
//!
//! An `args` node is never a receiver or an argument, and has no
//! `first_argument`, so `chained`/`argument`/`heredoc_argument_method_chain`
//! are unset. The corrector's `same_kind_as_node?` descendants are the other
//! `args` nodes inside the parameter list (in default values): only those
//! with a `)` can matter (`closing_bracket_on_own_line?`), i.e. a nested
//! `def` or a lambda's `->(...)` (whose block-local `; x` variables are
//! `shadowarg` children). They are collected in pre-order, so a parameter
//! list's nested lists follow it; a method body is visited after its list's
//! subtree is closed.

use super::mixins::multiline_literal_brace_layout::{
    BraceLayout, Element, Literal, Messages, Style,
};
use super::nodes::{Id, Kind, NodeIndex};
use crate::offense::Offense;
use ruby_prism::{Location, Node, ParametersNode};
use std::ops::Range;

pub const COP_NAME: &str = "Layout/MultilineMethodDefinitionBraceLayout";

/// The cop's `*_MESSAGE` constants.
const MESSAGES: Messages = Messages {
    same_line: "Closing method definition brace must be on the same line as the last parameter when opening brace is on the same line as the first parameter.",
    new_line: "Closing method definition brace must be on the line after the last parameter when opening brace is on a separate line from the first parameter.",
    always_new_line: "Closing method definition brace must be on the line after the last parameter.",
    always_same_line: "Closing method definition brace must be on the same line as the last parameter.",
};

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineMethodDefinitionBraceLayout),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (11 offenses), 5 repos default, 3 styles + Lint/HeredocMethodCallPosition on 2 repos (up to 429 offenses), edge cases (all param kinds, defs, endless, nested lambdas/defs, heredocs, comments, CRLF, BOM, tabs, multibyte)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineMethodDefinitionBraceLayout;

struct Settings {
    style: Style,
    /// `config.cop_enabled?('Lint/HeredocMethodCallPosition')`.
    heredoc_method_call_position: bool,
}

impl super::NativeCop for MultilineMethodDefinitionBraceLayout {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Settings {
            style: Style::from_config(cop_config)?,
            heredoc_method_call_position: config
                .cop_enabled_in_config("Lint/HeredocMethodCallPosition"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let c = Collector::collect(file.nodes());
        let layout = BraceLayout::new(
            file,
            COP_NAME,
            self.style,
            &MESSAGES,
            self.heredoc_method_call_position,
        );
        // on_def / on_defs: check_brace_layout(node.arguments)
        (0..c.lists.len())
            .filter(|&i| c.is_def[i])
            .filter_map(|i| {
                let nested = &c.lists[i + 1..c.subtree_end[i]];
                layout.check_brace_layout(&c.lists[i], nested)
            })
            .collect()
    }
}

/// Every parenthesized `args` node of a `def`/`defs` or lambda, in pre-order.
#[derive(Default)]
struct Collector<'pr> {
    lists: Vec<Literal<'pr>>,
    /// Whether the list is a method definition's (the ones checked).
    is_def: Vec<bool>,
    /// For each list, the index after its last nested list.
    subtree_end: Vec<usize>,
}

fn loc_range(l: Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// The Parser children of an `args` node: the parameters (and a lambda's
/// block-local variables) in source order, with their Prism nodes.
fn children<'pr>(
    params: Option<ParametersNode<'pr>>,
    locals: impl Iterator<Item = Node<'pr>>,
) -> Vec<Element<'pr>> {
    let mut nodes: Vec<Node<'pr>> = vec![];
    if let Some(p) = params {
        nodes.extend(p.requireds().iter());
        nodes.extend(p.optionals().iter());
        nodes.extend(p.rest());
        nodes.extend(p.posts().iter());
        nodes.extend(p.keywords().iter());
        nodes.extend(p.keyword_rest());
        nodes.extend(p.block());
    }
    nodes.extend(locals);
    let mut elements: Vec<Element<'pr>> = nodes
        .into_iter()
        .map(|node| {
            let (begin, end) = loc_range(node.location());
            Element { begin, end, node }
        })
        .collect();
    elements.sort_by_key(|e| e.begin);
    elements
}

impl<'pr> Collector<'pr> {
    /// Every parenthesized `args` node, in the order the old walk recorded
    /// them: in pre-order, except that a `def`'s list comes after its
    /// receiver's subtree (which was visited first), with each list's
    /// nested lists (those inside its parameters, `each_descendant`)
    /// right after it.
    fn collect(nodes: &NodeIndex<'pr>) -> Self {
        // (sort key, id, list, is_def, the ids of the parameters' subtree)
        let mut found: Vec<(u64, Id, Literal<'pr>, bool, Range<Id>)> = vec![];
        for id in nodes.ids_of_any(&[Kind::DefNode, Kind::LambdaNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_def_node() {
                let (Some(open), Some(close)) = (node.lparen_loc(), node.rparen_loc()) else {
                    continue;
                };
                // The receiver, when there is one, is the first child; the
                // list was pushed once its subtree had been visited, before
                // anything at or after its end.
                let key = if node.receiver().is_some() {
                    2 * nodes.subtree(id + 1).end as u64
                } else {
                    2 * id as u64 + 1
                };
                let params = match node.parameters() {
                    Some(p) => {
                        let pid = Self::find(nodes, id, &p.as_node());
                        nodes.subtree(pid)
                    }
                    None => 0..0,
                };
                let kids = children(node.parameters(), std::iter::empty());
                found.push((key, id, Self::literal(open, close, kids), true, params));
            } else if let Some(node) = node.as_lambda_node() {
                let Some(bp) = node.parameters().and_then(|p| p.as_block_parameters_node()) else {
                    continue;
                };
                let (Some(open), Some(close)) = (bp.opening_loc(), bp.closing_loc()) else {
                    continue;
                };
                if open.as_slice() != b"(" {
                    continue;
                }
                let bid = Self::find(nodes, id, &bp.as_node());
                let kids = children(bp.parameters(), bp.locals().iter());
                found.push((
                    2 * id as u64 + 1,
                    id,
                    Self::literal(open, close, kids),
                    false,
                    nodes.subtree(bid),
                ));
            }
        }
        // Equal keys: `def`s whose receivers end together, the inner one
        // (a later id) pushed first.
        found.sort_by_key(|f| (f.0, std::cmp::Reverse(f.1)));
        let mut c = Collector::default();
        let ranges: Vec<Range<Id>> = found.iter().map(|f| f.4.clone()).collect();
        let ids: Vec<Id> = found.iter().map(|f| f.1).collect();
        for (i, (_, _, lit, is_def, _)) in found.into_iter().enumerate() {
            c.lists.push(lit);
            c.is_def.push(is_def);
            let r = &ranges[i];
            let mut end = i + 1;
            while end < ids.len() && r.contains(&ids[end]) {
                end += 1;
            }
            c.subtree_end.push(end);
        }
        c
    }

    /// The id of `child`, a direct child of `parent` in the index.
    fn find(nodes: &NodeIndex<'pr>, parent: Id, child: &Node<'_>) -> Id {
        let (start, end) = loc_range(child.location());
        let kind = super::nodes::kind(child);
        let mut id = parent + 1;
        while id < nodes.subtree(parent).end {
            let n = nodes.node(id);
            if nodes.kind(id) == kind && loc_range(n.location()) == (start, end) {
                return id;
            }
            id = nodes.subtree(id).end;
        }
        unreachable!("a child is in its parent's subtree")
    }

    fn literal(
        open: Location<'pr>,
        close: Location<'pr>,
        children: Vec<Element<'pr>>,
    ) -> Literal<'pr> {
        let open = loc_range(open);
        let close = loc_range(close);
        Literal {
            begin: open.0,
            end: close.1,
            open: Some(open),
            close: Some(close),
            children,
            descendants: vec![],
            chained: false,
            argument: false,
            heredoc_argument_method_chain: None,
        }
    }
}
