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
use crate::offense::Offense;
use ruby_prism::{DefNode, LambdaNode, Location, Node, ParametersNode, Visit};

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
        let mut c = Collector::default();
        c.visit(&file.parse.node());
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
    /// Records a parenthesized `args` node, visits its subtree (`each_descendant`)
    /// and closes it.
    fn list(
        &mut self,
        open: Location<'pr>,
        close: Location<'pr>,
        children: Vec<Element<'pr>>,
        is_def: bool,
        visit: impl FnOnce(&mut Self),
    ) {
        let open = loc_range(open);
        let close = loc_range(close);
        let i = self.lists.len();
        self.lists.push(Literal {
            begin: open.0,
            end: close.1,
            open: Some(open),
            close: Some(close),
            children,
            descendants: vec![],
            chained: false,
            argument: false,
            heredoc_argument_method_chain: None,
        });
        self.is_def.push(is_def);
        self.subtree_end.push(i + 1);
        visit(self);
        self.subtree_end[i] = self.lists.len();
    }
}

impl<'pr> Visit<'pr> for Collector<'pr> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        let (Some(open), Some(close)) = (node.lparen_loc(), node.rparen_loc()) else {
            ruby_prism::visit_def_node(self, node);
            return;
        };
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        let params = node.parameters();
        let kids = children(node.parameters(), std::iter::empty());
        self.list(open, close, kids, true, |c| {
            if let Some(p) = &params {
                c.visit_parameters_node(p);
            }
        });
        if let Some(b) = node.body() {
            self.visit(&b);
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let Some(bp) = node.parameters().and_then(|p| p.as_block_parameters_node()) else {
            ruby_prism::visit_lambda_node(self, node);
            return;
        };
        let (Some(open), Some(close)) = (bp.opening_loc(), bp.closing_loc()) else {
            ruby_prism::visit_lambda_node(self, node);
            return;
        };
        if open.as_slice() != b"(" {
            ruby_prism::visit_lambda_node(self, node);
            return;
        }
        let kids = children(bp.parameters(), bp.locals().iter());
        self.list(open, close, kids, false, |c| {
            c.visit_block_parameters_node(&bp);
        });
        if let Some(b) = node.body() {
            self.visit(&b);
        }
    }
}
