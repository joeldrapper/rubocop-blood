//! `Layout/MultilineArrayBraceLayout` (rubocop 1.92.3), on Prism's AST.
//!
//! Upstream's `on_array` calls `MultilineLiteralBraceLayout#check_brace_layout`,
//! ported in [`super::mixins::multiline_literal_brace_layout`]. Parser's
//! `array` nodes are Prism's `ArrayNode`s: `[...]` and `%w`/`%i`/`%W`/`%I`
//! literals (whose `loc.begin` is `%w(`), and the implicit arrays of
//! `a = 1, 2` / `a = *b` (no opening, ignored). Their children are the
//! elements, with Prism's ranges, which are Parser's (a heredoc is its
//! opener, a keyword hash spans its pairs).
//!
//! The corrector needs each array's Parser parent relation: `chained?` (the
//! receiver of a `send`/`csend`: a `CallNode`, the call inside
//! `a.b += 1`/`a[i] += 1` and their `||=`/`&&=`, or a call target of a
//! multiple assignment) and `argument?` (an argument of a `send`, not a
//! `csend`: a `CallNode`'s arguments, the index of `a[i] += 1`). It also
//! needs the arrays nested in each array (`nested_closing_bracket_moved_
//! before_comment?`), collected in pre-order so an array's descendants
//! follow it.

use super::mixins::multiline_literal_brace_layout::{
    BraceLayout, Element, Literal, Messages, Style,
};
use crate::offense::Offense;
use ruby_prism::{
    ArrayNode, CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, CallTargetNode,
    IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, IndexTargetNode, Node,
};
use std::collections::HashMap;

pub const COP_NAME: &str = "Layout/MultilineArrayBraceLayout";

/// The cop's `*_MESSAGE` constants.
const MESSAGES: Messages = Messages {
    same_line: "The closing array brace must be on the same line as the last array element when the opening brace is on the same line as the first array element.",
    new_line: "The closing array brace must be on the line after the last array element when the opening brace is on a separate line from the first array element.",
    always_new_line: "The closing array brace must be on the line after the last array element.",
    always_same_line: "The closing array brace must be on the same line as the last array element.",
};

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineArrayBraceLayout),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (26 offenses), 5 repos default, 3 styles + Lint/HeredocMethodCallPosition on 3 repos (up to 5,219 offenses), edge cases (CRLF, BOM, tabs, heredocs, comments, continuations, %w/%i, nested)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineArrayBraceLayout;

struct Settings {
    style: Style,
    /// `config.cop_enabled?('Lint/HeredocMethodCallPosition')`.
    heredoc_method_call_position: bool,
}

impl super::NativeCop for MultilineArrayBraceLayout {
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
        let mut c = Collector {
            arrays: vec![],
            subtree_end: vec![],
            relations: HashMap::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::ArrayNode,
            super::nodes::Kind::CallNode,
            super::nodes::Kind::CallOperatorWriteNode,
            super::nodes::Kind::CallOrWriteNode,
            super::nodes::Kind::CallAndWriteNode,
            super::nodes::Kind::CallTargetNode,
            super::nodes::Kind::IndexOperatorWriteNode,
            super::nodes::Kind::IndexOrWriteNode,
            super::nodes::Kind::IndexAndWriteNode,
            super::nodes::Kind::IndexTargetNode,
        ]) {
            let n = nodes.node(id);
            if let Some(n) = n.as_array_node() {
                c.visit_array_node(&n);
            } else if let Some(n) = n.as_call_node() {
                c.visit_call_node(&n);
            } else if let Some(n) = n.as_call_operator_write_node() {
                c.visit_call_operator_write_node(&n);
            } else if let Some(n) = n.as_call_or_write_node() {
                c.visit_call_or_write_node(&n);
            } else if let Some(n) = n.as_call_and_write_node() {
                c.visit_call_and_write_node(&n);
            } else if let Some(n) = n.as_call_target_node() {
                c.visit_call_target_node(&n);
            } else if let Some(n) = n.as_index_operator_write_node() {
                c.visit_index_operator_write_node(&n);
            } else if let Some(n) = n.as_index_or_write_node() {
                c.visit_index_or_write_node(&n);
            } else if let Some(n) = n.as_index_and_write_node() {
                c.visit_index_and_write_node(&n);
            } else if let Some(n) = n.as_index_target_node() {
                c.visit_index_target_node(&n);
            }
        }
        // For each array, the index after its last nested array (the
        // arrays are the `ArrayNode`s in preorder).
        let array_ids = nodes.ids_of(super::nodes::Kind::ArrayNode);
        c.subtree_end = array_ids
            .iter()
            .map(|&id| {
                let end = nodes.subtree(id).end;
                array_ids.partition_point(|&a| a < end)
            })
            .collect();
        let layout = BraceLayout::new(
            file,
            COP_NAME,
            self.style,
            &MESSAGES,
            self.heredoc_method_call_position,
        );
        // on_array
        (0..c.arrays.len())
            .filter_map(|i| {
                let nested = &c.arrays[i + 1..c.subtree_end[i]];
                layout.check_brace_layout(&c.arrays[i], nested)
            })
            .collect()
    }
}

/// `chained?` / `argument?` of an array, keyed by its range.
#[derive(Default, Clone, Copy)]
struct Relation {
    chained: bool,
    argument: bool,
}

/// Every array in the file, in pre-order.
struct Collector<'pr> {
    arrays: Vec<Literal<'pr>>,
    /// For each array, the index after its last nested array.
    subtree_end: Vec<usize>,
    relations: HashMap<(usize, usize), Relation>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

impl Collector<'_> {
    /// The node is the receiver of a `send`/`csend`.
    fn receiver(&mut self, node: Option<Node<'_>>) {
        if let Some(n) = node
            && n.as_array_node().is_some()
        {
            self.relations.entry(range(&n)).or_default().chained = true;
        }
    }

    /// The nodes are the arguments of a `send`.
    fn arguments(&mut self, args: Option<ruby_prism::ArgumentsNode<'_>>) {
        for n in args.iter().flat_map(|a| a.arguments().iter()) {
            if n.as_array_node().is_some() {
                self.relations.entry(range(&n)).or_default().argument = true;
            }
        }
    }
}

impl<'pr> Collector<'pr> {
    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let rel = self.relations.remove(&(begin, end)).unwrap_or_default();
        let children = node
            .elements()
            .iter()
            .map(|e| {
                let (b, e2) = range(&e);
                Element {
                    begin: b,
                    end: e2,
                    node: e,
                }
            })
            .collect();
        let loc_range = |l: ruby_prism::Location<'_>| (l.start() as usize, l.end() as usize);
        self.arrays.push(Literal {
            begin,
            end,
            open: node.opening_loc().map(loc_range),
            close: node.closing_loc().map(loc_range),
            children,
            descendants: vec![],
            chained: rel.chained,
            argument: rel.argument,
            heredoc_argument_method_chain: None,
        });
    }

    fn visit_call_node(&mut self, node: &CallNode<'_>) {
        self.receiver(node.receiver());
        if !node.is_safe_navigation() {
            self.arguments(node.arguments());
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'_>) {
        self.receiver(node.receiver());
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'_>) {
        self.receiver(node.receiver());
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'_>) {
        self.receiver(node.receiver());
    }

    fn visit_call_target_node(&mut self, node: &CallTargetNode<'_>) {
        self.receiver(Some(node.receiver()));
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'_>) {
        self.receiver(node.receiver());
        if !node.is_safe_navigation() {
            self.arguments(node.arguments());
        }
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'_>) {
        self.receiver(node.receiver());
        if !node.is_safe_navigation() {
            self.arguments(node.arguments());
        }
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'_>) {
        self.receiver(node.receiver());
        if !node.is_safe_navigation() {
            self.arguments(node.arguments());
        }
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'_>) {
        self.receiver(Some(node.receiver()));
        self.arguments(node.arguments());
    }
}
