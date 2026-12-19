//! `Layout/MultilineHashBraceLayout` (rubocop 1.92.3), on Prism's AST.
//!
//! Upstream's `on_hash` calls `MultilineLiteralBraceLayout#check_brace_layout`,
//! ported in [`super::mixins::multiline_literal_brace_layout`]. Parser's
//! `hash` nodes are Prism's `HashNode`s (`{...}`) and `KeywordHashNode`s
//! (the brace-less hash of `foo(a: 1)`, which has no `loc.begin` and is
//! ignored as implicit, so it is not collected). Their children are the
//! pairs (`AssocNode`, a heredoc value ending the pair at its opener) and
//! double splats (`AssocSplatNode`: `kwsplat`, or `forwarded_kwrestarg` for
//! a bare `**`), with Prism's ranges, which are Parser's.
//!
//! The corrector needs each hash's Parser parent relation: `chained?` (the
//! receiver of a `send`/`csend`: a `CallNode`, the call inside
//! `a.b += 1`/`a[i] += 1` and their `||=`/`&&=`, or a call target of a
//! multiple assignment) and `argument?` (an argument of a `send`, not a
//! `csend`: a `CallNode`'s arguments, the index of `a[i] += 1`; not the
//! `=~` call of a `MatchWriteNode`, which Parser builds as
//! `match_with_lvasgn`). It also needs the braced hashes nested in each
//! hash (`nested_closing_bracket_moved_before_comment?`; a nested keyword
//! hash has no `loc.end` and never counts), collected in pre-order so a
//! hash's descendants follow it. A hash has no `first_argument`, so
//! `correct_heredoc_argument_method_chain` never applies.

use super::mixins::multiline_literal_brace_layout::{
    BraceLayout, Element, Literal, Messages, Style,
};
use super::nodes::{Kind, NodeIndex};
use crate::offense::Offense;
use ruby_prism::{HashNode, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Layout/MultilineHashBraceLayout";

/// The cop's `*_MESSAGE` constants.
const MESSAGES: Messages = Messages {
    same_line: "Closing hash brace must be on the same line as the last hash element when opening brace is on the same line as the first hash element.",
    new_line: "Closing hash brace must be on the line after the last hash element when opening brace is on a separate line from the first hash element.",
    always_new_line: "Closing hash brace must be on the line after the last hash element.",
    always_same_line: "Closing hash brace must be on the same line as the last hash element.",
};

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineHashBraceLayout),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (22 offenses), 5 repos default, 3 styles + Lint/HeredocMethodCallPosition on 3 repos (up to 24,972 offenses), edge cases (CRLF, BOM, tabs, heredocs, double splats, comments, nested, &., clobbering)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineHashBraceLayout;

struct Settings {
    style: Style,
    /// `config.cop_enabled?('Lint/HeredocMethodCallPosition')`.
    heredoc_method_call_position: bool,
}

impl super::NativeCop for MultilineHashBraceLayout {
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
            hashes: vec![],
            subtree_end: vec![],
            relations: HashMap::new(),
        };
        c.collect(file.nodes());
        let layout = BraceLayout::new(
            file,
            COP_NAME,
            self.style,
            &MESSAGES,
            self.heredoc_method_call_position,
        );
        // on_hash
        (0..c.hashes.len())
            .filter_map(|i| {
                let nested = &c.hashes[i + 1..c.subtree_end[i]];
                let mut o = layout.check_brace_layout(&c.hashes[i], nested)?;
                // A correction that clobbers an earlier one raises in
                // `add_offense`; upstream reports it at the `on_hash` node.
                o.visited_at = Some(c.hashes[i].begin);
                Some(o)
            })
            .collect()
    }
}

/// `chained?` / `argument?` of a hash, keyed by its range.
#[derive(Default, Clone, Copy)]
struct Relation {
    chained: bool,
    argument: bool,
}

/// Every braced hash in the file, in pre-order.
struct Collector<'pr> {
    hashes: Vec<Literal<'pr>>,
    /// For each hash, the index after its last nested hash.
    subtree_end: Vec<usize>,
    relations: HashMap<(usize, usize), Relation>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

impl Collector<'_> {
    /// The node is the receiver of a `send`/`csend` (`chained?`).
    fn receiver(&mut self, node: Option<Node<'_>>) {
        if let Some(n) = node
            && n.as_hash_node().is_some()
        {
            self.relations.entry(range(&n)).or_default().chained = true;
        }
    }

    /// The nodes are the arguments of a `send` (`argument?`).
    fn arguments(&mut self, args: Option<ruby_prism::ArgumentsNode<'_>>) {
        for n in args.iter().flat_map(|a| a.arguments().iter()) {
            if n.as_hash_node().is_some() {
                self.relations.entry(range(&n)).or_default().argument = true;
            }
        }
    }
}

impl<'pr> Collector<'pr> {
    /// The callbacks, in walk order.
    fn collect(&mut self, nodes: &NodeIndex<'pr>) {
        let hash_ids = nodes.ids_of(Kind::HashNode);
        for id in nodes.ids_of_any(&[
            Kind::HashNode,
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::HashNode => {
                    self.on_hash(&node.as_hash_node().unwrap());
                    // The index after its last nested hash.
                    let end = nodes.subtree(id).end;
                    let i = self.hashes.len() - 1;
                    self.subtree_end[i] = hash_ids.partition_point(|&h| h < end);
                }
                Kind::CallNode => {
                    // `match_with_lvasgn`: its `=~` call is no `send` in
                    // Parser, so its operands are neither receivers nor
                    // arguments.
                    if nodes.parent(id).map(|p| nodes.kind(p)) == Some(Kind::MatchWriteNode) {
                        continue;
                    }
                    let node = node.as_call_node().unwrap();
                    self.receiver(node.receiver());
                    if !node.is_safe_navigation() {
                        self.arguments(node.arguments());
                    }
                }
                Kind::CallOperatorWriteNode => {
                    self.receiver(node.as_call_operator_write_node().unwrap().receiver())
                }
                Kind::CallOrWriteNode => {
                    self.receiver(node.as_call_or_write_node().unwrap().receiver())
                }
                Kind::CallAndWriteNode => {
                    self.receiver(node.as_call_and_write_node().unwrap().receiver())
                }
                Kind::CallTargetNode => {
                    self.receiver(Some(node.as_call_target_node().unwrap().receiver()))
                }
                Kind::IndexOperatorWriteNode => {
                    let node = node.as_index_operator_write_node().unwrap();
                    self.receiver(node.receiver());
                    if !node.is_safe_navigation() {
                        self.arguments(node.arguments());
                    }
                }
                Kind::IndexOrWriteNode => {
                    let node = node.as_index_or_write_node().unwrap();
                    self.receiver(node.receiver());
                    if !node.is_safe_navigation() {
                        self.arguments(node.arguments());
                    }
                }
                Kind::IndexAndWriteNode => {
                    let node = node.as_index_and_write_node().unwrap();
                    self.receiver(node.receiver());
                    if !node.is_safe_navigation() {
                        self.arguments(node.arguments());
                    }
                }
                Kind::IndexTargetNode => {
                    let node = node.as_index_target_node().unwrap();
                    self.receiver(Some(node.receiver()));
                    self.arguments(node.arguments());
                }
                _ => {}
            }
        }
    }

    fn on_hash(&mut self, node: &HashNode<'pr>) {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let rel = self.relations.remove(&(begin, end)).unwrap_or_default();
        // `node.children`: the pairs and double splats.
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
        let i = self.hashes.len();
        self.hashes.push(Literal {
            begin,
            end,
            open: Some(loc_range(node.opening_loc())),
            close: Some(loc_range(node.closing_loc())),
            children,
            descendants: vec![],
            chained: rel.chained,
            argument: rel.argument,
            heredoc_argument_method_chain: None,
        });
        self.subtree_end.push(i + 1);
    }
}
