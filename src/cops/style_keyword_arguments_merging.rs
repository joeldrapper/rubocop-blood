//! `Style/KeywordArgumentsMerging`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_kwsplat`: it takes the kwsplat's
//! grandparent and matches it against
//! `(send _ _ ... (hash (kwsplat $(send $_ :merge $...)) ...))`, so the
//! grandparent must be a `send` whose *last* child is a hash whose *first*
//! element is a kwsplat of a `merge` send. The matched kwsplat need not be
//! the visited one: any kwsplat in any hash that is a direct child of that
//! `send` (its receiver or another argument) triggers the match. The offense
//! is the `merge` send and, deduplicated by range, only the first such
//! kwsplat in walk order gets to correct it, by replacing *itself* with
//! `**<receiver>, <merge args>`. That is an upstream quirk reproduced here:
//! `foo({**a}, **b.merge(c))` rewrites `**a`.
//!
//! Parser-vs-Prism mapping:
//!
//! * `kwsplat` is an `AssocSplatNode` with a value inside a `HashNode` or
//!   `KeywordHashNode` (a bare `**` is `forwarded_kwrestarg`; the
//!   `AssocSplatNode` of a hash pattern is `match_rest`).
//! * The grandparent `send` is a non-safe-navigation `CallNode` (with or
//!   without a literal block, which Parser wraps around the send), or the
//!   `send` inside `a[...] op= v` (`Index{Operator,And,Or}WriteNode`) and a
//!   multiple-assignment `IndexTargetNode` (`a[...]=` without its value).
//!   Its Parser children are the receiver, the name and the arguments plus a
//!   block-pass argument (Prism's `block()`), which then is the last child.
//! * The `merge` send is a non-safe-navigation `CallNode` named `merge`
//!   without a literal block (that is a `block` node in Parser). With a
//!   block-pass it matches, but upstream skips it.
//! * Correction: a hash argument contributes its source (without the braces
//!   when it has them), anything else `**<source>` (`***a` for a splat, an
//!   upstream quirk). A receiverless `merge(...)` makes upstream call
//!   `nil.source` in the corrector block: a `NoMethodError` at the visited
//!   kwsplat, and no offense (unless a directive disables the lines, when
//!   the block does not run).

use super::nodes::Kind;
use super::util::{column, line0};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Style/KeywordArgumentsMerging";

const MSG: &str = "Provide additional arguments directly rather than using `merge`.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&KeywordArgumentsMerging),
    notes: "verified 0 diffs: spec corpus, 5 default repos, enabled config on 3 repos, -a/-A \
            acdiff (spec + rails/mastodon/sinatra + config), edge files (CRLF/BOM/multibyte/tabs/\
            heredoc/comments/&./_1/it/index forms/directives, Ruby 2.7 + 3.4)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct KeywordArgumentsMerging;

impl super::NativeCop for KeywordArgumentsMerging {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity`, `AutoCorrect` and `Safe*` are applied
        // by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if !file.source.raw.windows(5).any(|w| w == b"merge") {
            return vec![];
        }
        let mut v = Checker {
            file,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexTargetNode,
        ]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                if !node.is_safe_navigation() {
                    let block_pass = node
                        .block()
                        .is_some_and(|b| b.as_block_argument_node().is_some());
                    v.on_send(node.receiver(), arg_list(node.arguments()), block_pass);
                }
            } else if let Some(node) = node.as_index_operator_write_node() {
                if !node.is_safe_navigation() {
                    v.on_send(
                        node.receiver(),
                        arg_list(node.arguments()),
                        node.block().is_some(),
                    );
                }
            } else if let Some(node) = node.as_index_and_write_node() {
                if !node.is_safe_navigation() {
                    v.on_send(
                        node.receiver(),
                        arg_list(node.arguments()),
                        node.block().is_some(),
                    );
                }
            } else if let Some(node) = node.as_index_or_write_node() {
                if !node.is_safe_navigation() {
                    v.on_send(
                        node.receiver(),
                        arg_list(node.arguments()),
                        node.block().is_some(),
                    );
                }
            } else if let Some(node) = node.as_index_target_node() {
                if !node.is_safe_navigation() {
                    v.on_send(
                        Some(node.receiver()),
                        arg_list(node.arguments()),
                        node.block().is_some(),
                    );
                }
            }
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

/// A Parser `kwsplat`: an `AssocSplatNode` with a value.
fn is_kwsplat(node: &Node<'_>) -> bool {
    node.as_assoc_splat_node()
        .is_some_and(|s| s.value().is_some())
}

/// The elements of a Parser `hash` node.
fn hash_elements<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    if let Some(h) = node.as_hash_node() {
        Some(h.elements().iter().collect())
    } else {
        node.as_keyword_hash_node()
            .map(|h| h.elements().iter().collect())
    }
}

impl<'pr> Checker<'_, '_> {
    /// A Parser `send` with these children (`block_pass`: a block-pass
    /// argument follows `args`).
    fn on_send(&mut self, receiver: Option<Node<'pr>>, args: Vec<Node<'pr>>, block_pass: bool) {
        if block_pass {
            return;
        }
        let Some(last) = args.last() else { return };
        let Some(elements) = hash_elements(last) else {
            return;
        };
        let Some(merge) = elements
            .first()
            .and_then(|e| e.as_assoc_splat_node())
            .and_then(|s| s.value())
            .and_then(|v| v.as_call_node())
        else {
            return;
        };
        if merge.is_safe_navigation()
            || merge.name().as_slice() != b"merge"
            || merge.block().is_some()
        {
            return;
        }
        // `on_kwsplat` of the first kwsplat in walk order among the hashes
        // that are direct children of this send.
        let Some(kwsplat) = receiver
            .iter()
            .chain(args.iter())
            .filter_map(hash_elements)
            .flatten()
            .find(is_kwsplat)
        else {
            return;
        };
        self.add_offense(&kwsplat, &merge);
    }

    fn add_offense(&mut self, kwsplat: &Node<'pr>, merge: &CallNode<'pr>) {
        let src = self.file.source;
        let loc = merge.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let kw = kwsplat.location();
        let (kw_begin, kw_end) = (kw.start() as usize, kw.end() as usize);
        let mut edits = None;
        if self.file.enabled_lines(COP_NAME, begin, end) {
            let Some(hash_node) = merge.receiver() else {
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line0(src, kw_begin) as u64 + 1),
                    column: Some(column(src, kw_begin) as u64),
                    class: "NoMethodError".into(),
                    message: "undefined method `source' for nil".into(),
                });
                return;
            };
            let text = |n: &Node<'_>| {
                let l = n.location();
                src.text(l.start() as usize, l.end() as usize).into_owned()
            };
            let others: Vec<String> = merge
                .arguments()
                .map(|a| a.arguments().iter().collect::<Vec<_>>())
                .unwrap_or_default()
                .iter()
                .map(|n| {
                    if n.as_hash_node().is_some() {
                        let s = text(n);
                        // `node.source[1...-1]`: without the braces.
                        s[1..s.len() - 1].to_string()
                    } else if n.as_keyword_hash_node().is_some() {
                        text(n)
                    } else {
                        format!("**{}", text(n))
                    }
                })
                .collect();
            edits = Some(vec![Edit {
                begin: kw_begin,
                end: kw_end,
                replacement: format!("**{}, {}", text(&hash_node), others.join(", ")).into_bytes(),
                replacement_json: None,
            }]);
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: edits.is_some(),
            edits: edits.unwrap_or_default(),
            ..Default::default()
        });
    }
}

fn arg_list<'pr>(args: Option<ruby_prism::ArgumentsNode<'pr>>) -> Vec<Node<'pr>> {
    args.map(|a| a.arguments().iter().collect())
        .unwrap_or_default()
}
