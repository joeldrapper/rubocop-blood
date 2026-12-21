//! The shared walk: each file's Prism tree, walked once into a flat index
//! that every native cop reads instead of walking the tree itself.
//!
//! [`NodeIndex`] holds every node of the file in preorder, which is the
//! order ruby-prism's [`ruby_prism::Visit`] reaches them (children in the
//! default `visit_*` functions' order), with each node's parent and the end
//! of its subtree. Nodes are grouped by [`Kind`], each group in preorder, so
//! a cop that upstream runs `on_send` for loops over [`NodeIndex::of`]
//! `(Kind::CallNode)` and sees the calls in the order its own walk would have.
//!
//! Every Prism node is in the index, including those Parser has no node
//! for (`StatementsNode`, `ArgumentsNode`, `ElseNode` and the like) and
//! those ruby-prism's visitor reaches through a typed field without calling
//! `visit_branch_node_enter`: a node's [`NodeIndex::parent`] is always its
//! Prism parent.
//!
//! The index is built once per file, on first use, by
//! [`super::FileContext::nodes`]. Cops still run one after another in team
//! order; only the walk is shared.

mod kind;
mod record;

pub use kind::{KIND_COUNT, Kind, kind};
use ruby_prism::Node;
use std::ops::Range;

/// A node's position in its file's [`NodeIndex`] (its preorder number).
pub type Id = u32;

const NONE: Id = Id::MAX;

struct Entry<'pr> {
    node: Node<'pr>,
    kind: Kind,
    parent: Id,
    /// One past the last node of this node's subtree.
    end: Id,
    /// Whether ruby-prism's visitor reached it through `Visit::visit`
    /// (calling `visit_branch_node_enter`/`visit_leaf_node_enter`) rather
    /// than through a typed field of its parent.
    entered: bool,
}

/// Every node of one file, in preorder (see the module docs).
pub struct NodeIndex<'pr> {
    entries: Vec<Entry<'pr>>,
    /// Ids grouped by kind, each group in preorder.
    by_kind: Vec<Id>,
    /// Where each kind's group starts in `by_kind` (and, at `KIND_COUNT`,
    /// where the last one ends).
    starts: [u32; KIND_COUNT + 1],
}

/// Builds the entries in ruby-prism's visit order (`record.rs`).
pub(crate) struct Recorder<'pr> {
    entries: Vec<Entry<'pr>>,
    stack: Vec<Id>,
    /// Set by `visit_*_node_enter`, which `Visit::visit` calls right before
    /// the node's own `visit_*`; a typed field calls the `visit_*` directly.
    generic: bool,
}

impl<'pr> Recorder<'pr> {
    #[inline]
    fn enter(&mut self, node: Node<'pr>) {
        let id = self.entries.len() as Id;
        self.entries.push(Entry {
            kind: kind(&node),
            node,
            parent: self.stack.last().copied().unwrap_or(NONE),
            end: NONE,
            entered: std::mem::take(&mut self.generic),
        });
        self.stack.push(id);
    }

    #[inline]
    fn leave(&mut self) {
        let id = self.stack.pop().expect("balanced walk");
        self.entries[id as usize].end = self.entries.len() as Id;
    }
}

impl<'pr> NodeIndex<'pr> {
    /// Walks the tree under `root` (normally the `ProgramNode`).
    pub fn build(root: &Node<'pr>) -> NodeIndex<'pr> {
        use ruby_prism::Visit;
        let mut rec = Recorder {
            // Prism's nodes are roughly one per 8 bytes of a typical file;
            // the vector grows as needed past that.
            entries: Vec::new(),
            stack: Vec::with_capacity(64),
            generic: false,
        };
        rec.visit(root);
        let entries = rec.entries;
        // Counting sort by kind keeps each group in preorder.
        let mut starts = [0u32; KIND_COUNT + 1];
        for e in &entries {
            starts[e.kind as usize + 1] += 1;
        }
        for k in 0..KIND_COUNT {
            starts[k + 1] += starts[k];
        }
        let mut fill = starts;
        let mut by_kind = vec![0; entries.len()];
        for (id, e) in entries.iter().enumerate() {
            let slot = &mut fill[e.kind as usize];
            by_kind[*slot as usize] = id as Id;
            *slot += 1;
        }
        NodeIndex {
            entries,
            by_kind,
            starts,
        }
    }

    /// How many nodes the file has.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the file has no nodes (never: the `ProgramNode` is there).
    #[allow(dead_code)]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The root (`ProgramNode`): id 0.
    #[allow(dead_code)]
    pub fn root(&self) -> Id {
        0
    }

    /// The node `id`.
    #[inline]
    pub fn node(&self, id: Id) -> &Node<'pr> {
        &self.entries[id as usize].node
    }

    /// The kind of node `id`.
    #[inline]
    pub fn kind(&self, id: Id) -> Kind {
        self.entries[id as usize].kind
    }

    /// The Prism parent of node `id` (`None` for the root).
    #[inline]
    pub fn parent(&self, id: Id) -> Option<Id> {
        let p = self.entries[id as usize].parent;
        (p != NONE).then_some(p)
    }

    /// Whether ruby-prism's visitor reaches node `id` through
    /// `Visit::visit`, calling `visit_branch_node_enter` (or
    /// `visit_leaf_node_enter`) for it, rather than through a typed field of
    /// its parent (`visitor.visit_statements_node(..)` and the like, which
    /// skip the enter hooks). Cops whose old walk kept a stack in the enter
    /// hooks use it to rebuild exactly that stack.
    #[inline]
    pub fn entered(&self, id: Id) -> bool {
        self.entries[id as usize].entered
    }

    /// The parent's node, if any.
    #[inline]
    pub fn parent_node(&self, id: Id) -> Option<&Node<'pr>> {
        self.parent(id).map(|p| self.node(p))
    }

    /// Node `id`'s ancestors, innermost first.
    pub fn ancestors(&self, id: Id) -> impl Iterator<Item = Id> + '_ {
        std::iter::successors(self.parent(id), move |&p| self.parent(p))
    }

    /// Node `id` and its descendants, in preorder: `id..end`.
    #[inline]
    pub fn subtree(&self, id: Id) -> Range<Id> {
        id..self.entries[id as usize].end
    }

    /// Whether `other` is `id` or one of its descendants.
    #[inline]
    pub fn contains(&self, id: Id, other: Id) -> bool {
        self.subtree(id).contains(&other)
    }

    /// The ids of every node of `kind`, in preorder.
    #[inline]
    pub fn ids_of(&self, kind: Kind) -> &[Id] {
        let k = kind as usize;
        &self.by_kind[self.starts[k] as usize..self.starts[k + 1] as usize]
    }

    /// Every node of `kind` with its id, in preorder.
    #[inline]
    pub fn of(&self, kind: Kind) -> impl Iterator<Item = (Id, &Node<'pr>)> + '_ {
        self.ids_of(kind).iter().map(move |&id| (id, self.node(id)))
    }

    /// Every `CallNode` with its id, in preorder (upstream's `on_send` and
    /// `on_csend`, and the `send` of a `block`).
    #[inline]
    pub fn calls(&self) -> impl Iterator<Item = (Id, ruby_prism::CallNode<'pr>)> + '_ {
        self.of(Kind::CallNode)
            .map(|(id, n)| (id, n.as_call_node().expect("a CallNode")))
    }

    /// The ids of every node of any of `kinds`, merged in preorder (as one
    /// walk with a callback per kind would reach them).
    pub fn ids_of_any(&self, kinds: &[Kind]) -> Vec<Id> {
        let mut ids: Vec<Id> = kinds
            .iter()
            .flat_map(|&k| self.ids_of(k))
            .copied()
            .collect();
        if kinds.len() > 1 {
            ids.sort_unstable();
            ids.dedup();
        }
        ids
    }

    /// Every node with its id, in preorder.
    #[allow(dead_code)]
    pub fn iter(&self) -> impl Iterator<Item = (Id, &Node<'pr>)> + '_ {
        self.entries
            .iter()
            .enumerate()
            .map(|(id, e)| (id as Id, &e.node))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ruby_prism::Visit;

    /// Every node, in the order a plain `Visit` reaches it through
    /// `visit_branch_node_enter`/`visit_leaf_node_enter`, plus those it
    /// reaches through typed fields.
    struct Plain(Vec<(u32, u32, Kind)>);
    impl<'pr> Visit<'pr> for Plain {
        fn visit_branch_node_enter(&mut self, n: Node<'pr>) {
            let l = n.location();
            self.0.push((l.start(), l.end(), kind(&n)));
        }
        fn visit_leaf_node_enter(&mut self, n: Node<'pr>) {
            let l = n.location();
            self.0.push((l.start(), l.end(), kind(&n)));
        }
    }

    const SRC: &str = "class A < B\n  def m(a, *b, &c) = a.foo(1, *b, &c)\n  x.y ||= z rescue nil\n  begin; 1; rescue E => e; 2; else 3; ensure 4; end\n  A::B = 1\n  for i in [1]; end\n  foo { |x; y| x }\nend\n";

    #[test]
    fn preorder_with_parents_and_subtrees() {
        let parse = ruby_prism::parse(SRC.as_bytes());
        let root = parse.node();
        let idx = NodeIndex::build(&root);
        assert_eq!(idx.kind(0), Kind::ProgramNode);
        assert_eq!(idx.parent(0), None);
        // The index is a superset of what `visit_*_enter` sees, same order.
        let mut plain = Plain(vec![]);
        plain.visit(&root);
        let mut it = idx.iter().map(|(id, n)| {
            let l = n.location();
            (l.start(), l.end(), idx.kind(id))
        });
        for want in &plain.0 {
            assert!(it.any(|got| got == *want), "missing {want:?}");
        }
        // `entered` marks exactly the nodes the enter hooks see.
        let entered: Vec<_> = idx
            .iter()
            .filter(|(id, _)| idx.entered(*id))
            .map(|(id, n)| {
                let l = n.location();
                (l.start(), l.end(), idx.kind(id))
            })
            .collect();
        assert_eq!(entered, plain.0);
        assert!(
            idx.ids_of(Kind::StatementsNode)
                .iter()
                .any(|&s| !idx.entered(s))
        );
        // Parents enclose children; subtrees are contiguous.
        for (id, n) in idx.iter() {
            if let Some(p) = idx.parent(id) {
                let (pl, l) = (idx.node(p).location(), n.location());
                assert!(pl.start() <= l.start() && l.end() <= pl.end());
                assert!(idx.contains(p, id));
                assert!(idx.subtree(id).end <= idx.subtree(p).end);
            }
        }
        // Typed-field nodes are there, with their Prism parent.
        let args = idx.ids_of(Kind::ArgumentsNode);
        assert!(!args.is_empty());
        assert!(
            args.iter()
                .all(|&a| idx.kind(idx.parent(a).unwrap()) == Kind::CallNode
                    || idx.kind(idx.parent(a).unwrap()) == Kind::SuperNode)
        );
        assert_eq!(idx.ids_of(Kind::EnsureNode).len(), 1);
        // Kind groups are in preorder and partition the nodes.
        let total: usize = (0..KIND_COUNT)
            .map(|k| {
                let ids = &idx.by_kind[idx.starts[k] as usize..idx.starts[k + 1] as usize];
                assert!(ids.windows(2).all(|w| w[0] < w[1]));
                ids.len()
            })
            .sum();
        assert_eq!(total, idx.len());
        let merged = idx.ids_of_any(&[Kind::CallNode, Kind::DefNode]);
        assert!(merged.windows(2).all(|w| w[0] < w[1]));
        assert_eq!(
            merged.len(),
            idx.ids_of(Kind::CallNode).len() + idx.ids_of(Kind::DefNode).len()
        );
    }
}
