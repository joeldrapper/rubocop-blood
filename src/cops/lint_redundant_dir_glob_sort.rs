//! `Lint/RedundantDirGlobSort`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3, `minimum_target_ruby_version 3.0`, which the
//! runner applies) flags the selector of a `send` (not `csend`) of `sort`
//! whose receiver passes `dir_glob?`, unless its Parser parent is a block
//! (`any_block_type?`) or its last argument is a block-pass, or the glob
//! call has two or more arguments or a splat first argument.
//!
//! Parser-vs-Prism mapping:
//!
//! * The `sort` send: a non-`&.` CallNode named `sort` with a receiver, plus
//!   the read of `a.sort op= v` (Call{Operator,Or,And}WriteNode, Parser
//!   `(op_asgn (send a :sort) ...)`, whose parent is the assignment).
//! * `node.parent&.any_block_type?`: the CallNode carries a literal block
//!   (BlockNode: the send is the block's child), or the CallNode is the lone
//!   statement of a BlockNode's or LambdaNode's body (Parser puts a lone
//!   body statement directly under the block; a `rescue`/`ensure` body or
//!   two statements put a `rescue`/`ensure`/`begin` in between). A
//!   BlockArgumentNode is the block-pass last argument.
//! * `dir_glob?(receiver)` uses `Node#receiver`, `(send $_ ...)` /
//!   `(any_block (call $_ ...) ...)`, so the glob call is a CallNode with a
//!   receiver (`&.` included) that is a ConstantReadNode/ConstantPathNode
//!   named `Dir` (`short_name`: `Foo::Dir` counts), named `glob` or `[]`.
//!   When that CallNode has a literal block, the receiver is Parser's block
//!   node and `multiple_argument?` counts the *block's* parameters
//!   (`BlockNode#arguments`: the `args` children, so `|a; b|` is two, `|a,|`
//!   one; numbered/`it` blocks none), never the glob arguments. Otherwise it
//!   counts the call's arguments with a `&blk` as one more, and a splat
//!   first argument (`*a`) also counts; an anonymous `*` does not (Parser's
//!   `forwarded_restarg`, not a `splat`).
//! * Correction: `range = dot.join(selector)`. A comment starting on any of
//!   its lines (`contains_comment?`) removes dot and selector separately;
//!   else the range with the `[ \t]` then newlines to its left (a CRLF is
//!   one `\n` in Parser's buffer), or just the range when that reaches the
//!   end of a comment that starts on that line and code follows the
//!   selector on its line (Ruby `strip`, which also strips NUL).

use super::util::{line_end_of, line0, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Location, Node};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Lint/RedundantDirGlobSort";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantDirGlobSort),
    notes: "0 diffs: spec corpus, corpus (own/default config), TargetRubyVersion 2.7/3.0/3.2/3.3/3.4, edge files; autocorrect a/A",
};

const MSG: &str = "Remove redundant `sort`.";

pub struct RedundantDirGlobSort;

struct Cfg;

impl super::NativeCop for RedundantDirGlobSort {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            block_bodies: HashSet::new(),
            comment_index: None,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::BlockNode,
            super::nodes::Kind::LambdaNode,
            super::nodes::Kind::CallNode,
            super::nodes::Kind::CallOperatorWriteNode,
            super::nodes::Kind::CallOrWriteNode,
            super::nodes::Kind::CallAndWriteNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// (start, end) of calls that are a block's lone body statement.
    block_bodies: HashSet<(usize, usize)>,
    /// `comment_index`: 0-based start line -> the last comment's (begin,
    /// end) starting there, built on first use.
    comment_index: Option<HashMap<usize, (usize, usize)>>,
    offenses: Vec<Offense>,
}

/// Records the lone statement of a block body.
fn lone_statement(body: Option<Node<'_>>) -> Option<(usize, usize)> {
    let stmts = body?.as_statements_node()?;
    let mut it = stmts.body().iter();
    let first = it.next()?;
    if it.next().is_some() || first.as_call_node().is_none() {
        return None;
    }
    let l = first.location();
    Some((l.start() as usize, l.end() as usize))
}

fn is_dir_const(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        c.name().as_slice() == b"Dir"
    } else if let Some(c) = node.as_constant_path_node() {
        c.name_loc().as_slice() == b"Dir"
    } else {
        false
    }
}

/// `dir_glob?(receiver) && !multiple_argument?(receiver)`.
fn redundant_glob(receiver: &Node<'_>) -> bool {
    let Some(call) = receiver.as_call_node() else {
        return false;
    };
    if !call.receiver().is_some_and(|r| is_dir_const(&r)) {
        return false;
    }
    let name = call.name().as_slice();
    if name != b"glob" && name != b"[]" {
        return false;
    }
    let block = call.block();
    if let Some(b) = block.as_ref().and_then(|b| b.as_block_node()) {
        // Parser's block node: `arguments` are the block's parameters.
        return block_arg_count(&b) < 2;
    }
    let args: Vec<Node<'_>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    let count = args.len() + usize::from(block.is_some());
    // An anonymous `*` is Parser's `forwarded_restarg`, not a `splat`.
    count < 2
        && !args
            .first()
            .is_some_and(|a| a.as_splat_node().is_some_and(|s| s.expression().is_some()))
}

/// The children of Parser's `args` node for a block (0 for numbered and
/// `it` blocks, whose `arguments` are empty).
fn block_arg_count(b: &BlockNode<'_>) -> usize {
    let Some(params) = b.parameters() else {
        return 0;
    };
    let Some(bp) = params.as_block_parameters_node() else {
        return 0;
    };
    let mut n = bp.locals().iter().count();
    if let Some(p) = bp.parameters() {
        n += p.requireds().iter().count()
            + p.optionals().iter().count()
            + p.posts().iter().count()
            + p.keywords().iter().count()
            + usize::from(
                p.rest()
                    .is_some_and(|r| r.as_implicit_rest_node().is_none()),
            )
            + usize::from(p.keyword_rest().is_some())
            + usize::from(p.block().is_some());
    }
    n
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Ruby `String#strip` whitespace (NUL included).
fn is_strip_space(b: u8) -> bool {
    matches!(b, 0 | b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

impl<'f> Walker<'_, 'f> {
    fn comment_at_line(&mut self, line: usize) -> Option<(usize, usize)> {
        let file = self.file;
        let idx = self.comment_index.get_or_insert_with(|| {
            crate::directives::comments(file.parse)
                .into_iter()
                .map(|c| (line0(file.source, c.begin), (c.begin, c.end)))
                .collect()
        });
        idx.get(&line).copied()
    }

    fn check(&mut self, dot: Option<Location<'_>>, selector: Option<Location<'_>>) {
        let (Some(dot), Some(selector)) = (dot, selector) else {
            return;
        };
        let dot = range(&dot);
        let sel = range(&selector);
        let edits = self.autocorrect(dot, sel);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            sel.0,
            sel.1,
            Some(edits),
        ));
    }

    fn autocorrect(&mut self, dot: (usize, usize), sel: (usize, usize)) -> Vec<Edit> {
        let src = self.file.source;
        let remove = |begin, end| Edit {
            begin,
            end,
            replacement: vec![],
            replacement_json: None,
        };
        let (first, last) = (line0(src, dot.0), line0(src, sel.1));
        if (first..=last).any(|l| self.comment_at_line(l).is_some()) {
            return vec![remove(dot.0, dot.1), remove(sel.0, sel.1)];
        }
        // `range_with_surrounding_space(range, side: :left)`.
        let raw = &src.raw;
        let mut p = dot.0;
        while p > 0 && matches!(raw[p - 1], b' ' | b'\t') {
            p -= 1;
        }
        while p > 0 && raw[p - 1] == b'\n' {
            p -= 1;
            if p > 0 && raw[p - 1] == b'\r' {
                p -= 1;
            }
        }
        // `comment_line_joined_with_code?`.
        let joined = self
            .comment_at_line(line0(src, p))
            .is_some_and(|c| c.1 == p)
            && {
                let end = line_end_of(raw, sel.1);
                !raw[sel.1..end].iter().all(|&b| is_strip_space(b))
            };
        if joined {
            vec![remove(dot.0, sel.1)]
        } else {
            vec![remove(p, sel.1)]
        }
    }

    fn sort_call(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"sort" || call.is_safe_navigation() {
            return;
        }
        let Some(receiver) = call.receiver() else {
            return;
        };
        if !redundant_glob(&receiver) {
            return;
        }
        // `sort_with_comparator?`: a literal block (the send is the block's
        // child), a block-pass, or the send is a block's lone body.
        if call.block().is_some() || self.block_bodies.contains(&range(&call.location())) {
            return;
        }
        self.check(call.call_operator_loc(), call.message_loc());
    }

    /// The `(send recv :sort)` read of `recv.sort op= v`.
    fn sort_write(
        &mut self,
        name: &[u8],
        safe_nav: bool,
        receiver: Option<Node<'_>>,
        dot: Option<Location<'_>>,
        selector: Option<Location<'_>>,
    ) {
        if name != b"sort" || safe_nav || !receiver.is_some_and(|r| redundant_glob(&r)) {
            return;
        }
        self.check(dot, selector);
    }
}

impl Walker<'_, '_> {
    /// The old walk's callbacks, each at its node in walk order.
    fn on_node(&mut self, node: &Node<'_>) {
        match node {
            Node::BlockNode { .. } => {
                let node = &node.as_block_node().unwrap();
                if let Some(r) = lone_statement(node.body()) {
                    self.block_bodies.insert(r);
                }
            }
            Node::LambdaNode { .. } => {
                let node = &node.as_lambda_node().unwrap();
                if let Some(r) = lone_statement(node.body()) {
                    self.block_bodies.insert(r);
                }
            }
            Node::CallNode { .. } => {
                let node = &node.as_call_node().unwrap();
                self.sort_call(node);
            }
            Node::CallOperatorWriteNode { .. } => {
                let node = &node.as_call_operator_write_node().unwrap();
                self.sort_write(
                    node.read_name().as_slice(),
                    node.is_safe_navigation(),
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            }
            Node::CallOrWriteNode { .. } => {
                let node = &node.as_call_or_write_node().unwrap();
                self.sort_write(
                    node.read_name().as_slice(),
                    node.is_safe_navigation(),
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            }
            Node::CallAndWriteNode { .. } => {
                let node = &node.as_call_and_write_node().unwrap();
                self.sort_write(
                    node.read_name().as_slice(),
                    node.is_safe_navigation(),
                    node.receiver(),
                    node.call_operator_loc(),
                    node.message_loc(),
                );
            }
            _ => {}
        }
    }
}
