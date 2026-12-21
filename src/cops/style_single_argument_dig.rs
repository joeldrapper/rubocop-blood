//! `Style/SingleArgumentDig`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` (no `on_csend`) for `dig` and
//! matches `(send _ :dig $!splat)` (`DigHelp#single_argument_dig?`) on a call
//! with a receiver, skipping an argument of type `block_pass`,
//! `forwarded_restarg`, `forwarded_args` or `hash`. When `Style/DigChain` is
//! enabled in the configuration (`Config#cop_enabled?`, so `pending` counts
//! as enabled), a call whose receiver or Parser parent is
//! `(call _ :dig !{hash block_pass}+)` is skipped too. The offense is the
//! `send` range; the correction replaces it with `receiver[argument]`
//! unless an earlier offense's node contains it (`part_of_ignored_node?`:
//! every offense node is ignored after it is reported).
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's arguments include a `&blk` (Prism's `BlockArgumentNode` in
//!   `CallNode#block`): `x.dig(&b)` is a single `block_pass` argument
//!   (skipped) and `x.dig(k, &b)` has two arguments (no match).
//! * A call with a literal block is a Parser `block` wrapping the `send`:
//!   the `send` still matches (offense, message and correction stop before
//!   the block, `util::send_range`, an upstream quirk: `x.dig(k) { }`
//!   becomes `x[k] { }`). As a receiver it is a `block`, not a `dig` call;
//!   as a parent it is the `send`.
//! * `*` and `*a` are Prism `SplatNode`s (Parser `forwarded_restarg` /
//!   `splat`), `...` a `ForwardingArgumentsNode`, and braced and brace-less
//!   hashes (`**` included) `HashNode` / `KeywordHashNode`.
//! * The Parser parent of a call is a `dig` call only when the call is that
//!   call's receiver or one of its direct arguments.
//! * Message and replacement quote `source` from Parser's CRLF-normalized
//!   buffer.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/SingleArgumentDig";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SingleArgumentDig),
    notes: "0 diffs: spec corpus, real repos (own and default config), `Style/DigChain` false/true, `NewCops: enable`, `Style` department disabled; autocorrect -a/-A on rails/mastodon/discourse and -A on the spec corpus, cargo test, clippy. Reproduces upstream's correction of a call with a literal block (`x.dig(k) { }` to `x[k] { }`)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SingleArgumentDig;

impl super::NativeCop for SingleArgumentDig {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            dig_chain: config.cop_enabled_in_config("Style/DigChain"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// `DigHelp#dig_chain_enabled?`.
    dig_chain: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self.dig_chain)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    source: &SourceFile,
    nodes: &super::nodes::NodeIndex<'_>,
    dig_chain: bool,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        dig_chain,
        dig_children: HashSet::new(),
        ignored: vec![],
        offenses: vec![],
    };
    for (_, node) in nodes.calls() {
        v.visit_call_node(&node);
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    dig_chain: bool,
    /// Locations of calls whose Parser parent is `dig?`.
    dig_children: HashSet<(usize, usize)>,
    /// Send ranges of the nodes reported so far (`ignore_node`).
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn loc(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// `(call _ :dig !{hash block_pass}+)` on the Parser `send` of `call`
/// (its literal block, if any, aside).
fn dig_send(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"dig"
        && !call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        && call.arguments().is_some_and(|a| {
            let args = a.arguments();
            !args.is_empty()
                && args
                    .iter()
                    .all(|n| n.as_hash_node().is_none() && n.as_keyword_hash_node().is_none())
        })
}

/// `dig?` on a node: a call with a literal block is a Parser `block`.
fn dig_node(node: &Node<'_>) -> bool {
    node.as_call_node()
        .is_some_and(|c| super::util::literal_block(&c).is_none() && dig_send(&c))
}

impl Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'_>) {
        if self.dig_chain && dig_send(node) {
            // A call with a literal block is a Parser `block`: its `send`'s
            // parent is that block.
            let bare_call = |n: &Node<'_>| {
                n.as_call_node()
                    .is_some_and(|c| super::util::literal_block(&c).is_none())
            };
            if let Some(r) = node.receiver().filter(bare_call) {
                self.dig_children.insert(loc(&r));
            }
            if let Some(a) = node.arguments() {
                for arg in a.arguments().iter().filter(bare_call) {
                    self.dig_children.insert(loc(&arg));
                }
            }
        }
        self.on_send(node);
    }
}

impl Checker<'_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() != b"dig" || node.is_safe_navigation() {
            return;
        }
        let Some(receiver) = node.receiver() else {
            return;
        };
        if node
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            // `&blk` alone is an ignored `block_pass`; with another
            // argument there are two.
            return;
        }
        let Some(args) = node.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let Some(arg) = args.iter().next() else {
            return;
        };
        if arg.as_splat_node().is_some()
            || arg.as_forwarding_arguments_node().is_some()
            || arg.as_hash_node().is_some()
            || arg.as_keyword_hash_node().is_some()
        {
            return;
        }
        if self.dig_chain
            && (dig_node(&receiver) || self.dig_children.contains(&loc(&node.as_node())))
        {
            return;
        }

        let (begin, end) = super::util::send_range(node);
        let (rb, re) = loc(&receiver);
        let (ab, ae) = loc(&arg);
        let receiver_src = self.source.text(rb, re);
        let argument_src = self.source.text(ab, ae);
        let message = format!(
            "Use `{receiver_src}[{argument_src}]` instead of `{}`.",
            self.source.text(begin, end)
        );
        let part_of_ignored = self
            .ignored
            .iter()
            .any(|&(ib, ie)| ib <= begin && ie >= end);
        let edits = (!part_of_ignored).then(|| {
            vec![Edit {
                begin,
                end,
                replacement: format!("{receiver_src}[{argument_src}]").into_bytes(),
                replacement_json: None,
            }]
        });
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            edits,
        ));
        self.ignored.push((begin, end));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, correctable) for each offense.
    fn run(src: &str, dig_chain: bool) -> Vec<(String, bool)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(
            &file,
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            dig_chain,
        )
        .into_iter()
        .map(|o| (src[o.begin..o.end].to_string(), o.correctable))
        .collect()
    }

    #[test]
    fn offenses() {
        assert_eq!(run("a.dig(x)", true), vec![("a.dig(x)".into(), true)]);
        assert_eq!(
            run("foo.dig(1) { a.dig(x) }", false),
            vec![("foo.dig(1)".into(), true), ("a.dig(x)".into(), true)]
        );
        assert_eq!(
            run("b.dig(a.dig(x))", false),
            vec![("b.dig(a.dig(x))".into(), true), ("a.dig(x)".into(), false)]
        );
        assert_eq!(
            run("b.dig(a.dig(x))", true),
            vec![("b.dig(a.dig(x))".into(), true)]
        );
        assert!(run("a.dig(x).dig(y)", true).is_empty());
        assert_eq!(run("a.dig(x) {}.dig(y)", true).len(), 2);
    }

    #[test]
    fn no_offenses() {
        for src in [
            "dig(x)",
            "a&.dig(x)",
            "a.dig(x, y)",
            "a.dig(*x)",
            "a.dig(&b)",
            "a.dig(x, &b)",
            "a.dig(k: 1)",
            "a.dig({k: 1})",
            "def f(...) = a.dig(...)",
            "def f(*) = a.dig(*)",
            "def f(**) = a.dig(**)",
        ] {
            assert!(run(src, false).is_empty(), "{src}");
        }
    }
}
