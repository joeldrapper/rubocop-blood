//! `Style/HashFetchChain`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) handles every `fetch` `send`/`csend`: unless
//! the call was ignored (it is a link of a chain already inspected) or its
//! last argument is not a literal `nil` (no arguments counts as non-nil),
//! it walks down the receivers while each is
//! `(call _ :fetch $_ {nil (hash) (send (const {nil? cbase} :Hash) :new)})`,
//! ignoring each link, and reports from the deepest link's selector to the
//! end of the outer call when at least two links matched.
//!
//! Parser shapes this relies on:
//!
//! * A Prism `CallNode` with a literal block is a Parser `block` around the
//!   `send`: as a receiver it ends the chain; as the outer call the offense
//!   ends where the `send` ends ([`super::util::send_range`]).
//! * A block-pass (`fetch(a, &b)`) is an argument in Parser (Prism's
//!   `block`): it is the last argument (non-nil) and counts towards the
//!   two the pattern wants.
//! * `(hash)` is an empty `{}` literal (Prism `HashNode`); a `**{}` or
//!   `k: v` argument is a non-empty hash. `Hash.new` is a plain `.`/`::`
//!   send without arguments or block on `Hash`/`::Hash`.
//! * A receiverless `fetch(a, nil)` link ends the chain without error
//!   (`diggable?(nil)` is nil).
//! * Parser visits a call before its receiver, as this pre-order walk does,
//!   so ignored links are skipped exactly as `ignored_node?` skips them.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/HashFetchChain";

pub const COP: super::Cop = super::Cop {
    native: Some(&HashFetchChain),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A: spec corpus (29 offenses), 5 repos src+default (discourse 1), edge files (67 offenses) at TargetRubyVersion 2.2 (cop off), 2.7, 3.3 and 3.4: csend chains, numblock/itblock and do-blocks on links, block-pass/splat/kwsplat/`**{}`/`k: v` defaults, Hash.new/::Hash.new/Hash::new/Foo::Hash.new/Hash&.new/Hash.new {}, parenthesized nil/receivers, receiverless and super receivers, multi-line chains with comments, heredoc args, CRLF, multibyte, Latin-1/Shift_JIS, nested chains in arguments. No config options. Fixed: a chain nested in another chain's arguments clobbers under -A; the cop error now names the visited send's start, as upstream. Binary file: offenses and -A output match; upstream's formatters crash on the invalid-UTF-8 message, native prints it lossily.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct HashFetchChain;

struct Configured;

impl super::NativeCop for HashFetchChain {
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

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: &file.source.raw,
            source: Some(file.source),
            ignored: HashSet::new(),
            offenses: vec![],
        };
        v.walk(file.nodes());
        v.offenses
    }
}

/// The offenses for a parsed file whose source is `src`.
#[cfg(test)]
pub fn check(src: &[u8], root: &Node<'_>) -> Vec<Offense> {
    let nodes = super::nodes::NodeIndex::build(root);
    let mut v = Checker {
        src,
        source: None,
        ignored: HashSet::new(),
        offenses: vec![],
    };
    v.walk(&nodes);
    v.offenses
}

struct Checker<'s> {
    src: &'s [u8],
    /// The file, for `Node#source` as Parser's buffer holds it (UTF-8, LF).
    source: Option<&'s crate::source::SourceFile>,
    /// Selector starts of the ignored `fetch` calls (`ignore_node`).
    ignored: HashSet<usize>,
    offenses: Vec<Offense>,
}

/// The call's Parser arguments: Prism's arguments plus a block-pass.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    args.extend(
        call.block()
            .filter(|b| b.as_block_argument_node().is_some()),
    );
    args
}

/// `(send (const {nil? cbase} :Hash) :new)`.
fn is_hash_new(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    !call.is_safe_navigation()
        && call.name().as_slice() == b"new"
        && call.arguments().is_none()
        && call.block().is_none()
        && call
            .receiver()
            .is_some_and(|r| super::util::is_global_const(&r, &[b"Hash"]))
}

/// `diggable?`: the captured first argument of a matching link.
fn diggable<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if call.name().as_slice() != b"fetch" {
        return None;
    }
    let mut args = parser_args(call);
    if args.len() != 2 {
        return None;
    }
    let default = args.pop()?;
    let ok = default.as_nil_node().is_some()
        || default
            .as_hash_node()
            .is_some_and(|h| h.elements().iter().next().is_none())
        || is_hash_new(&default);
    ok.then(|| args.pop()).flatten()
}

impl Checker<'_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        let Some(sel) = node.message_loc() else {
            return;
        };
        if self.ignored.contains(&(sel.start() as usize)) {
            return;
        }
        // last_fetch_non_nil?
        if !parser_args(node)
            .last()
            .is_some_and(|a| a.as_nil_node().is_some())
        {
            return;
        }
        // inspect_chain
        let mut arguments = vec![];
        let mut last_selector = None;
        let mut cur = node.as_node().as_call_node();
        while let Some(call) = cur {
            let Some(arg) = diggable(&call) else {
                break;
            };
            let s = call.message_loc().map(|m| m.start() as usize);
            if let Some(s) = s {
                self.ignored.insert(s);
            }
            last_selector = s;
            arguments.push(arg);
            // A receiver with a literal block is a Parser `block`: no link.
            cur = call
                .receiver()
                .and_then(|r| r.as_call_node())
                .filter(|r| super::util::literal_block(r).is_none());
        }
        let Some(begin) = last_selector else {
            return;
        };
        if arguments.len() < 2 {
            return;
        }
        arguments.reverse();
        // `Node#source`: the buffer text (transcoded to UTF-8, CRLF as LF),
        // which is also what the corrected file is written in.
        let mut replacement = b"dig(".to_vec();
        for (i, a) in arguments.iter().enumerate() {
            if i > 0 {
                replacement.extend_from_slice(b", ");
            }
            let (b, e) = (a.location().start() as usize, a.location().end() as usize);
            match self.source {
                Some(src) => src.buffer_bytes(b, e, &mut replacement),
                None => replacement.extend_from_slice(&self.src[b..e]),
            }
        }
        replacement.push(b')');
        let shown = String::from_utf8_lossy(&replacement).into_owned();
        let end = super::util::send_range(node).1;
        let mut offense = super::util::offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `{shown}` instead."),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        );
        // A chain inside another chain's arguments clobbers its correction:
        // upstream's `add_offense` raises in `on_send(node)`, and the error
        // names the visited send's position (its receiver's start).
        offense.visited_at = Some(node.location().start() as usize);
        self.offenses.push(offense);
    }
}

impl Checker<'_> {
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        for (_, node) in nodes.calls() {
            if node.name().as_slice() == b"fetch" {
                self.on_send(&node);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &result.node())
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    fn ranges(src: &str) -> Vec<String> {
        run(src).into_iter().map(|(r, _)| r).collect()
    }

    #[test]
    fn flags_chains() {
        assert_eq!(
            run("h.fetch(:a, nil).fetch(:b, nil)"),
            vec![(
                "fetch(:a, nil).fetch(:b, nil)".to_string(),
                "Use `dig(:a, :b)` instead.".to_string()
            )]
        );
        assert_eq!(
            ranges("fetch(:a, nil).fetch(:b, nil)"),
            vec!["fetch(:a, nil).fetch(:b, nil)"]
        );
        assert_eq!(
            ranges("x.fetch(:a, nil).fetch(:b, nil) { }"),
            vec!["fetch(:a, nil).fetch(:b, nil)"]
        );
        assert_eq!(
            ranges("x&.fetch(:a, {})&.fetch(:b, Hash.new).fetch(:c, nil)"),
            vec!["fetch(:a, {})&.fetch(:b, Hash.new).fetch(:c, nil)"]
        );
        assert_eq!(
            ranges("x.fetch(:a, nil).fetch(:b, nil).fetch(:c, 1)"),
            vec!["fetch(:a, nil).fetch(:b, nil)"]
        );
        assert_eq!(
            ranges("x.fetch(a, ::Hash::new()).fetch b, nil"),
            vec!["fetch(a, ::Hash::new()).fetch b, nil"]
        );
    }

    #[test]
    fn ignores_non_chains() {
        assert!(ranges("x.fetch(:a, nil) { }.fetch(:b, nil)").is_empty());
        assert_eq!(
            ranges("x.fetch(:a, nil).fetch(:b, nil) do end.fetch(:c, nil)"),
            vec!["fetch(:a, nil).fetch(:b, nil)"]
        );
        assert!(ranges("x.fetch(:a, nil).fetch(:b, {})").is_empty());
        assert!(ranges("(x.fetch(a, nil)).fetch(b, nil)").is_empty());
        assert!(ranges("x.fetch(a, &nil).fetch(b, nil)").is_empty());
        assert!(ranges("x.fetch(a, Hash&.new).fetch(b, nil)").is_empty());
        assert!(ranges("x.fetch(a, Hash.new {}).fetch(b, nil)").is_empty());
        assert!(ranges("x.fetch(a, **{}).fetch(b, nil)").is_empty());
        assert!(ranges("x.fetch(a, nil).fetch(b, c, nil)").is_empty());
    }
}
