//! `Style/RedundantArrayFlatten`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend` on every `flatten`
//! call and checks its Parser parent against
//! `(call (call !nil? :flatten _?) :join (nil)?)`: the `flatten` call has a
//! receiver and at most one Parser argument (a `&blk` counts), and is the
//! receiver of a `join` call with no arguments or a single literal `nil`.
//! The offense (and the removal) runs from the `flatten` call's dot to its
//! end.
//!
//! In Prism terms the parent is a `CallNode` named `join`, or an op-assign
//! on `join` (`x.flatten.join += y`, `||=`, `&&=`: Parser's
//! `(op_asgn (send (send x :flatten) :join) ...)`, whose `send` has no
//! arguments). A literal block on `join` wraps the `join` send in Parser, so
//! the `flatten` call's parent is still the send; a literal block on
//! `flatten` makes the parent a `block` (no offense); a `&blk` on `join` is
//! an argument (no offense).

use super::nodes::{Kind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Style/RedundantArrayFlatten";

const MSG: &str = "Remove the redundant `flatten`.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantArrayFlatten),
    notes: "0 diffs incl. -a/-A corrections: spec corpus, 5 repos src/default (12 offenses), rubocop spec suite, Safe/SafeAutoCorrect variants (default unsafe, Safe true, SafeAutoCorrect true/false), edge cases at TargetRubyVersion 2.7 and 3.4 (`&.`/`::`, op-assigns on `join`, blocks/numblock/itblock on `flatten` and `join`, `&blk`/splat/forwarded args, `join(nil)`, heredoc args, directives, CRLF, Latin-1, Shift_JIS, binary)",
};

pub struct RedundantArrayFlatten;

struct Configured {
    safe: bool,
}

impl super::NativeCop for RedundantArrayFlatten {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `safe_autocorrect?`: `Safe != false && SafeAutoCorrect != false`.
        let truthy = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: truthy("Safe") && truthy("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.nodes())
            .into_iter()
            .map(|(begin, end)| {
                let mut o = super::util::offense(
                    COP_NAME,
                    Severity::Convention,
                    MSG.to_string(),
                    begin,
                    end,
                    Some(vec![Edit {
                        begin,
                        end,
                        replacement: vec![],
                        replacement_json: None,
                    }]),
                );
                o.correction_safe = self.safe;
                o
            })
            .collect()
    }
}

/// The offense ranges (byte offsets) in a parse.
pub fn check(nodes: &NodeIndex<'_>) -> Vec<(usize, usize)> {
    let mut v = Checker { ranges: vec![] };
    for id in nodes.ids_of_any(&[
        Kind::CallNode,
        Kind::CallOperatorWriteNode,
        Kind::CallOrWriteNode,
        Kind::CallAndWriteNode,
    ]) {
        v.on_node(nodes.node(id));
    }
    v.ranges
}

struct Checker {
    ranges: Vec<(usize, usize)>,
}

impl Checker {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'_>) {
        if let Some(node) = n.as_call_node() {
            if node.name().as_slice() == b"join"
                && join_args_match(&node)
                && let Some(r) = node.receiver()
            {
                self.flatten_receiver(&r);
            }
        } else if let Some(node) = n.as_call_operator_write_node() {
            if node.read_name().as_slice() == b"join"
                && let Some(r) = node.receiver()
            {
                self.flatten_receiver(&r);
            }
        } else if let Some(node) = n.as_call_or_write_node() {
            if node.read_name().as_slice() == b"join"
                && let Some(r) = node.receiver()
            {
                self.flatten_receiver(&r);
            }
        } else if let Some(node) = n.as_call_and_write_node() {
            if node.read_name().as_slice() == b"join"
                && let Some(r) = node.receiver()
            {
                self.flatten_receiver(&r);
            }
        }
    }
}

/// `:join (nil)?`: no Parser arguments (a `&blk` is one), or one literal
/// `nil`.
fn join_args_match(call: &CallNode<'_>) -> bool {
    if call
        .block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return false;
    }
    match call.arguments() {
        None => true,
        Some(a) => {
            let args = a.arguments();
            args.len() == 1 && args.iter().all(|n| n.as_nil_node().is_some())
        }
    }
}

impl Checker {
    /// `(call !nil? :flatten _?)` as the `join` call's receiver.
    fn flatten_receiver(&mut self, node: &Node<'_>) {
        let Some(call) = node.as_call_node() else {
            return;
        };
        if call.name().as_slice() != b"flatten" || call.receiver().is_none() {
            return;
        }
        // A literal block makes the Parser parent a `block`.
        if super::util::literal_block(&call).is_some() {
            return;
        }
        let nargs = call.arguments().map_or(0, |a| a.arguments().len())
            + usize::from(call.block().is_some());
        if nargs > 1 {
            return;
        }
        // `node.loc.dot.begin.join(node.source_range.end)`.
        let Some(dot) = call.call_operator_loc() else {
            return;
        };
        let (_, end) = super::util::send_range(&call);
        self.ranges.push((dot.start() as usize, end));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&NodeIndex::build(&result.node()))
            .into_iter()
            .map(|(b, e)| src[b..e].to_string())
            .collect()
    }

    #[test]
    fn offenses() {
        assert_eq!(run("x.flatten.join"), [".flatten"]);
        assert_eq!(run("x.flatten(1).join"), [".flatten(1)"]);
        assert_eq!(run("x&.flatten&.join(nil)"), ["&.flatten"]);
        assert_eq!(run("x::flatten.join()"), ["::flatten"]);
        assert_eq!(run("x.flatten(&b).join"), [".flatten(&b)"]);
        assert_eq!(run("x.flatten.join { }"), [".flatten"]);
        assert_eq!(run("x.flatten.join ||= y"), [".flatten"]);
        assert_eq!(run("x.flatten.join += y"), [".flatten"]);
        assert_eq!(run("x.flatten.join &&= y"), [".flatten"]);
        assert_eq!(run("nil.flatten.join"), [".flatten"]);
        assert_eq!(run("super.flatten.join"), [".flatten"]);
        assert_eq!(run("x.flatten(*a).join"), [".flatten(*a)"]);
        assert_eq!(run("x.flatten(a: 1, b: 2).join"), [".flatten(a: 1, b: 2)"]);
        assert_eq!(run("x.flatten.join nil"), [".flatten"]);
        assert_eq!(run("x.flatten.join(nil,)"), [".flatten"]);
        assert_eq!(run("x\n  .flatten # c\n  .join"), [".flatten"]);
        assert_eq!(run("x.flatten(\n  1\n).join"), [".flatten(\n  1\n)"]);
        assert_eq!(run("x.flatten.join.flatten.join"), [".flatten", ".flatten"]);
    }

    #[test]
    fn no_offenses() {
        assert!(run("x.join").is_empty());
        assert!(run("flatten.join").is_empty());
        assert!(run("x.flatten(1, 2).join").is_empty());
        assert!(run("x.flatten(a, &b).join").is_empty());
        assert!(run("x.flatten { }.join").is_empty());
        assert!(run("x.flatten.join(',')").is_empty());
        assert!(run("x.flatten.join(&b)").is_empty());
        assert!(run("x.flatten.join = y").is_empty());
        assert!(run("x.flatten.join, y = z").is_empty());
        assert!(run("y.join(x.flatten)").is_empty());
        assert!(run("x.flatten[0]").is_empty());
        assert!(run("x.flatten!.join").is_empty());
        assert!(run("(x.flatten).join").is_empty());
        assert!(run("x.flatten.join(nil, nil)").is_empty());
        assert!(run("x.flatten.join((nil))").is_empty());
        assert!(run("x.flatten.join(*nil)").is_empty());
        assert!(run("x.flatten { _1 }.join").is_empty());
        assert!(run("x.flatten 1 do end.join").is_empty());
    }
}
