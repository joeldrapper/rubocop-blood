//! `Style/TimeNow`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags `(call (const {nil? cbase} :Time) :new)`
//! (no arguments) and replaces the selector through the end of the `send`
//! (`new`, `new()`) with `now`.
//!
//! Parser node shapes this relies on:
//!
//! * A call with a literal block is the `send_node` of a `block` node: the
//!   `send` has no arguments and ends before the block. A block-pass
//!   (`Time.new(&b)`) is an argument in Parser, Prism's `block`.
//! * `Time.new += 1`, `||=`, `&&=` are `op_asgn`/`or_asgn`/`and_asgn` around a
//!   `(send (const nil :Time) :new)`, which the commissioner visits too
//!   (Prism's `Call{Operator,Or,And}WriteNode`); the `send` ends at its
//!   selector.
//! * `Time.new, x = ...` targets `new=`, never `new`.

use super::nodes::{Kind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, Location, Node,
};

pub const COP_NAME: &str = "Style/TimeNow";

const MSG: &str = "Prefer `Time.now` over `Time.new` to retrieve the current time.";

pub const COP: super::Cop = super::Cop {
    native: Some(&TimeNow),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest, -a/-A (corpus + spec mini corpus); no options; fixtures at TargetRubyVersion 2.6/3.4 with -a/-A: &., ::Time, Time::new, Foo::Time, new(), multiline dot, blocks incl. _1/it, block-pass, op/or/and-asgn, index/multi-assign targets, .(), dstr/xstr/heredoc interpolation, %w, `new ()`, endless def, lambda, rescue modifier, disable directive, CRLF, Latin-1; pending enablement with/without NewCops",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct TimeNow;

struct Configured;

impl super::NativeCop for TimeNow {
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
        check(file.nodes())
    }
}

fn check(nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut finder = Finder { offenses: vec![] };
    for id in nodes.ids_of_any(&[
        Kind::CallNode,
        Kind::CallOperatorWriteNode,
        Kind::CallOrWriteNode,
        Kind::CallAndWriteNode,
    ]) {
        match nodes.node(id) {
            n @ Node::CallNode { .. } => finder.on_call_node(&n.as_call_node().unwrap()),
            n @ Node::CallOperatorWriteNode { .. } => {
                finder.on_call_operator_write_node(&n.as_call_operator_write_node().unwrap())
            }
            n @ Node::CallOrWriteNode { .. } => {
                finder.on_call_or_write_node(&n.as_call_or_write_node().unwrap())
            }
            n => finder.on_call_and_write_node(&n.as_call_and_write_node().unwrap()),
        }
    }
    finder.offenses
}

struct Finder {
    offenses: Vec<Offense>,
}

impl Finder {
    /// `on_send` for a `send`/`csend` spanning `begin..end`, with no
    /// arguments, whose selector is `selector`.
    fn check(
        &mut self,
        receiver: Option<Node<'_>>,
        name: &[u8],
        selector: Option<Location<'_>>,
        begin: usize,
        end: usize,
    ) {
        if name != b"new" {
            return;
        }
        let Some(receiver) = receiver else { return };
        if !super::util::is_global_const(&receiver, &[b"Time"]) {
            return;
        }
        let Some(selector) = selector else { return };
        let sel = selector.start() as usize;
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin: sel,
                end,
                replacement: b"now".to_vec(),
                replacement_json: None,
            }]),
        ));
    }

    fn check_write(
        &mut self,
        receiver: Option<Node<'_>>,
        name: &[u8],
        selector: Option<Location<'_>>,
    ) {
        let (Some(r), Some(s)) = (&receiver, &selector) else {
            return;
        };
        let (begin, end) = (r.location().start() as usize, s.end() as usize);
        self.check(receiver, name, selector, begin, end);
    }
}

impl Finder {
    fn on_call_node(&mut self, node: &CallNode<'_>) {
        if !super::util::has_parser_args(node) {
            let (begin, end) = super::util::send_range(node);
            self.check(
                node.receiver(),
                node.name().as_slice(),
                node.message_loc(),
                begin,
                end,
            );
        }
    }

    fn on_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'_>) {
        self.check_write(
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }

    fn on_call_or_write_node(&mut self, node: &CallOrWriteNode<'_>) {
        self.check_write(
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }

    fn on_call_and_write_node(&mut self, node: &CallAndWriteNode<'_>) {
        self.check_write(
            node.receiver(),
            node.read_name().as_slice(),
            node.message_loc(),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs: Vec<_> = check(&NodeIndex::build(&result.node()))
            .into_iter()
            .map(|o| {
                let mut s = src.as_bytes().to_vec();
                let e = &o.edits[0];
                s.splice(e.begin..e.end, e.replacement.iter().copied());
                (o.begin, o.end, String::from_utf8(s).unwrap())
            })
            .collect();
        offs.sort();
        offs
    }

    #[test]
    fn flags_time_new() {
        assert_eq!(run("Time.new"), vec![(0, 8, "Time.now".into())]);
        assert_eq!(run("::Time.new()"), vec![(0, 12, "::Time.now".into())]);
        assert_eq!(run("Time&.new"), vec![(0, 9, "Time&.now".into())]);
        assert_eq!(run("Time::new"), vec![(0, 9, "Time::now".into())]);
        assert_eq!(run("Time.new { }"), vec![(0, 8, "Time.now { }".into())]);
        assert_eq!(run("Time.new += 1"), vec![(0, 8, "Time.now += 1".into())]);
        assert_eq!(run("Time.new ||= 1"), vec![(0, 8, "Time.now ||= 1".into())]);
        assert_eq!(run("Time.new.to_i"), vec![(0, 8, "Time.now.to_i".into())]);
    }

    #[test]
    fn ignores_other_calls() {
        assert!(run("Time.new(2020)").is_empty());
        assert!(run("Time.new(&b)").is_empty());
        assert!(run("Foo::Time.new").is_empty());
        assert!(run("Time.now").is_empty());
        assert!(run("time.new").is_empty());
        assert!(run("Time.new = 1").is_empty());
        assert!(run("Time.new, a = 1, 2").is_empty());
        assert!(run("Time.new[0] = 1").len() == 1);
    }
}
