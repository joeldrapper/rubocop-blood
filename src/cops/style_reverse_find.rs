//! `Style/ReverseFind`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_send`/`on_csend` (`RESTRICT_ON_SEND`
//! `find`/`detect`) matches
//! `(call (call _ {:reverse :reverse_each}) {:find :detect} (block_pass sym)?)`:
//!
//! - the outer call has no Parser arguments, or exactly one `&:sym` (a Prism
//!   `BlockArgumentNode` around a `SymbolNode`; `&:"a#{b}"` is a `dsym`, bare
//!   `&` has no child). A literal block wraps the `send` in Parser, so it does
//!   not count as an argument;
//! - its receiver is a Parser `send`/`csend` named `reverse`/`reverse_each`
//!   with any receiver (none too) and no arguments. A literal block there makes
//!   the receiver a Parser `block`, so it does not match; `&blk` is an
//!   argument.
//!
//! Parser also visits the `send` target of `||=`/`&&=`/`op=` on an attribute
//! (`a.reverse.find ||= x`), which Prism has as `Call{Or,And,Operator}WriteNode`.
//!
//! The offense and the correction (`corrector.replace` with `rfind`) cover
//! the inner selector through the outer selector, so anything between them
//! (the dot, newlines, comments) is replaced too, as upstream does. The
//! minimum target Ruby (4.0) is applied by the runner.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, Location, Node, Visit,
};

pub const COP_NAME: &str = "Style/ReverseFind";
const MSG: &str = "Use `rfind` instead.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ReverseFind),
    notes: "0 diffs: spec corpus; src/default corpus; TargetRubyVersion 3.4/4.0/4.1, \
            AutoCorrect false + Severity on rails, discourse and edge cases (&., _1/it, \
            &:sym/&blk/&nil/&, op-assign, CRLF/BOM, tabs, heredocs, multibyte, Latin-1, \
            __END__); -a/-A difftest and edge cases",
};

pub struct ReverseFind;

struct Configured;

impl super::NativeCop for ReverseFind {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node())
    }
}

fn check(root: &Node<'_>) -> Vec<Offense> {
    let mut v = Visitor { offenses: vec![] };
    v.visit(root);
    v.offenses
}

struct Visitor {
    offenses: Vec<Offense>,
}

/// `(call _ {:reverse :reverse_each})`: the inner call's selector.
fn reverse_selector<'pr>(receiver: Option<Node<'pr>>) -> Option<Location<'pr>> {
    let inner = receiver?.as_call_node()?;
    if !matches!(inner.name().as_slice(), b"reverse" | b"reverse_each")
        || inner.arguments().is_some()
        || inner.block().is_some()
    {
        return None;
    }
    inner.message_loc()
}

fn is_find(name: &[u8]) -> bool {
    matches!(name, b"find" | b"detect")
}

impl Visitor {
    fn on_call(&mut self, call: &CallNode<'_>) {
        if !is_find(call.name().as_slice()) || call.arguments().is_some() {
            return;
        }
        if let Some(block) = call.block()
            && let Some(pass) = block.as_block_argument_node()
            && !pass
                .expression()
                .is_some_and(|e| e.as_symbol_node().is_some())
        {
            return;
        }
        self.report(reverse_selector(call.receiver()), call.message_loc());
    }

    fn report(&mut self, inner: Option<Location<'_>>, outer: Option<Location<'_>>) {
        let (Some(inner), Some(outer)) = (inner, outer) else {
            return;
        };
        let (begin, end) = (inner.start() as usize, outer.end() as usize);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: b"rfind".to_vec(),
                replacement_json: None,
            }]),
        ));
    }
}

impl<'pr> Visit<'pr> for Visitor {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        if is_find(node.read_name().as_slice()) {
            self.report(reverse_selector(node.receiver()), node.message_loc());
        }
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        if is_find(node.read_name().as_slice()) {
            self.report(reverse_selector(node.receiver()), node.message_loc());
        }
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        if is_find(node.read_name().as_slice()) {
            self.report(reverse_selector(node.receiver()), node.message_loc());
        }
        ruby_prism::visit_call_operator_write_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize)> {
        let parse = ruby_prism::parse(src.as_bytes());
        check(&parse.node())
            .into_iter()
            .map(|o| (o.begin, o.end))
            .collect()
    }

    #[test]
    fn registers_reverse_find() {
        assert_eq!(run("a.reverse.find { |x| x }"), vec![(2, 14)]);
        assert_eq!(run("a&.reverse&.detect(&:even?)"), vec![(3, 18)]);
        assert_eq!(run("reverse_each.find"), vec![(0, 17)]);
        assert_eq!(run("a.reverse().find()"), vec![(2, 16)]);
        assert_eq!(run("a.reverse.find ||= 1"), vec![(2, 14)]);
        assert_eq!(run("a.reverse.find += 1"), vec![(2, 14)]);
    }

    #[test]
    fn ignores_other_shapes() {
        for src in [
            "a.reverse.find(1)",
            "a.reverse.find(&b)",
            "a.reverse.find(&:\"a#{b}\")",
            "a.reverse(1).find",
            "a.reverse { }.find",
            "a.reverse(&b).find",
            "a.sort.find",
            "a.reverse.select",
            "reverse = 1; reverse.find",
            "a.reverse.find = 1",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }
}
