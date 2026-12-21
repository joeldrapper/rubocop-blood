//! `Style/AutoResourceCleanup`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (no `csend` alias),
//! `(send (const {nil? cbase} {:File :Tempfile}) :open ...)` and skips it
//! when `cleanup?`: the send has a block argument, or it has a parent that
//! is a `block` or is not an `lvasgn`. So it reports exactly the sends that
//! either have no parent at all (the whole file is the one call) or are the
//! direct value of an `lvasgn`. There is no configuration and no
//! autocorrect.
//!
//! Parser shapes over Prism:
//!
//! * The send is a non-safe-navigation `CallNode` named `open` whose
//!   receiver is a `ConstantReadNode` or a parentless `ConstantPathNode`.
//! * With a literal block (any flavour) the send's parent is the Parser
//!   `block`/`numblock`/`itblock`, never the `lvasgn`; with a `&blk` the
//!   send has a block argument. Either way it is skipped, so only calls
//!   without a Prism `block` count.
//! * An `lvasgn` is a `LocalVariableWriteNode`; its value must be the call
//!   itself (a parenthesized value is a Parser `begin`, a rescue modifier a
//!   `rescue`, and op-assigns are `op_asgn`/`or_asgn`/`and_asgn`).
//! * A send without a parent is the AST root: a program whose statements
//!   are just that one call.
//!
//! The message quotes the source from the receiver's start to the
//! selector's end, as buffer text.

use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::Node;

pub const COP_NAME: &str = "Style/AutoResourceCleanup";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AutoResourceCleanup),
    notes: "Verified: 0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture",
};

pub struct AutoResourceCleanup;

struct Cfg;

impl super::NativeCop for AutoResourceCleanup {
    fn name(&self) -> &'static str {
        COP_NAME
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
            source: file.source,
            offenses: vec![],
        };
        let root = file.parse.node();
        if let Some(program) = root.as_program_node() {
            let body = program.statements().body();
            if body.len() == 1
                && let Some(only) = body.iter().next()
            {
                w.check(&only);
            }
        }
        w.on_lvasgns(file.nodes());
        w.offenses
    }
}

struct Walker<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// The old walk's `visit_local_variable_write_node`.
    fn on_lvasgns(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        for (_, node) in nodes.of(super::nodes::Kind::LocalVariableWriteNode) {
            self.check(&node.as_local_variable_write_node().unwrap().value());
        }
    }

    /// Reports `node` if it is a `File.open`/`Tempfile.open` send without a
    /// block; the caller has checked its Parser parent.
    fn check(&mut self, node: &Node<'_>) {
        let Some(call) = node.as_call_node() else {
            return;
        };
        if call.is_safe_navigation() || call.name().as_slice() != b"open" || call.block().is_some()
        {
            return;
        }
        let Some(recv) = call.receiver() else {
            return;
        };
        if !is_global_const(&recv, &[b"File", b"Tempfile"]) {
            return;
        }
        let Some(sel) = call.message_loc() else {
            return;
        };
        let current = self
            .source
            .text(recv.location().start() as usize, sel.end() as usize);
        let msg = format!("Use the block version of `{current}`.");
        let loc = call.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            msg,
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn msgs(src: &str) -> Vec<(usize, usize, String)> {
        let source =
            SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let mut w = Walker {
            source: &source,
            offenses: vec![],
        };
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let body = program.statements().body();
        if body.len() == 1 {
            w.check(&body.iter().next().unwrap());
        }
        w.on_lvasgns(&super::super::nodes::NodeIndex::build(&root));
        w.offenses
            .into_iter()
            .map(|o| (o.begin, o.end, o.message))
            .collect()
    }

    #[test]
    fn lvasgn_and_root() {
        assert_eq!(
            msgs("f = ::File.open('x')\n"),
            vec![(4, 20, "Use the block version of `::File.open`.".into())]
        );
        assert_eq!(
            msgs("Tempfile::open 'x'"),
            vec![(0, 18, "Use the block version of `Tempfile::open`.".into())]
        );
        assert!(msgs("File.open('x')\nfoo").is_empty());
        assert!(msgs("f = File.open('x') { |f| f }").is_empty());
        assert!(msgs("f = File.open('x', &b)").is_empty());
        assert!(msgs("f = (File.open('x'))").is_empty());
        assert!(msgs("f = File&.open('x')").is_empty());
        assert!(msgs("f ||= File.open('x')").is_empty());
        assert!(msgs("f = Foo::File.open('x')").is_empty());
    }
}
