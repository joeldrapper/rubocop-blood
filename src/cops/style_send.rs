//! `Style/Send`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports every Parser `send`/`csend` named
//! `send` (`RESTRICT_ON_SEND`, `alias on_csend on_send`) that has
//! arguments, at its selector. Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode named `send` (`&.` only changes the
//!   flag); with or without a receiver.
//! * Parser's arguments include a block-pass (`&blk`, `&`), which Prism keeps
//!   in `block` (`util::has_parser_args`); `...` and `*`/`**` forwarding are
//!   arguments in both.
//! * A literal block wraps the send in Parser, but the send is still visited
//!   and its selector is unchanged.
//! * Attribute writes (`foo.send = x`) are sends of `send=`, and op-assigns
//!   (`foo.send ||= x`) read `send` without arguments: neither is reported.
//!
//! No options and no autocorrection (upstream has no corrector).

use super::nodes::NodeIndex;
use super::util::{has_parser_args, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::CallNode;

pub const COP_NAME: &str = "Style/Send";

const MSG: &str = "Prefer `Object#__send__` or `Object#public_send` to `send`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StyleSend),
    notes: "0 diffs: spec corpus, 10 corpus variants, TargetRubyVersion 2.7/3.2/3.4 (Parser gem and Prism translation), fixtures for receiver/no receiver, `&.send`, `::send`, empty parens, block-pass (`&b`, anonymous `&`), `...`/`*`/`**` forwarding, keyword/splat/heredoc args, literal/numbered/`it` blocks, `send=`/op-assign/masgn/rescue/for targets, index on `send`, nested sends, interpolation, `=~` match-with-lvasgn, multi-line dot chains, disable directives, CRLF, BOM, tabs, multibyte, `__END__`, ISO-8859-1, Shift_JIS. No options; no autocorrect upstream.",
};

pub struct StyleSend;

struct Configured;

impl super::NativeCop for StyleSend {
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
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.nodes())
    }
}

fn check(nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    for (_, node) in nodes.calls() {
        v.on_send(&node);
    }
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
}

impl Checker {
    fn on_send(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() == b"send"
            && has_parser_args(node)
            && let Some(selector) = node.message_loc()
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                selector.start() as usize,
                selector.end() as usize,
                None,
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize)> {
        let parse = ruby_prism::parse(src.as_bytes());
        check(&NodeIndex::build(&parse.node()))
            .into_iter()
            .map(|o| (o.begin, o.end))
            .collect()
    }

    #[test]
    fn registers_sends_with_arguments() {
        assert_eq!(run("Foo.send(bar)"), vec![(4, 8)]);
        assert_eq!(run("Foo&.send(bar)"), vec![(5, 9)]);
        assert_eq!(run("send :bar"), vec![(0, 4)]);
        assert_eq!(run("a.send(&b)"), vec![(2, 6)]);
        assert_eq!(run("def f(...) = a.send(...)"), vec![(15, 19)]);
        assert_eq!(run("a.send(:x) { }"), vec![(2, 6)]);
        assert_eq!(run("a.send(b.send(c))"), vec![(2, 6), (9, 13)]);
    }

    #[test]
    fn ignores_other_shapes() {
        for src in [
            "Foo.send",
            "Foo&.send",
            "a.send { }",
            "a.send = 1",
            "a.send ||= 1",
            "a.__send__(:x)",
            "a.public_send(:x)",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }
}
