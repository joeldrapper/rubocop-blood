//! `Style/ArrayJoin`, matched on Prism's AST.
//!
//! Upstream matches `(send $array :* $str)` in `on_send` (no `on_csend`): a
//! `*` call, not `&.`, on an array literal with exactly one Parser argument
//! (a `&blk` counts) that is a Parser `str` (`__FILE__` too, but not a
//! literal Parser splits into a `dstr`: see
//! `gem_declaration::is_parser_str`). A literal block does not matter: the
//! `send` inside the `block` is still visited. The offense is on the
//! selector; the correction replaces the Parser `send` (without a literal
//! block) with `<array>.join(<str>)`, both from the buffer's source.

use super::bundler_gem_comment::gem_declaration::is_parser_str;
use super::util::send_range;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/ArrayJoin";

const MSG: &str = "Favor `Array#join` over `Array#*`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArrayJoin),
    notes: "Verified: 0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture",
};

pub struct ArrayJoin;

struct Configured;

impl super::NativeCop for ArrayJoin {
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
        check(file.source, &file.parse.node())
    }
}

fn check(source: &SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
}

/// `join_candidate?`: the array receiver and the `str` argument.
fn join_candidate<'pr>(call: &CallNode<'pr>) -> Option<(Node<'pr>, Node<'pr>)> {
    if call.name().as_slice() != b"*" || call.is_safe_navigation() {
        return None;
    }
    let receiver = call.receiver()?;
    receiver.as_array_node()?;
    if call
        .block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return None;
    }
    let mut args = call.arguments()?.arguments().iter();
    let arg = args.next()?;
    if args.next().is_some() || !is_parser_str(&arg) {
        return None;
    }
    Some((receiver, arg))
}

impl Checker<'_> {
    fn on_send(&mut self, call: &CallNode<'_>) {
        let Some((array, arg)) = join_candidate(call) else {
            return;
        };
        let Some(selector) = call.message_loc() else {
            return;
        };
        let (begin, end) = send_range(call);
        let mut replacement = Vec::new();
        let a = array.location();
        self.source
            .buffer_bytes(a.start() as usize, a.end() as usize, &mut replacement);
        replacement.extend_from_slice(b".join(");
        let s = arg.location();
        self.source
            .buffer_bytes(s.start() as usize, s.end() as usize, &mut replacement);
        replacement.push(b')');
        let mut offense = super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            selector.start() as usize,
            selector.end() as usize,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        );
        // Upstream reports a `ClobberingError` from this correction (a
        // nested join under `-a`) at the visited `send`, not the selector.
        offense.visited_at = Some(begin);
        self.offenses.push(offense);
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let source = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        check(&source, &parse.node())
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                assert_eq!(o.message, MSG);
                (
                    o.begin,
                    e.end,
                    String::from_utf8(e.replacement.clone()).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn registers_string_literal_joins() {
        assert_eq!(
            run("%w(foo bar baz) * \",\""),
            vec![(16, 21, "%w(foo bar baz).join(\",\")".to_string())]
        );
        assert_eq!(
            run("[1].*(?a) { }"),
            vec![(4, 9, "[1].join(?a)".to_string())]
        );
        assert_eq!(
            run("[1] * __FILE__"),
            vec![(4, 14, "[1].join(__FILE__)".to_string())]
        );
        assert_eq!(
            run("[1] * <<~X\n  a\nX\n"),
            vec![(4, 10, "[1].join(<<~X)".to_string())]
        );
        assert_eq!(run("[1] * \"a\\\nb\"").len(), 1);
    }

    #[test]
    fn ignores_other_shapes() {
        for src in [
            "%w(foo bar) * 2",
            "foo * \",\"",
            "[1]&.*(\",\")",
            "[1] * \"a#{b}\"",
            "[1] * \"a\" \"b\"",
            "[1] * \"a\nb\"",
            "[1] * 'a\\\nb'",
            "[1] * <<~X\n  a\n  b\nX\n",
            "[1] * <<~X\nX\n",
            "[1] * %q()",
            "[1].*(\",\", &b)",
            "([1]) * \",\"",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }

    #[test]
    fn correction_is_buffer_text() {
        assert_eq!(
            run("[1,\r\n 2] * \",\""),
            vec![(9, 14, "[1,\n 2].join(\",\")".to_string())]
        );
    }
}
