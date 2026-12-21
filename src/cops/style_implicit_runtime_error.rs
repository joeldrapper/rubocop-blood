//! `Style/ImplicitRuntimeError`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(send nil? ${:raise :fail} {str dstr})`
//! in `on_send` (no `on_csend`: a `csend` always has a receiver) and reports
//! the whole send node. Parser-vs-Prism mapping:
//!
//! * `send nil?` = a Prism CallNode without receiver (so `self.raise 'x'`,
//!   `Kernel.raise 'x'` and `&.raise` never match).
//! * Exactly one Parser argument: Prism's `arguments` has one node and there
//!   is no block-pass (`raise 'x', &b` has two arguments in Parser). A
//!   literal block wraps the send in Parser; the send still matches and its
//!   range excludes the block (`util::send_range`).
//! * `str` = StringNode (quotes, `%q`/`%Q`/`%()`, `?a`, plain heredocs) and
//!   SourceFileNode (`__FILE__` is `str` with Parser's default
//!   `emit_file_line_as_literals`); `dstr` = InterpolatedStringNode
//!   (interpolation, adjacent literals `'a' 'b'`, multi-line heredocs). A
//!   parenthesised argument (`raise ('x')`) is a `begin` in Parser and a
//!   ParenthesesNode in Prism: neither matches.
//!
//! No options and no autocorrection.

use super::nodes::NodeIndex;
use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::CallNode;

pub const COP_NAME: &str = "Style/ImplicitRuntimeError";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StyleImplicitRuntimeError),
    notes: "0 diffs: spec corpus, 10 corpus variants, TargetRubyVersion 2.7/3.3/3.4/4.0 \
            (Parser and Prism translation) on 2 repos + fixtures: str/dstr/%q/%Q/%()/?c/__FILE__, \
            plain/squiggly/interpolated/empty heredocs, adjacent and `\\`-continued literals, \
            parenthesised arg, trailing comma, block-pass incl. anonymous `&`, splat/kwargs/`...` \
            forwarding, extra args, blocks/numblock/itblock, self./Kernel./Kernel::/csend receivers, \
            modifiers/rescue modifier, nested raise in interpolation, disable directives, CRLF, BOM, \
            tabs, __END__, multibyte, binary and ISO-8859-1 encodings; no options, no autocorrect upstream",
};

pub struct StyleImplicitRuntimeError;

struct Configured;

impl super::NativeCop for StyleImplicitRuntimeError {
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
    for (_, call) in nodes.calls() {
        v.on_send(&call);
    }
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
}

/// The `raise`/`fail` method name when `call` matches upstream's pattern.
fn implicit_runtime_error(call: &CallNode<'_>) -> Option<&'static str> {
    if call.receiver().is_some() {
        return None;
    }
    let method = match call.name().as_slice() {
        b"raise" => "raise",
        b"fail" => "fail",
        _ => return None,
    };
    if call
        .block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return None;
    }
    let args = call.arguments()?.arguments();
    if args.len() != 1 {
        return None;
    }
    let arg = args.iter().next()?;
    let string = arg.as_string_node().is_some()
        || arg.as_interpolated_string_node().is_some()
        || arg.as_source_file_node().is_some();
    string.then_some(method)
}

impl Checker {
    fn on_send(&mut self, node: &CallNode<'_>) {
        if let Some(method) = implicit_runtime_error(node) {
            let (begin, end) = send_range(node);
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                format!(
                    "Use `{method}` with an explicit exception class and message, rather than just a message."
                ),
                begin,
                end,
                None,
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let parse = ruby_prism::parse(src.as_bytes());
        check(&NodeIndex::build(&parse.node()))
            .into_iter()
            .map(|o| (o.begin, o.end, o.message))
            .collect()
    }

    fn ranges(src: &str) -> Vec<(usize, usize)> {
        run(src).into_iter().map(|(b, e, _)| (b, e)).collect()
    }

    #[test]
    fn registers_raise_and_fail_with_a_string() {
        let r = run("raise 'message'");
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].0, r[0].1), (0, 15));
        assert!(r[0].2.starts_with("Use `raise` with"));
        assert!(run("fail 'm'")[0].2.starts_with("Use `fail` with"));
        assert_eq!(ranges("raise 'a' \\\n  'b'"), vec![(0, 17)]);
        assert_eq!(ranges("raise \"#{x}\""), vec![(0, 12)]);
        assert_eq!(ranges("raise('x') { }"), vec![(0, 10)]);
        assert_eq!(ranges("raise 'x' do end"), vec![(0, 9)]);
        assert_eq!(ranges("raise <<~E\n  a\nE\n"), vec![(0, 10)]);
        assert_eq!(ranges("fail __FILE__"), vec![(0, 13)]);
        assert_eq!(ranges("raise ?a"), vec![(0, 8)]);
    }

    #[test]
    fn ignores_other_shapes() {
        for src in [
            "raise",
            "fail",
            "raise Foo, 'x'",
            "raise 'x', &b",
            "raise ('x')",
            "raise :x",
            "raise `x`",
            "self.raise 'x'",
            "Kernel.raise 'x'",
            "a&.raise 'x'",
            "raise x",
            "warn 'x'",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }
}
