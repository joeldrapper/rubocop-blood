//! `Style/UnpackFirst`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend` for `first`, `[]`,
//! `slice` and `at`, and matches
//!
//! ```text
//! {
//!   (call $(call (...) :unpack $(...)) :first)
//!   (call $(call (...) :unpack $(...)) {:[] :slice :at} (int 0))
//! }
//! ```
//!
//! The offense runs from the `unpack` selector to the end of the outer send;
//! the correction removes everything after the `unpack(...)` call through
//! the end of the outer send and replaces the selector with `unpack1` (both
//! `remove` and `replace` are replacements, so they are `edits`). The
//! `minimum_target_ruby_version 2.4` is applied by the runner.
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser `send`/`csend` is a `CallNode`. Parser's arguments include a
//!   `block_pass` (`&b`), which Prism keeps in `CallNode#block` as a
//!   `BlockArgumentNode`: `x.unpack(&b).first` matches (format `&b`), and
//!   `x.unpack(y).first(&b)` does not (the outer call has an argument).
//! * A call with a literal block is a Parser `block` node wrapping the
//!   `send`: the outer call may have one (`on_send` still sees its `send`,
//!   and the range stops before the block, as `util::send_range` does), but
//!   an `unpack` call with one is a `block`, not a `call`, and does not
//!   match.
//! * `(...)` as the `unpack` receiver requires one: a receiverless
//!   `unpack(y).first` does not match.
//! * `(int 0)`: a Prism `IntegerNode` with value 0 (`-0`, `0x0` and `00` are
//!   `(int 0)` in Parser too). Under parser_whitequark a spaced sign folds
//!   into the literal (`[+ 0]`, `.at(- 0)` hold `(int 0)`), where Prism
//!   has a `-@`/`+@` CallNode (`util::signed_numeric`).
//! * The lhs of `x.unpack(y).first ||= 1`, `&&=` and `+=` (Prism's
//!   `Call{Or,And,Operator}WriteNode`) and of `x.unpack(y)[0] ||= 1`
//!   (`Index*WriteNode`) is a plain `send` inside Parser's
//!   `or_asgn`/`and_asgn`/`op_asgn`, so upstream reports and corrects it
//!   (`x.unpack1(y) ||= 1`, an upstream quirk reproduced here). The send
//!   ends at the selector (`first`) or at the closing `]`.
//! * The message quotes `source` from Parser's CRLF-normalized buffer.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, IndexAndWriteNode,
    IndexOperatorWriteNode, IndexOrWriteNode, Node,
};

pub const COP_NAME: &str = "Style/UnpackFirst";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnpackFirst),
    notes: "0 diffs on the spec corpus, 10 real-world trees (own and default config), TargetRubyVersion 2.3 and adversarial inputs (block-pass, op-assign lhs, CRLF, literal blocks); autocorrect -a/-A 0 diffs",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct UnpackFirst;

impl super::NativeCop for UnpackFirst {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No options of its own; `Severity` and `AutoCorrect` are applied by
        // the runner.
        Ok(Box::new(Configured {
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self.whitequark)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    source: &SourceFile,
    nodes: &super::nodes::NodeIndex<'_>,
    whitequark: bool,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        whitequark,
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        super::nodes::Kind::CallNode,
        super::nodes::Kind::CallOrWriteNode,
        super::nodes::Kind::CallAndWriteNode,
        super::nodes::Kind::CallOperatorWriteNode,
        super::nodes::Kind::IndexOrWriteNode,
        super::nodes::Kind::IndexAndWriteNode,
        super::nodes::Kind::IndexOperatorWriteNode,
    ]) {
        let n = nodes.node(id);
        if let Some(n) = n.as_call_node() {
            v.visit_call_node(&n);
        } else if let Some(n) = n.as_call_or_write_node() {
            v.visit_call_or_write_node(&n);
        } else if let Some(n) = n.as_call_and_write_node() {
            v.visit_call_and_write_node(&n);
        } else if let Some(n) = n.as_call_operator_write_node() {
            v.visit_call_operator_write_node(&n);
        } else if let Some(n) = n.as_index_or_write_node() {
            v.visit_index_or_write_node(&n);
        } else if let Some(n) = n.as_index_and_write_node() {
            v.visit_index_and_write_node(&n);
        } else if let Some(n) = n.as_index_operator_write_node() {
            v.visit_index_operator_write_node(&n);
        }
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// Parser's argument list: Prism's arguments, then a block pass.
fn parser_args<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    args.extend(block.filter(|b| b.as_block_argument_node().is_some()));
    args
}

/// `(int 0)`; `whitequark` folds a spaced sign into the literal.
fn is_int_zero(node: &Node<'_>, whitequark: bool) -> bool {
    let folded = node
        .as_call_node()
        .filter(|_| whitequark)
        .and_then(|sign| super::util::signed_numeric(&sign));
    folded
        .as_ref()
        .unwrap_or(node)
        .as_integer_node()
        .is_some_and(|n| n.value().to_u32_digits().1.iter().all(|&d| d == 0))
}

impl Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'_>) {
        let args = parser_args(node.arguments(), node.block());
        let end = super::util::send_range(node).1;
        self.on_send(node.receiver(), node.name().as_slice(), &args, end);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'_>) {
        if let Some(m) = node.message_loc() {
            self.on_send(
                node.receiver(),
                node.read_name().as_slice(),
                &[],
                m.end() as usize,
            );
        }
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'_>) {
        if let Some(m) = node.message_loc() {
            self.on_send(
                node.receiver(),
                node.read_name().as_slice(),
                &[],
                m.end() as usize,
            );
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'_>) {
        if let Some(m) = node.message_loc() {
            self.on_send(
                node.receiver(),
                node.read_name().as_slice(),
                &[],
                m.end() as usize,
            );
        }
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'_>) {
        let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
        let end = node.closing_loc().end() as usize;
        self.on_send(node.receiver(), b"[]", &args, end);
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'_>) {
        let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
        let end = node.closing_loc().end() as usize;
        self.on_send(node.receiver(), b"[]", &args, end);
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'_>) {
        let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
        let end = node.closing_loc().end() as usize;
        self.on_send(node.receiver(), b"[]", &args, end);
    }
}

impl Checker<'_> {
    /// `on_send` for a Parser send with receiver `receiver`, method `name`,
    /// Parser arguments `args`, ending at byte `end`.
    fn on_send(&mut self, receiver: Option<Node<'_>>, name: &[u8], args: &[Node<'_>], end: usize) {
        let first_element = match name {
            b"first" => args.is_empty(),
            b"[]" | b"slice" | b"at" => args.len() == 1 && is_int_zero(&args[0], self.whitequark),
            _ => false,
        };
        if !first_element {
            return;
        }
        let Some(unpack) = receiver.as_ref().and_then(|r| r.as_call_node()) else {
            return;
        };
        if unpack.name().as_slice() != b"unpack"
            || unpack.receiver().is_none()
            || super::util::literal_block(&unpack).is_some()
        {
            return;
        }
        let unpack_args = parser_args(unpack.arguments(), unpack.block());
        let [unpack_arg] = unpack_args.as_slice() else {
            return;
        };
        let Some(selector) = unpack.message_loc() else {
            return;
        };
        let (sel_begin, sel_end) = (selector.start() as usize, selector.end() as usize);
        let unpack_end = super::util::send_range(&unpack).1;

        let arg_loc = unpack_arg.location();
        let format = self
            .source
            .text(arg_loc.start() as usize, arg_loc.end() as usize);
        let current = self.source.text(sel_begin, end);
        let message = format!("Use `unpack1({format})` instead of `{current}`.");

        let edits = vec![
            Edit {
                begin: sel_begin,
                end: sel_end,
                replacement: b"unpack1".to_vec(),
                replacement_json: None,
            },
            Edit {
                begin: unpack_end,
                end,
                replacement: vec![],
                replacement_json: None,
            },
        ];
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            sel_begin,
            end,
            Some(edits),
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, corrected source) for each offense.
    fn run(src: &str) -> Vec<(String, String, String)> {
        run_engine(src, false)
    }

    fn run_engine(src: &str, whitequark: bool) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let nodes = crate::cops::nodes::NodeIndex::build(&result.node());
        let mut offs = check(&file, &nodes, whitequark);
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                let mut edits = o.edits.clone();
                edits.sort_by_key(|e| e.begin);
                for e in edits.iter().rev() {
                    out.splice(e.begin..e.end, e.replacement.iter().copied());
                }
                (
                    src[o.begin..o.end].to_string(),
                    o.message.clone(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn spaced_signs_fold_under_whitequark() {
        let got = run_engine("x.unpack('h*')[+ 0]", true);
        assert_eq!(
            got,
            vec![(
                "unpack('h*')[+ 0]".into(),
                "Use `unpack1('h*')` instead of `unpack('h*')[+ 0]`.".into(),
                "x.unpack1('h*')".into()
            )]
        );
        assert_eq!(run_engine("x.unpack('h*').at(- 0)", true).len(), 1);
        assert!(run("x.unpack('h*').at(- 0)").is_empty());
        assert!(run_engine("x.unpack('h*').at(- -0)", true).is_empty());
    }

    #[test]
    fn registers_and_corrects() {
        let cases = [
            (
                "x.unpack('h*').first",
                "unpack('h*').first",
                "Use `unpack1('h*')` instead of `unpack('h*').first`.",
                "x.unpack1('h*')",
            ),
            (
                "x&.unpack('h*')&.first",
                "unpack('h*')&.first",
                "Use `unpack1('h*')` instead of `unpack('h*')&.first`.",
                "x&.unpack1('h*')",
            ),
            (
                "''.unpack(y)[0]",
                "unpack(y)[0]",
                "Use `unpack1(y)` instead of `unpack(y)[0]`.",
                "''.unpack1(y)",
            ),
            (
                "''.unpack(y).[](0)",
                "unpack(y).[](0)",
                "Use `unpack1(y)` instead of `unpack(y).[](0)`.",
                "''.unpack1(y)",
            ),
            (
                "''.unpack(y).slice(0)",
                "unpack(y).slice(0)",
                "Use `unpack1(y)` instead of `unpack(y).slice(0)`.",
                "''.unpack1(y)",
            ),
            (
                "''.unpack(y).at 0",
                "unpack(y).at 0",
                "Use `unpack1(y)` instead of `unpack(y).at 0`.",
                "''.unpack1(y)",
            ),
            (
                "x.unpack(&b).first",
                "unpack(&b).first",
                "Use `unpack1(&b)` instead of `unpack(&b).first`.",
                "x.unpack1(&b)",
            ),
            (
                "x.unpack(y).first { z }",
                "unpack(y).first",
                "Use `unpack1(y)` instead of `unpack(y).first`.",
                "x.unpack1(y) { z }",
            ),
            (
                "x.unpack(y)[0] ||= 1",
                "unpack(y)[0]",
                "Use `unpack1(y)` instead of `unpack(y)[0]`.",
                "x.unpack1(y) ||= 1",
            ),
            (
                "x.unpack(y).first += 1",
                "unpack(y).first",
                "Use `unpack1(y)` instead of `unpack(y).first`.",
                "x.unpack1(y) += 1",
            ),
        ];
        for (src, range, msg, corrected) in cases {
            assert_eq!(
                run(src),
                [(range.into(), msg.into(), corrected.into())],
                "{src}"
            );
        }
    }

    #[test]
    fn accepts() {
        for src in [
            "x.unpack1(y)",
            "''.unpack('h*')[1]",
            "unpack(y).first",
            "x.unpack(y).first(1)",
            "x.unpack(y).first(&b)",
            "x.unpack(y, z).first",
            "x.unpack.first",
            "x.unpack(y) { }.first",
            "x.unpack(y)[0.0]",
            "x.unpack(y)[0] = 1",
            "x.unpack(y).fetch(0)",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }
}
