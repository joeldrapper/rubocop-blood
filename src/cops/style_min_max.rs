//! `Style/MinMax`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_array` and `on_return` with
//! `({array return} (send [$_receiver !nil?] :min) (send [$_receiver !nil?] :max))`:
//! exactly two children, a `min` then a `max` call (plain `send`: no `&.`, no
//! arguments, no block pass, no literal block) on receivers that are equal
//! Parser nodes (`_receiver` unifies with `==`). In Prism terms:
//!
//! * A Parser `array` is an `ArrayNode` (bracketed or the implicit one on the
//!   right of `a = x, y`, `a, b = x, y`, `a.b = x, y`), and also the
//!   exception list of a `rescue` clause, which Prism keeps as
//!   `RescueNode#exceptions` (quirk: `rescue foo.min, foo.max` is an offense,
//!   corrected to `rescue foo.minmax`). Its range then runs from the first
//!   exception to the last, as Parser's bracketless `array` does.
//! * A Parser `return` with two children is a `ReturnNode` with two
//!   arguments (`return [a, b]` is a `return` of one `array`, handled as the
//!   array). `next`/`break`/`yield` with two values are not checked.
//! * The offense is the array's range, or for `return` the first argument
//!   joined with the last. The message quotes the min receiver's and the
//!   offender's `source` (CRLF as LF); the correction replaces the offender
//!   with `"#{receiver.source}.minmax"`.

use super::util::ParserEq;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/MinMax";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&MinMax),
    notes: "0 diffs on the spec corpus and the corpus, autocorrect included; quirk reproduced: a `rescue a.min, a.max` exception list (a Parser `array`) is an offense",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MinMax;

impl super::NativeCop for MinMax {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let eq = ParserEq {
            src: &file.source.raw,
            file_path: Some(file.path.as_os_str().as_bytes()),
            fold_signed_numeric: whitequark,
            legacy_static_regexp: false,
            // `==` compares the nodes as they are after the dedent.
            stale_heredoc_hash: false,
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
        };
        check(file.source, &file.parse.node(), &eq)
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, root: &Node<'_>, eq: &ParserEq<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        eq,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    eq: &'a ParserEq<'a>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        let loc = node.location();
        let children: Vec<Node<'pr>> = node.elements().iter().collect();
        self.candidate(&children, loc.start() as usize, loc.end() as usize);
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        // Parser's `resbody` holds the exceptions as a bracketless `array`.
        let children: Vec<Node<'pr>> = node.exceptions().iter().collect();
        if let (Some(first), Some(last)) = (children.first(), children.last()) {
            let (b, e) = (
                first.location().start() as usize,
                last.location().end() as usize,
            );
            self.candidate(&children, b, e);
        }
        ruby_prism::visit_rescue_node(self, node);
    }

    fn visit_return_node(&mut self, node: &ruby_prism::ReturnNode<'pr>) {
        let children: Vec<Node<'pr>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let (Some(first), Some(last)) = (children.first(), children.last()) {
            // `argument_range`: the first child joined with the last.
            let (b, e) = (
                first.location().start() as usize,
                last.location().end() as usize,
            );
            self.candidate(&children, b, e);
        }
        ruby_prism::visit_return_node(self, node);
    }
}

/// `(send [$_receiver !nil?] <name>)`: a plain call of `name` with a
/// receiver and no Parser arguments (a `&blk` counts) and no literal block.
fn plain_send<'pr>(node: &Node<'pr>, name: &[u8]) -> Option<Node<'pr>> {
    let call: CallNode<'pr> = node.as_call_node()?;
    if call.name().as_slice() != name
        || call.is_safe_navigation()
        || call.arguments().is_some()
        || call.block().is_some()
    {
        return None;
    }
    call.receiver()
}

impl Checker<'_> {
    fn candidate(&mut self, children: &[Node<'_>], begin: usize, end: usize) {
        let [min, max] = children else {
            return;
        };
        let (Some(receiver), Some(other)) = (plain_send(min, b"min"), plain_send(max, b"max"))
        else {
            return;
        };
        if self.eq.sexp(&receiver) != self.eq.sexp(&other) {
            return;
        }
        if self.offenses.iter().any(|o| o.begin == begin && o.end == end) {
            return;
        }
        let (rb, re) = (
            receiver.location().start() as usize,
            receiver.location().end() as usize,
        );
        let message = format!(
            "Use `{}.minmax` instead of `{}`.",
            self.source.text(rb, re),
            self.source.text(begin, end)
        );
        let mut replacement = vec![];
        self.source.buffer_bytes(rb, re, &mut replacement);
        replacement.extend_from_slice(b".minmax");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, corrected source) for each offense.
    fn run(src: &str) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let eq = ParserEq {
            src: src.as_bytes(),
            file_path: None,
            fold_signed_numeric: true,
            legacy_static_regexp: false,
            stale_heredoc_hash: false,
            transcoded: false,
        };
        let mut offs = check(&file, &result.node(), &eq);
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                for e in o.edits.iter().rev() {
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
    fn spec_examples() {
        assert_eq!(
            run("[foo.min, foo.max]\n"),
            [(
                "[foo.min, foo.max]".into(),
                "Use `foo.minmax` instead of `[foo.min, foo.max]`.".into(),
                "foo.minmax\n".into()
            )]
        );
        assert_eq!(
            run("bar = foo.min, foo.max\n")[0].2,
            "bar = foo.minmax\n"
        );
        assert_eq!(
            run("return foo.min, foo.max\n")[0].0,
            "foo.min, foo.max"
        );
        for src in [
            "[foo.min, bar.max]\n",
            "[foo.min, foo.baz, foo.max]\n",
            "[min, max]\n",
            "return min, max\n",
            "[foo&.min, foo.max]\n",
            "[foo.min(1), foo.max]\n",
            "[foo.min { }, foo.max]\n",
            "[foo.max, foo.min]\n",
            "loop { next foo.min, foo.max }\n",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }

    #[test]
    fn rescue_list() {
        assert_eq!(
            run("begin\nrescue a.min, a.max\nend\n")[0].2,
            "begin\nrescue a.minmax\nend\n"
        );
    }
}
