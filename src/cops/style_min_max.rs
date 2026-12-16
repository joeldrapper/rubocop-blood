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
//! * parser_whitequark lexes a spaced sign before a numeric literal into the
//!   literal (`- 1.min` is `(send (int -1) :min)`, receiver source `- 1`),
//!   where Prism has `-@` around the whole call chain; such an element is
//!   taken apart as Parser sees it ([`folded_send`]).

use super::util::ParserEq;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/MinMax";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&MinMax),
    notes: "0 diffs (offenses, -a, -A): spec corpus, 5 default repos, src repos at Ruby 2.7, edge files (CRLF/BOM, tabs, multibyte, Latin-1, heredocs, comments, csend, _1/it, rescue lists, whitequark `- 1.min` folding); left Ported: ParserEq compares literal-block receivers by source (`[a.tap {}.min, a.tap { }.max]`) and does not fold `(- 1.foo)` under parser_whitequark",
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
            it_blocks: crate::cops::util::parser_it_blocks(file.config),
            // `==` compares the nodes as they are after the dedent.
            stale_heredoc_hash: false,
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            numblock: true,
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

/// The `$_receiver` a candidate element captures: its Parser `==` form and
/// its source range.
struct Receiver {
    sexp: Vec<u8>,
    begin: usize,
    end: usize,
}

/// Under parser_whitequark, `- 1.foo.min` (Prism: `-@` around
/// `1.foo.min`) is `(send (send (int -1) :foo) :min)`: the sign folds into
/// the chain's leftmost numeric literal. Returns the Parser receiver of
/// such an element when its call is a plain `name`.
fn folded_send(node: &Node<'_>, name: &[u8], eq: &ParserEq<'_>) -> Option<Receiver> {
    let sign = node.as_call_node()?;
    let call = sign.receiver()?;
    // The sign as `signed_numeric` takes it: `-`/`+` written before its
    // operand, no dot, no arguments.
    if !matches!(sign.name().as_slice(), b"-@" | b"+@")
        || sign.call_operator_loc().is_some()
        || sign.arguments().is_some()
        || sign.block().is_some()
        || sign.location().start() >= call.location().start()
    {
        return None;
    }
    let receiver = plain_send(&call, name)?;
    let mut sexp = eq.sexp(&receiver);
    let end = receiver.location().end() as usize;
    // The chain's leftmost node: an unsigned numeric literal.
    let mut lit = receiver;
    while let Some(r) = lit.as_call_node().and_then(|c| c.receiver()) {
        lit = r;
    }
    let numeric = lit.as_integer_node().is_some()
        || lit.as_float_node().is_some()
        || lit.as_rational_node().is_some()
        || lit.as_imaginary_node().is_some();
    let lit_src = lit.location().as_slice();
    if !numeric || !lit_src.first().is_some_and(u8::is_ascii_digit) {
        return None;
    }
    // The signed literal as Prism reads `-1`, serialized as `ParserEq` does
    // any numeric literal, in place of the unsigned one (the leftmost leaf
    // comes first in the prefix serialization).
    let mut signed = sign.message_loc()?.as_slice()[..1].to_vec();
    signed.extend_from_slice(lit_src);
    let parsed = ruby_prism::parse(&signed);
    let program = parsed.node();
    let stmt = program
        .as_program_node()?
        .statements()
        .body()
        .iter()
        .next()?;
    let signed_sexp = ParserEq {
        src: &signed,
        file_path: None,
        fold_signed_numeric: true,
        stale_heredoc_hash: false,
        legacy_static_regexp: false,
        it_blocks: false,
        transcoded: false,
        numblock: true,
    }
    .sexp(&stmt);
    let unsigned_sexp = eq.sexp(&lit);
    let at = sexp
        .windows(unsigned_sexp.len())
        .position(|w| w == unsigned_sexp.as_slice())?;
    sexp.splice(at..at + unsigned_sexp.len(), signed_sexp);
    Some(Receiver {
        sexp,
        begin: sign.location().start() as usize,
        end,
    })
}

impl Checker<'_> {
    /// The receiver `(send [$_receiver !nil?] <name>)` captures from an
    /// element, if it matches.
    fn receiver(&self, node: &Node<'_>, name: &[u8]) -> Option<Receiver> {
        if self.eq.fold_signed_numeric
            && let Some(r) = folded_send(node, name, self.eq)
        {
            return Some(r);
        }
        let r = plain_send(node, name)?;
        Some(Receiver {
            sexp: self.eq.sexp(&r),
            begin: r.location().start() as usize,
            end: r.location().end() as usize,
        })
    }
}

impl Checker<'_> {
    fn candidate(&mut self, children: &[Node<'_>], begin: usize, end: usize) {
        let [min, max] = children else {
            return;
        };
        let (Some(receiver), Some(other)) =
            (self.receiver(min, b"min"), self.receiver(max, b"max"))
        else {
            return;
        };
        if receiver.sexp != other.sexp {
            return;
        }
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let (rb, re) = (receiver.begin, receiver.end);
        let message = format!(
            "Use `{}.minmax` instead of `{}`.",
            self.source.exact_text(rb, re),
            self.source.exact_text(begin, end)
        );
        let message_state = self.source.formatted_state(&message);
        let mut replacement = vec![];
        self.source.buffer_bytes(rb, re, &mut replacement);
        replacement.extend_from_slice(b".minmax");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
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
            it_blocks: false,
            stale_heredoc_hash: false,
            transcoded: false,
            numblock: true,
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
        assert_eq!(run("bar = foo.min, foo.max\n")[0].2, "bar = foo.minmax\n");
        assert_eq!(run("return foo.min, foo.max\n")[0].0, "foo.min, foo.max");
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
    fn whitequark_signed_literal() {
        assert_eq!(
            run("[- 1.foo.min, -1.foo.max]\n"),
            [(
                "[- 1.foo.min, -1.foo.max]".into(),
                "Use `- 1.foo.minmax` instead of `[- 1.foo.min, -1.foo.max]`.".into(),
                "- 1.foo.minmax\n".into()
            )]
        );
        assert!(run("[- 1.min, 1.max]\n").is_empty());
        assert!(run("[- -1.min, 1.max]\n").is_empty());
    }

    #[test]
    fn rescue_list() {
        assert_eq!(
            run("begin\nrescue a.min, a.max\nend\n")[0].2,
            "begin\nrescue a.minmax\nend\n"
        );
    }
}
