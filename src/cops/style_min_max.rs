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
//! * Receivers compare with [`ParserEq::equal`] (Parser node `==`, so
//!   `1i == 1.0i`).
//! * parser_whitequark lexes a spaced sign before a numeric literal into the
//!   literal (`- 1.min` is `(send (int -1) :min)`, receiver source `- 1`;
//!   `x(- 1.foo)` is `x(-1.foo)`), where Prism has `-@` around the whole
//!   operand; elements holding such a sign are matched in a reparse of the
//!   source with the signs moved onto their literals
//!   ([`Checker::folded_receiver_range`]).

use super::util::ParserEq;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/MinMax";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MinMax),
    notes: "0 diffs (offenses, -a, -A): spec corpus, 5 default repos, src repos at Ruby 2.7 (parser_whitequark) and 3.4, edge files (CRLF/BOM, tabs, multibyte, Latin-1, heredocs, comments, csend, rescue lists, literal-block receivers incl. _1/it/params/whitespace, complex `1i == 1.0i`, whitequark `- 1` folding at any depth incl. across newlines/comments and with __LINE__)",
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

/// Under parser_whitequark, a sign written apart from an unsigned numeric
/// literal (`- 1.foo`, `x(+ 1)`, even across a newline or comment) lexes as
/// a signed literal: whitequark reads `- 1<rest>` exactly as `-1<rest>`
/// (`- 1.foo` is `(send (int -1) :foo)`), where Prism keeps `-@` around
/// the whole operand. Returns each such sign inside `node` as (sign offset,
/// literal offset).
fn folded_signs(node: &Node<'_>, src: &[u8], out: &mut Vec<(usize, usize)>) {
    struct Signs<'a> {
        src: &'a [u8],
        out: &'a mut Vec<(usize, usize)>,
    }
    impl<'pr> Visit<'pr> for Signs<'_> {
        fn visit_call_node(&mut self, node: &CallNode<'pr>) {
            // The sign as `signed_numeric` takes it: `-`/`+` written before
            // its operand, no dot, no arguments, and the operand's first
            // token a numeric literal written without a sign.
            if matches!(node.name().as_slice(), b"-@" | b"+@")
                && node.call_operator_loc().is_none()
                && node.arguments().is_none()
                && node.block().is_none()
                && let Some(r) = node.receiver()
            {
                let (sign, lit) = (
                    node.location().start() as usize,
                    r.location().start() as usize,
                );
                if sign < lit && self.src.get(lit).is_some_and(u8::is_ascii_digit) {
                    self.out.push((sign, lit));
                }
            }
            ruby_prism::visit_call_node(self, node);
        }
    }
    Signs { src, out }.visit(node);
}

/// The first node (outermost, in source order) that ends at `end` and
/// starts within `lo..=hi`.
fn node_at<'pr>(root: &Node<'pr>, lo: usize, hi: usize, end: usize) -> Option<Node<'pr>> {
    struct Find<'pr> {
        lo: usize,
        hi: usize,
        end: usize,
        found: Option<Node<'pr>>,
    }
    impl<'pr> Find<'pr> {
        fn enter(&mut self, node: Node<'pr>) {
            let loc = node.location();
            let (s, e) = (loc.start() as usize, loc.end() as usize);
            if self.found.is_none() && e == self.end && (self.lo..=self.hi).contains(&s) {
                self.found = Some(node);
            }
        }
    }
    impl<'pr> Visit<'pr> for Find<'pr> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.enter(node);
        }
        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            self.enter(node);
        }
    }
    let mut f = Find {
        lo,
        hi,
        end,
        found: None,
    };
    f.visit(root);
    f.found
}

impl Checker<'_> {
    /// `min_max_candidate`: the min receiver's source range when `min` and
    /// `max` are `(send [$_receiver !nil?] :min)` and
    /// `(send [$_receiver !nil?] :max)` on `==` receivers.
    fn receiver_range(&self, min: &Node<'_>, max: &Node<'_>) -> Option<(usize, usize)> {
        let mut signs = vec![];
        if self.eq.fold_signed_numeric {
            folded_signs(min, self.eq.src, &mut signs);
            folded_signs(max, self.eq.src, &mut signs);
        }
        if signs.is_empty() {
            let (a, b) = (plain_send(min, b"min")?, plain_send(max, b"max")?);
            let loc = a.location();
            return self
                .eq
                .equal(&a, &b)
                .then_some((loc.start() as usize, loc.end() as usize));
        }
        self.folded_receiver_range(min, max, &signs)
    }

    /// [`Self::receiver_range`] for elements holding signs whitequark folds
    /// ([`folded_signs`]): the source is rewritten with each sign moved onto
    /// its literal (`- 1.foo` becomes ` -1.foo`, same length, so every other
    /// offset holds) and parsed again, so Prism reads the signed literal as
    /// whitequark does, and the elements are matched in that parse.
    fn folded_receiver_range(
        &self,
        min: &Node<'_>,
        max: &Node<'_>,
        signs: &[(usize, usize)],
    ) -> Option<(usize, usize)> {
        let raw = self.eq.src;
        // The parsed text blanks what lies between a sign and its literal
        // (whitespace, comments, line continuations); `ParserEq` reads the
        // text with the gap's line breaks kept, for `__LINE__`.
        let mut parsed = raw.to_vec();
        for &(sign, lit) in signs {
            parsed[sign..lit].fill(b' ');
            parsed[lit - 1] = raw[sign];
        }
        let mut text = parsed.clone();
        for &(sign, lit) in signs {
            // As many line breaks as the gap held, ahead of the moved sign.
            let lines = raw[sign..lit].iter().filter(|&&b| b == b'\n').count();
            text[sign..sign + lines].fill(b'\n');
        }
        let result = ruby_prism::parse(&parsed);
        let root = result.node();
        // An element moved right at most by its own leading sign.
        let moved = |n: &Node<'_>| {
            let start = n.location().start() as usize;
            let hi = signs
                .iter()
                .find(|&&(sign, _)| sign == start)
                .map_or(start, |&(_, lit)| lit - 1);
            node_at(&root, start, hi, n.location().end() as usize)
        };
        let (min, max) = (moved(min)?, moved(max)?);
        let (a, b) = (plain_send(&min, b"min")?, plain_send(&max, b"max")?);
        let eq = ParserEq {
            src: &text,
            ..*self.eq
        };
        if !eq.equal(&a, &b) {
            return None;
        }
        // Back to the source: a receiver starting at a moved sign starts
        // where the sign was written.
        let loc = a.location();
        let start = loc.start() as usize;
        let begin = signs
            .iter()
            .find(|&&(_, lit)| lit - 1 == start)
            .map_or(start, |&(sign, _)| sign);
        Some((begin, loc.end() as usize))
    }

    fn candidate(&mut self, children: &[Node<'_>], begin: usize, end: usize) {
        let [min, max] = children else {
            return;
        };
        let Some((rb, re)) = self.receiver_range(min, max) else {
            return;
        };
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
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
        assert_eq!(
            run("[x(- 1.foo).min, x(-1.foo).max]\n")[0].1,
            "Use `x(- 1.foo).minmax` instead of `[x(- 1.foo).min, x(-1.foo).max]`."
        );
        assert_eq!(
            run("return -\n1.foo.min, -1.foo.max\n")[0].2,
            "return -\n1.foo.minmax\n"
        );
        assert!(run("[- 1.min, 1.max]\n").is_empty());
        assert!(run("[- -1.min, 1.max]\n").is_empty());
    }

    #[test]
    fn complex_eq() {
        assert_eq!(run("[x(1i).min, x(1.0i).max]\n").len(), 1);
        assert!(run("[x(1i).min, x(2i).max]\n").is_empty());
    }

    #[test]
    fn rescue_list() {
        assert_eq!(
            run("begin\nrescue a.min, a.max\nend\n")[0].2,
            "begin\nrescue a.minmax\nend\n"
        );
    }
}
