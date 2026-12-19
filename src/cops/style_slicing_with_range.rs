//! `Style/SlicingWithRange`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend` (`RESTRICT_ON_SEND =
//! [:[]]`) on every Parser `send`/`csend` of `[]` with exactly one argument
//! (Parser's arguments include a `&blk`), which is a range of one of these
//! shapes (`minimum_target_ruby_version 2.6`, applied by the runner):
//!
//! * `(irange (int 0) {(int -1) nil})` / `(erange (int 0) nil)`: "Remove the
//!   useless `<offense>`." and the correction removes the offense range;
//! * `(irange !nil? {(int -1) nil})` / `(erange !nil? nil)`: endless
//!   (`[1..]`), removing the range's end;
//! * `(irange nil !nil?)` on Ruby 2.7+: beginless (`[..42]`), removing the
//!   range's begin.
//!
//! In these patterns `nil` matches a `nil` literal (`1..nil`), not a missing
//! side, and `nil?` is Ruby's `Object#nil?`, so `!nil?` is "present" (a
//! `nil` literal included): `a[nil..-1]` is "Prefer `[nil..]`", while
//! `a[0..]`, `a[1..]` and `a[..-1]` are left alone.
//!
//! The offense is `loc.selector` (`[...]`) for the index form, and from the
//! dot (`.`, `&.`, `::`) to the end of the `send` (without a literal block)
//! for the method form. A method form without parentheses is skipped unless
//! the whole call is removed.
//!
//! In Prism:
//!
//! * the `send` is a `CallNode` named `[]`; the inner `send` of an
//!   op-assignment (`a[1..-1] += 1`, `||=`, `&&=`) is an
//!   `Index{Operator,Or,And}WriteNode`, whose selector is `[`..`]`;
//! * `(int n)` is an `IntegerNode` (`-1`, `+0`, `-0b1`, `-01`). A sign,
//!   whitespace, then an unsigned integer (`- 1`, `+ 0`) is a `-@`/`+@`
//!   `CallNode` in Prism; the Parser gem (`parser_whitequark`, the engine
//!   below Ruby 3.3) lexes it as one `(int -1)`/`(int 0)` spanning `- 1`,
//!   while Prism's translation (Ruby 3.3+) keeps the `send`, so
//!   `a[1..- 1]` is an offense only on the Parser engine
//!   (`util::signed_numeric`); `- -1` stays a `send` on both;
//! * a range is a `RangeNode` (`is_exclude_end` for `erange`), never a
//!   flip-flop inside a call's arguments.
//!
//! Messages quote sources from Parser's CRLF-normalized buffer.

use super::nodes::{Kind as NodeKind, NodeIndex};
use crate::cops::util;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Location, Node, RangeNode};

pub const COP_NAME: &str = "Style/SlicingWithRange";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SlicingWithRange),
    notes: "0 diffs vs 1.92.3: spec corpus (16 offenses), 5 repos src+default (308), TargetRubyVersion 2.5/2.6/3.3/3.4 and 3.4 with parser_whitequark on the default repos, ISO-8859-1/Shift_JIS LF/CRLF fixtures (-A byte-identical), difftest -a/-A (rails, mastodon, discourse) and -A on the spec corpus; `- 1` is `(int -1)` on the Parser engine only",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SlicingWithRange;

#[derive(Debug, Clone, Copy, Default)]
pub struct Config {
    /// `target_ruby_version >= 2.7`: beginless ranges are suggested.
    pub ruby27: bool,
    /// The Parser gem's AST (`parser_whitequark`): `- 1` is `(int -1)`.
    pub whitequark: bool,
}

impl super::NativeCop for SlicingWithRange {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity`, `AutoCorrect` and `Safe` are applied
        // by the runner.
        Ok(Box::new(Config {
            ruby27: config.target_ruby_version() >= 2.7,
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, nodes: &NodeIndex<'_>, cfg: &Config) -> Vec<Offense> {
    let mut v = Checker {
        source,
        cfg,
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        NodeKind::CallNode,
        NodeKind::IndexOperatorWriteNode,
        NodeKind::IndexOrWriteNode,
        NodeKind::IndexAndWriteNode,
    ]) {
        let node = nodes.node(id);
        if let Some(node) = node.as_call_node() {
            v.visit_call_node(&node);
        } else if let Some(node) = node.as_index_operator_write_node() {
            v.visit_index_operator_write_node(&node);
        } else if let Some(node) = node.as_index_or_write_node() {
            v.visit_index_or_write_node(&node);
        } else if let Some(node) = node.as_index_and_write_node() {
            v.visit_index_and_write_node(&node);
        }
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: &'a Config,
    offenses: Vec<Offense>,
}

/// The parts of a Parser `send` of `[]` the cop looks at.
struct Send<'pr> {
    /// Parser's arguments (a `&blk` included).
    args: Vec<Node<'pr>>,
    /// `loc.dot`.
    dot: Option<Location<'pr>>,
    /// `loc.selector` for the index form.
    selector: (usize, usize),
    /// End of the `send`'s `source_range`.
    end: usize,
    /// `parenthesized?`: `loc.end` is `)`.
    parenthesized: bool,
}

fn args_with_block_pass<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    args.extend(block.filter(|b| b.as_block_argument_node().is_some()));
    args
}

fn span(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

impl Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() == b"[]" {
            let dot = node.call_operator_loc();
            let selector = match (node.opening_loc(), node.closing_loc()) {
                (Some(o), Some(c)) => (o.start() as usize, c.end() as usize),
                _ => node.message_loc().map_or((0, 0), |m| span(&m)),
            };
            let send = Send {
                args: args_with_block_pass(node.arguments(), node.block()),
                dot,
                selector,
                end: util::send_range(node).1,
                parenthesized: node.closing_loc().is_some_and(|c| c.as_slice() == b")"),
            };
            self.on_send(&send);
        }
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'_>) {
        let (o, c) = (node.opening_loc(), node.closing_loc());
        self.on_index_write(
            node.arguments(),
            node.block().map(|b| b.as_node()),
            o.start() as usize,
            c.end() as usize,
        );
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'_>) {
        let (o, c) = (node.opening_loc(), node.closing_loc());
        self.on_index_write(
            node.arguments(),
            node.block().map(|b| b.as_node()),
            o.start() as usize,
            c.end() as usize,
        );
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'_>) {
        let (o, c) = (node.opening_loc(), node.closing_loc());
        self.on_index_write(
            node.arguments(),
            node.block().map(|b| b.as_node()),
            o.start() as usize,
            c.end() as usize,
        );
    }
}

/// A side of a range as the patterns see it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    /// Missing (`nil` in a pattern).
    Absent,
    /// A `nil` literal.
    NilLit,
    /// `(int 0)`.
    Zero,
    /// `(int -1)`.
    MinusOne,
    /// Anything else.
    Other,
}

/// Classifies a range side; `whitequark` folds `- 1` into `(int -1)`.
fn side(node: Option<Node<'_>>, whitequark: bool) -> Side {
    let Some(node) = node else {
        return Side::Absent;
    };
    if node.as_nil_node().is_some() {
        return Side::NilLit;
    }
    let (int, negate) = match node.as_integer_node() {
        Some(int) => (int, false),
        None => {
            let folded = node.as_call_node().filter(|_| whitequark).and_then(|call| {
                let int = util::signed_numeric(&call)?.as_integer_node()?;
                Some((int, call.name().as_slice() == b"-@"))
            });
            let Some(folded) = folded else {
                return Side::Other;
            };
            folded
        }
    };
    let value = int.value();
    let (neg, digits) = value.to_u32_digits();
    let neg = neg != negate;
    let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
    match (&digits[..len], neg) {
        ([], _) => Side::Zero,
        ([1], true) => Side::MinusOne,
        _ => Side::Other,
    }
}

/// What the cop does with a matching range.
enum Kind {
    Useless,
    Endless,
    Beginless,
}

impl Checker<'_> {
    fn on_index_write(
        &mut self,
        arguments: Option<ruby_prism::ArgumentsNode<'_>>,
        block: Option<Node<'_>>,
        open: usize,
        close: usize,
    ) {
        let send = Send {
            args: args_with_block_pass(arguments, block),
            dot: None,
            selector: (open, close),
            end: close,
            parenthesized: false,
        };
        self.on_send(&send);
    }

    fn on_send(&mut self, node: &Send<'_>) {
        if node.args.len() != 1 {
            return;
        }
        let Some(range) = node.args[0].as_range_node() else {
            return;
        };
        let offense = match &node.dot {
            Some(d) => (d.start() as usize, node.end),
            None => node.selector,
        };
        let Some(kind) = self.kind(&range) else {
            return;
        };
        let removal = match kind {
            Kind::Useless => offense,
            Kind::Endless => span(&range.right().unwrap().location()),
            Kind::Beginless => span(&range.left().unwrap().location()),
        };
        // Making the range beginless or endless changes the meaning of an
        // unparenthesized method-form call.
        if removal != offense && node.dot.is_some() && !node.parenthesized {
            return;
        }
        let text = |(b, e): (usize, usize)| self.source.text(b, e).into_owned();
        let message = match kind {
            Kind::Useless => format!("Remove the useless `{}`.", text(offense)),
            Kind::Endless | Kind::Beginless => {
                let op = text(span(&range.operator_loc()));
                let prefer = match kind {
                    Kind::Endless => {
                        format!("{}{op}", text(span(&range.left().unwrap().location())))
                    }
                    _ => format!("{op}{}", text(span(&range.right().unwrap().location()))),
                };
                let (current, prefer) = if node.dot.is_some() {
                    (text(span(&range.location())), prefer)
                } else {
                    (text(offense), format!("[{prefer}]"))
                };
                format!("Prefer `{prefer}` over `{current}`.")
            }
        };
        self.offenses.push(util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            offense.0,
            offense.1,
            Some(vec![Edit {
                begin: removal.0,
                end: removal.1,
                replacement: vec![],
                replacement_json: None,
            }]),
        ));
    }

    /// `offense_message_with_removal_range`'s choice of pattern.
    fn kind(&self, range: &RangeNode<'_>) -> Option<Kind> {
        let excl = range.is_exclude_end();
        let wq = self.cfg.whitequark;
        let (b, e) = (side(range.left(), wq), side(range.right(), wq));
        let till_end = if excl {
            side_is_nil(e)
        } else {
            e == Side::MinusOne || side_is_nil(e)
        };
        if b == Side::Zero && till_end {
            return Some(Kind::Useless);
        }
        if present(b) && till_end {
            return Some(Kind::Endless);
        }
        if !excl && side_is_nil(b) && present(e) && self.cfg.ruby27 {
            return Some(Kind::Beginless);
        }
        None
    }
}

/// The pattern `nil`.
fn side_is_nil(s: Side) -> bool {
    s == Side::NilLit
}

/// The pattern `!nil?`.
fn present(s: Side) -> bool {
    s != Side::Absent
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, corrected source) for each offense.
    fn run(src: &str, ruby27: bool, whitequark: bool) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut offs = check(
            &file,
            &NodeIndex::build(&result.node()),
            &Config { ruby27, whitequark },
        );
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

    fn one(src: &str) -> (String, String, String) {
        let mut v = run(src, true, false);
        assert_eq!(v.len(), 1, "{src}");
        v.pop().unwrap()
    }

    #[test]
    fn offenses() {
        assert_eq!(
            one("ary[0..-1]"),
            (
                "[0..-1]".into(),
                "Remove the useless `[0..-1]`.".into(),
                "ary".into()
            )
        );
        assert_eq!(one("ary[1...nil]").1, "Prefer `[1...]` over `[1...nil]`.");
        assert_eq!(one("ary[1...nil]").2, "ary[1...]");
        assert_eq!(one("ary[nil..-1]").1, "Prefer `[nil..]` over `[nil..-1]`.");
        assert_eq!(one("ary[nil..42]").2, "ary[..42]");
        assert_eq!(one("ary&.[](nil..42)").1, "Prefer `..42` over `nil..42`.");
        assert_eq!(one("ary.[](0..-1) { }").0, ".[](0..-1)");
        assert_eq!(one("ary.[](0..-1) { }").2, "ary { }");
        assert_eq!(one("ary.[] 0..-1").0, ".[] 0..-1");
        assert_eq!(one("ary::[](1..-1)").2, "ary::[](1..)");
        assert_eq!(one("ary[0..-1] += 1").2, "ary += 1");
        assert_eq!(one("ary[1..-1] ||= 1").2, "ary[1..] ||= 1");
        assert_eq!(one("ary[nil..3] &&= 1").2, "ary[..3] &&= 1");
        assert_eq!(one("ary[0x0..-0b1]").1, "Remove the useless `[0x0..-0b1]`.");
        assert_eq!(one("ary[- 0..-1]").1, "Prefer `[- 0..]` over `[- 0..-1]`.");
        assert_eq!(run("b = a[0..-1][1..-1]", true, false).len(), 2);
    }

    #[test]
    fn no_offenses() {
        for src in [
            "a[0..]",
            "a[0...]",
            "a[..-1]",
            "a[nil..]",
            "a[1..]",
            "a[0...-1]",
            "a[0..- 1]",
            "a[(0..-1)]",
            "a[0..-1, &b]",
            "a[nil...3]",
            "a.[] 1..-1",
            "a&.[] nil..42",
            "a.push(1..-1)",
            "r = [1..-1]",
            "a[1..-1] = 2",
            "a[0..42]",
            "a[0..-1.0]",
        ] {
            assert!(run(src, true, false).is_empty(), "{src}");
        }
        assert!(run("a[nil..42]", false, false).is_empty());
        assert_eq!(run("a[1..-1]", false, false).len(), 1);
    }

    #[test]
    fn parser_engine_folds_spaced_signs() {
        let wq = |src: &str| run(src, true, true);
        assert_eq!(wq("a[1..- 1]")[0].1, "Prefer `[1..]` over `[1..- 1]`.");
        assert_eq!(wq("a[1..- 1]")[0].2, "a[1..]");
        assert_eq!(wq("a[- 0..-1]")[0].1, "Remove the useless `[- 0..-1]`.");
        assert_eq!(wq("a[+ 0..- 0x1]")[0].2, "a");
        for src in [
            "a[1..- -1]",
            "a[- +0..-1]",
            "a[1..-(1)]",
            "a[1..- 1.0]",
            "a[0..- 2]",
        ] {
            let v = wq(src);
            assert!(v.is_empty() || !v[0].1.contains("useless"), "{src}");
        }
        assert!(wq("a[1..- -1]").is_empty());
    }
}
