//! `Style/NestedFileDirname`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` (no `on_csend`) for `dirname`
//! and, with
//!
//! ```text
//! file_dirname?: (send (const {cbase nil?} :File) :dirname ...)
//! ```
//!
//! skips the send when its parent is a `file_dirname?` send or its first
//! argument is not one. `path_with_dir_level` then follows first arguments
//! while they are `file_dirname?` sends, counting levels; the innermost
//! first argument's source is the path. The offense runs from the outer
//! selector to the end of the outer send and is replaced with
//! `dirname(<path>, <level>)` (a single `replace`, so `edits`). The
//! `minimum_target_ruby_version 3.1` is applied by the runner.
//!
//! Upstream quirks reproduced here:
//!
//! * The outer send's receiver is not checked: `x.dirname(File.dirname(p))`
//!   and a bare `dirname(File.dirname(p))` are offenses.
//! * Extra arguments are dropped: `File.dirname(File.dirname(p), 2)`
//!   becomes `File.dirname(p, 2)`.
//! * The parent check does not ask which child the send is: a
//!   `File.dirname` that is any direct argument of a `File.dirname` send is
//!   skipped (`File.dirname(a, File.dirname(File.dirname(p)))` reports
//!   nothing).
//! * An innermost `File.dirname` without arguments makes `first_argument`
//!   `nil`, and `nil.source` raises `NoMethodError` (reproduced as a cop
//!   error at the outer send).
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser `send` is a non-safe-navigation `CallNode`; `&.` makes a
//!   `csend`, which neither `on_send` nor `file_dirname?` matches.
//! * A call with a literal block (`{ }`, `do end`, numbered and `it`
//!   blocks) is a Parser `block` wrapping the `send`: such a call is not a
//!   `file_dirname?` argument, and its own parent is the `block`. The
//!   offense range stops before the block (`util::send_range`).
//! * Parser's arguments end with a block pass (`&b`), which Prism keeps in
//!   `CallNode#block`; it can be the first argument.
//! * The message and replacement quote `source` from Parser's
//!   CRLF-normalized buffer.

use super::nodes::NodeIndex;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node};
use std::collections::HashSet;

use super::util::{column, is_global_const, line0, literal_block, parser_args, send_range};

pub const COP_NAME: &str = "Style/NestedFileDirname";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NestedFileDirname),
    notes: "0 diffs on the spec corpus, 5 default-config trees, 3 trees at TargetRubyVersion 3.0/3.1/3.4 and adversarial inputs (non-File receivers, &., blocks, block-pass, heredocs, CRLF/BOM, nil first argument error); autocorrect -a/-A 0 diffs",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NestedFileDirname;

impl super::NativeCop for NestedFileDirname {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No options of its own; `Severity` and `AutoCorrect` are applied by
        // the runner, `minimum_target_ruby_version` too.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            source: file.source,
            file: Some(file),
            skip: HashSet::new(),
            offenses: vec![],
        };
        v.walk(file.nodes());
        v.offenses
    }
}

/// Runs the cop over one parsed file (without cop-error reporting).
#[cfg(test)]
fn check(source: &SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let nodes = NodeIndex::build(root);
    let mut v = Checker {
        source,
        file: None,
        skip: HashSet::new(),
        offenses: vec![],
    };
    v.walk(&nodes);
    v.offenses
}

struct Checker<'a, 'f, 'g> {
    source: &'a SourceFile,
    file: Option<&'f super::FileContext<'g>>,
    /// Ranges of the direct Parser children of `file_dirname?` sends.
    skip: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// `file_dirname?`: a Parser `send` (no `&.`, no literal block wrapping it)
/// of `dirname` on `File`/`::File`.
fn file_dirname<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    (literal_block(&call).is_none() && is_file_dirname_send(&call)).then_some(call)
}

/// The `(send (const {cbase nil?} :File) :dirname ...)` shape of the call
/// itself. A literal block wraps the `send` in a `block` but leaves it the
/// parent of its arguments, so `file_dirname?(node.parent)` still holds.
fn is_file_dirname_send(call: &CallNode<'_>) -> bool {
    !call.is_safe_navigation()
        && call.name().as_slice() == b"dirname"
        && call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"File"]))
}

/// `node.first_argument` of a call's Parser `send`.
fn first_argument<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    parser_args(call.arguments(), call.block())
        .into_iter()
        .next()
}

impl Checker<'_, '_, '_> {
    fn walk(&mut self, nodes: &NodeIndex<'_>) {
        for (_, node) in nodes.calls() {
            // Record which direct Parser children have this send as parent.
            if is_file_dirname_send(&node) {
                for arg in parser_args(node.arguments(), node.block()) {
                    let loc = arg.location();
                    self.skip.insert((loc.start() as usize, loc.end() as usize));
                }
            }
            if node.name().as_slice() == b"dirname" && !node.is_safe_navigation() {
                self.on_send(&node);
            }
        }
    }
}

impl Checker<'_, '_, '_> {
    /// `on_send`.
    fn on_send(&mut self, node: &CallNode<'_>) {
        // `file_dirname?(node.parent)`: a send with a literal block has the
        // `block` as parent.
        let loc = node.location();
        let start = loc.start() as usize;
        if literal_block(node).is_none() && self.skip.contains(&(start, loc.end() as usize)) {
            return;
        }
        let Some(first) = first_argument(node).and_then(|a| file_dirname(&a)) else {
            return;
        };
        // `path_with_dir_level(node, 1)`.
        let mut level = 2;
        let mut current = first;
        let path = loop {
            match first_argument(&current) {
                Some(arg) => match file_dirname(&arg) {
                    Some(inner) => {
                        level += 1;
                        current = inner;
                    }
                    None => break arg,
                },
                None => {
                    self.no_method_error(start);
                    return;
                }
            }
        };
        let loc = path.location();
        let path = self
            .source
            .text(loc.start() as usize, loc.end() as usize)
            .into_owned();

        // `offense_range`: the selector through the end of the send.
        let Some(selector) = node.message_loc() else {
            return;
        };
        let begin = selector.start() as usize;
        let end = send_range(node).1;
        let edits = vec![Edit {
            begin,
            end,
            replacement: format!("dirname({path}, {level})").into_bytes(),
            replacement_json: None,
        }];
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `dirname({path}, {level})` instead."),
            begin,
            end,
            Some(edits),
        ));
    }

    /// `nil.source` in `path_with_dir_level`, raised in the outer send's
    /// `on_send`.
    fn no_method_error(&self, begin: usize) {
        let Some(file) = self.file else { return };
        let src = self.source;
        file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line0(src, begin) as u64 + 1),
            column: Some(column(src, begin) as u64),
            class: "NoMethodError".into(),
            message: "undefined method `source' for nil".into(),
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
        let mut offs = check(&file, &result.node());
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
    fn registers_and_corrects() {
        let cases = [
            (
                "File.dirname(File.dirname(path))",
                "dirname(File.dirname(path))",
                "Use `dirname(path, 2)` instead.",
                "File.dirname(path, 2)",
            ),
            (
                "File.dirname(File.dirname(File.dirname(path)))",
                "dirname(File.dirname(File.dirname(path)))",
                "Use `dirname(path, 3)` instead.",
                "File.dirname(path, 3)",
            ),
            (
                "x.dirname(::File.dirname(p), 2) { }",
                "dirname(::File.dirname(p), 2)",
                "Use `dirname(p, 2)` instead.",
                "x.dirname(p, 2) { }",
            ),
            (
                "File.dirname(File.dirname(&b))",
                "dirname(File.dirname(&b))",
                "Use `dirname(&b, 2)` instead.",
                "File.dirname(&b, 2)",
            ),
            (
                "File.dirname(File.dirname(File.dirname(p) { }))",
                "dirname(File.dirname(File.dirname(p) { }))",
                "Use `dirname(File.dirname(p) { }, 2)` instead.",
                "File.dirname(File.dirname(p) { }, 2)",
            ),
            (
                "File.dirname(x.dirname(File.dirname(p)).foo)",
                "dirname(File.dirname(p))",
                "Use `dirname(p, 2)` instead.",
                "File.dirname(x.dirname(p, 2).foo)",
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
            "File.dirname(path)",
            "File.dirname(path, 2)",
            "x&.dirname(File.dirname(p))",
            "File.dirname(File&.dirname(p))",
            "File.dirname(a, File.dirname(File.dirname(p)))",
            "File.dirname(Foo::File.dirname(p))",
            "File.dirname(File.dirname(p) { })",
            "File.dirname(File.dirname)",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }
}
