//! `Style/FileTouch`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` (restricted to `open`,
//! no `on_csend`):
//!
//! ```text
//! (send (const {nil? cbase} :File) :open $(...) (str %APPEND_FILE_MODES))
//! ```
//!
//! and reports the send's parent when it is a `block` (not `numblock` or
//! `itblock`) without a body, replacing that whole block with
//! `FileUtils.touch(<first argument's source>)`. Parser-vs-Prism mapping:
//!
//! * The send is a Prism `CallNode` named `open`, not `&.`, whose receiver
//!   is `File` or `::File`, with exactly two arguments and a literal block
//!   (`BlockNode`). A `&blk` would be a third Parser argument, and a
//!   literal block excludes one anyway.
//! * The parent being a `block` whose send is this call is exactly a Prism
//!   `BlockNode` attached to the call; numbered-parameter and `it` blocks
//!   always have a body, so the block-type check never matters for them.
//!   An empty body is `body().is_none()` in both ASTs (`{ () }`,
//!   `do rescue end` and `begin; end` are bodies in both).
//! * `str`: a Prism `StringNode` (plain, `%q`, `?a`, one-line heredoc);
//!   its unescaped value is Parser's `str` value. Adjacent literals
//!   (`'a' ''`) are `dstr`/`InterpolatedStringNode`; `__FILE__` (a Parser
//!   `str`) is an absolute path, never a mode.
//! * The first argument is any node; its source (CRLF as LF) goes into
//!   the message and the correction (a heredoc's source is its opener in
//!   both ASTs).
//!
//! No options. The correction only replaces, so it is a plain edit.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/FileTouch";

const APPEND_FILE_MODES: [&[u8]; 6] = [b"a", b"a+", b"ab", b"a+b", b"at", b"a+t"];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FileTouch),
    notes: "Verified 0 diffs: spec corpus, default/src corpora, repos and rubocop spec suite (--only); hand-written edge cases (CRLF, ISO-8859-1/Shift_JIS, heredoc arg/mode, `::File`, `File::open`, `&.`, numbered/`it` blocks, `do rescue end`, splat, `__FILE__`, `?a`/`%q`) at TargetRubyVersion 2.7/3.4; -a/-A difftests on repos and mini corpus. No options.",
};

pub struct FileTouch;

struct Configured;

impl super::NativeCop for FileTouch {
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

struct Checker<'s> {
    source: &'s SourceFile,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn check_call(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"open" || call.is_safe_navigation() {
            return;
        }
        if !call
            .receiver()
            .is_some_and(|r| super::util::is_global_const(&r, &[b"File"]))
        {
            return;
        }
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        if block.body().is_some() {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args: Vec<Node<'_>> = args.arguments().iter().collect();
        let [filename, mode] = args.as_slice() else {
            return;
        };
        if !mode
            .as_string_node()
            .is_some_and(|s| APPEND_FILE_MODES.contains(&s.unescaped()))
        {
            return;
        }
        let floc = filename.location();
        let argument = self
            .source
            .text(floc.start() as usize, floc.end() as usize)
            .into_owned();
        let loc = call.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let message = format!(
            "Use `FileUtils.touch({argument})` instead of `File.open` in append mode with empty block."
        );
        let edit = Edit {
            begin,
            end,
            replacement: format!("FileUtils.touch({argument})").into_bytes(),
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![edit]),
        ));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let source = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let mut offs: Vec<_> = check(&source, &result.node())
            .into_iter()
            .map(|o| (o.begin, o.end, o.message))
            .collect();
        offs.sort();
        offs
    }

    fn msg(arg: &str) -> String {
        format!(
            "Use `FileUtils.touch({arg})` instead of `File.open` in append mode with empty block."
        )
    }

    #[test]
    fn flags_empty_block_append() {
        assert_eq!(run("File.open(f, 'a') {}"), vec![(0, 20, msg("f"))]);
        assert_eq!(
            run("::File.open(f, \"a+t\") { |x| }"),
            vec![(0, 29, msg("f"))]
        );
        assert_eq!(run("File.open f, ?a do\nend"), vec![(0, 22, msg("f"))]);
        assert_eq!(run("File.open(x\r\n.y, 'ab') {}").len(), 1);
        assert_eq!(run("File.open(x\r\n.y, 'ab') {}")[0].2, msg("x\n.y"));
    }

    #[test]
    fn ignores_other_shapes() {
        assert!(run("File.open(f, 'a') { nil }").is_empty());
        assert!(run("File.open(f, 'a') { () }").is_empty());
        assert!(run("File.open(f, 'w') {}").is_empty());
        assert!(run("File&.open(f, 'a') {}").is_empty());
        assert!(run("Foo::File.open(f, 'a') {}").is_empty());
        assert!(run("File.open(f, 'a')").is_empty());
        assert!(run("File.open(f, 'a', p) {}").is_empty());
        assert!(run("File.open(f, \"a#{}\") {}").is_empty());
        assert!(run("File.open(f, 'a') { _1 }").is_empty());
    }
}
