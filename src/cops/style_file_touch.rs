//! `Style/FileTouch`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches
//! `(send (const {nil? cbase} :File) :open $(...) (str %APPEND_FILE_MODES))`
//! in `on_send` (no `on_csend`) and reports the call's parent when it is a
//! `block` without a body, replacing it with `FileUtils.touch(<arg>)`.
//!
//! Parser node shapes this relies on:
//!
//! * A call with a literal block is the `send_node` of a `block` node, the
//!   call's parent: Prism's `CallNode` with a `BlockNode` block. A parent
//!   `block` with no body can only hold the call as its send node (a call in
//!   the body would be the body). `numblock`/`itblock` always have a body
//!   (the parameter reference), and a block-pass (`&b`) is no block.
//! * The mode is a Parser `str`: a Prism `StringNode` (`'a'`, `"a"`, `?a`,
//!   `%q(a)`, escapes compared by value; heredocs always end in a newline).
//!   Adjacent literals (`'a' 'b'`) are a `dstr`. `__FILE__` is a `str` too,
//!   but its value is the file's path, never one of the modes.
//! * The first argument is any node (`(...)`), a splat included; its
//!   `source` is the node's expression range (a heredoc's is its opening).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/FileTouch";

pub const COP: super::Cop = super::Cop {
    native: Some(&FileTouch),
    status: super::Status::Ported,
    notes: "0 diffs: copdiff spec dir + corpus default/ and src/ (1 offense), difftest native on the repos (0 offenses), spec-suite difftest (1 offense); autocorrect -a/-A difftests on the repos and the spec mini corpus 0 diffs (1 file corrected under -A); scratch cases (`::File`, `File::open`, `&.`, `?a`, escapes, line-continued and adjacent strings, numbered/it blocks, heredoc and splat arguments, nested calls, CRLF, Latin-1) 32 offenses and -a/-A output identical to upstream",
};

const APPEND_FILE_MODES: [&[u8]; 6] = [b"a", b"a+", b"ab", b"a+b", b"at", b"a+t"];

/// The native-cop hook ([`super::NativeCop`]).
pub struct FileTouch;

struct Configured;

impl super::NativeCop for FileTouch {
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
        let mut finder = Finder {
            source: file.source,
            offenses: vec![],
        };
        finder.visit(&file.parse.node());
        finder.offenses
    }
}

struct Finder<'a> {
    source: &'a crate::source::SourceFile,
    offenses: Vec<Offense>,
}

/// `file_open?`: the captured filename argument's range.
fn file_open(call: &CallNode<'_>) -> Option<(usize, usize)> {
    if call.is_safe_navigation() || call.name().as_slice() != b"open" {
        return None;
    }
    let recv = call.receiver()?;
    if !super::util::is_global_const(&recv, &[b"File"]) {
        return None;
    }
    let args: Vec<Node<'_>> = call.arguments()?.arguments().iter().collect();
    if args.len() != 2 {
        return None;
    }
    let mode = args[1].as_string_node()?;
    if !APPEND_FILE_MODES.contains(&mode.unescaped()) {
        return None;
    }
    let loc = args[0].location();
    Some((loc.start() as usize, loc.end() as usize))
}

impl<'pr> Visit<'pr> for Finder<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some((fb, fe)) = file_open(node) {
            let empty_block = node
                .block()
                .and_then(|b| b.as_block_node())
                .is_some_and(|b| b.body().is_none());
            if empty_block {
                let arg = self.source.text(fb, fe).into_owned();
                let (begin, end) = (
                    node.location().start() as usize,
                    node.location().end() as usize,
                );
                self.offenses.push(super::util::offense(
                    COP_NAME,
                    Severity::Convention,
                    format!(
                        "Use `FileUtils.touch({arg})` instead of `File.open` in append mode with empty block."
                    ),
                    begin,
                    end,
                    Some(vec![Edit {
                        begin,
                        end,
                        replacement: format!("FileUtils.touch({arg})").into_bytes(),
                        replacement_json: None,
                    }]),
                ));
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use crate::source::SourceFile;
    use ruby_prism::Visit;
    use std::path::PathBuf;

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&file.raw);
        let mut finder = super::Finder {
            source: &file,
            offenses: vec![],
        };
        finder.visit(&parse.node());
        let mut offs = finder.offenses;
        offs.sort_by_key(|o| o.begin);
        offs.into_iter()
            .map(|o| {
                let r = String::from_utf8(o.edits[0].replacement.clone()).unwrap();
                (o.begin, o.end, r)
            })
            .collect()
    }

    #[test]
    fn matches() {
        assert_eq!(
            run("File.open(filename, 'a') {}\n"),
            vec![(0, 27, "FileUtils.touch(filename)".to_string())]
        );
        assert_eq!(run("::File.open(*x, ?a) do |f| end\n").len(), 1);
        assert_eq!(run("File::open(x, \"a\\x2b\") {}\n").len(), 1);
        for src in [
            "File.open(filename, 'a')\n",
            "File.open(filename, 'w') {}\n",
            "File.open(filename) {}\n",
            "File&.open(x, 'a') {}\n",
            "File.open(x, 'a') { _1 }\n",
            "File.open(x, 'a') { nil }\n",
            "File.open(x, 'a' 'b') {}\n",
            "Foo::File.open(x, 'a') {}\n",
            "File.open(x, 'a', 1) {}\n",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }
}
