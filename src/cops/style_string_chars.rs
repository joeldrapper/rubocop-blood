//! `Style/StringChars`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send`/`csend` named
//! `split` (`RESTRICT_ON_SEND`, `alias on_csend on_send`) with exactly one
//! argument whose source is `//`, `''` or `""`. The offense runs from the
//! selector to the end of the send node and the correction replaces that
//! range with `chars`. Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode named `split`, with or without a
//!   receiver.
//! * Parser's arguments include a block-pass (`split('', &b)` has two), which
//!   Prism keeps in `block`.
//! * A literal block wraps the send in Parser: the send's range stops before
//!   it (`util::send_range`), so `s.split('') { }` keeps its block.
//! * Attribute writes and op-assigns (`a.split = x`, `a.split ||= x`) are not
//!   `split` sends with one argument.
//!
//! * The message quotes `range.source` through `format`: in a binary
//!   source it keeps the bytes and is a formatted binary string
//!   (`SourceFile::exact_text` and `formatted_state`).
//!
//! No options. Autocorrect only replaces, so it is an `edits` correction.

use super::util::send_range;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/StringChars";

const BAD_ARGUMENTS: [&[u8]; 3] = [b"//", b"''", b"\"\""];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StringChars),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest --only, -a/-A (corpus and spec mini corpus), fixtures (-a/-A too) for split(//, '', \"\") with/without parens, csend, `::` call, receiverless/self, trailing comma, multiline with comment, blocks/_1/it at Ruby 2.6 and 3.4, block-pass, splat, kwargs, %q, dstr, xstr, heredoc, regexp flags, extra args, directives, CRLF. Encodings, byte for byte in the default and JSON formatters and -a/-A, at Ruby 2.7 (Parser) and 3.4 (Prism): ISO-8859-1, Shift_JIS, UTF-8, and `# encoding: binary`/ascii-8bit files whose range holds invalid UTF-8 bytes (the message is a `format`ted binary string with its exact bytes: upstream's text formatter raises `invalid byte sequence in UTF-8` and exits 2, `--format json` prints the raw bytes). No options.",
};

pub struct StringChars;

struct Configured;

impl super::NativeCop for StringChars {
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
        src: &source.raw,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'s> {
    source: &'s SourceFile,
    src: &'s [u8],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn check_call(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() != b"split" {
            return;
        }
        if node
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = node.arguments() else {
            return;
        };
        let mut args = args.arguments().iter();
        let (Some(arg), None) = (args.next(), args.next()) else {
            return;
        };
        let loc = arg.location();
        let arg_src = &self.src[loc.start() as usize..loc.end() as usize];
        if !BAD_ARGUMENTS.contains(&arg_src) {
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        let begin = selector.start() as usize;
        let (_, end) = send_range(node);
        // `format(MSG, current: range.source)`: the source re-encoded to
        // UTF-8 (a binary source's bytes kept), CRLF as LF.
        let current = self.source.exact_text(begin, end);
        let message = format!("Use `chars` instead of `{current}`.");
        let message_state = self.source.formatted_state(&message);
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
                replacement: b"chars".to_vec(),
                replacement_json: None,
            }],
            ..Offense::default()
        });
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

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let parse = ruby_prism::parse(src.as_bytes());
        assert!(parse.errors().next().is_none(), "syntax error in {src:?}");
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&source, &parse.node())
            .into_iter()
            .map(|o| (o.begin, o.end, o.message))
            .collect()
    }

    #[test]
    fn registers_empty_separators() {
        assert_eq!(
            run("s.split(//)"),
            vec![(2, 11, "Use `chars` instead of `split(//)`.".into())]
        );
        assert_eq!(
            run("s&.split ''"),
            vec![(3, 11, "Use `chars` instead of `split ''`.".into())]
        );
        assert_eq!(
            run("split(\"\") { }"),
            vec![(0, 9, "Use `chars` instead of `split(\"\")`.".into())]
        );
        assert_eq!(
            run("s.split(\r\n'')"),
            vec![(2, 13, "Use `chars` instead of `split(\n'')`.".into())]
        );
    }

    #[test]
    fn binary_source_keeps_its_bytes() {
        let src = b"# encoding: binary\ns.split( # \xFF\n'')\n";
        let parse = ruby_prism::parse(src);
        let source = SourceFile::from_bytes("t.rb".into(), src.to_vec());
        let offenses = check(&source, &parse.node());
        assert_eq!(offenses.len(), 1);
        assert_eq!(
            &offenses[0].message_bytes()[..],
            b"Use `chars` instead of `split( # \xFF\n'')`."
        );
        assert_eq!(
            offenses[0].message_state,
            Some(crate::rstring::State::FORMATTED_BINARY)
        );
    }

    #[test]
    fn ignores_other_shapes() {
        for src in [
            "s.split",
            "s.split(' ')",
            "s.split('', 2)",
            "s.split('', &b)",
            "s.split(//i)",
            "s.split((''))",
            "s.split = ''",
            "s.chars",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }
}
