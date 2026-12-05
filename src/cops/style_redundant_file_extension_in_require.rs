//! `Style/RedundantFileExtensionInRequire`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(send nil? {:require :require_relative}
//! $str_type?)`: a receiverless call with exactly one Parser argument (a
//! `&blk` counts; a literal block wraps the send and does not) that is a
//! `str`. In Prism terms that is a `StringNode` that Parser does not split
//! into a `dstr` (a literal spanning several physical lines, see
//! [`parser_sexp`]), or `__FILE__` (`SourceFileNode`), which Parser emits as
//! a `str` holding the file path.
//!
//! When the value ends in `.rb`, the offense covers the three characters
//! before the node's last one (`end_pos - 4 ... end_pos - 1`), whatever they
//! are: for `"a.rb"` that is `062`, for `__FILE__` it is `ILE`; the
//! correction removes them (upstream quirk, reproduced). It is skipped when
//! the source before that range ends with a backslash.

use super::util::parser_sexp;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Visit};
use std::os::unix::ffi::OsStrExt;

pub const COP_NAME: &str = "Style/RedundantFileExtensionInRequire";

const MSG: &str = "Redundant `.rb` file extension detected.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantFileExtensionInRequire),
    notes: "no options; zero diffs: spec corpus, full corpus (src + default), autocorrect -a/-A incl. rubocop spec suite; `__FILE__` (a Parser `str` of the file path) and escaped extensions (`\"a.r\\u0062\"`) are reported on the last three characters before the node's end, as upstream does",
};

pub struct RedundantFileExtensionInRequire;

struct Configured;

impl super::NativeCop for RedundantFileExtensionInRequire {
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
        let mut v = Checker {
            src: &file.source.raw,
            path: file.path.as_os_str().as_bytes(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    path: &'a [u8],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn check(&mut self, call: &CallNode<'_>) {
        if call.receiver().is_some() {
            return;
        }
        let name = call.name().as_slice();
        if name != b"require" && name != b"require_relative" {
            return;
        }
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let arg = args.iter().next().unwrap();
        let value_is_rb = if let Some(s) = arg.as_string_node() {
            if parser_sexp(self.src, &arg).starts_with(b"(dstr") {
                return;
            }
            s.unescaped().ends_with(b".rb")
        } else if arg.as_source_file_node().is_some() {
            self.path.ends_with(b".rb")
        } else {
            return;
        };
        if !value_is_rb {
            return;
        }
        let loc = arg.location();
        let (node_begin, node_end) = (loc.start() as usize, loc.end() as usize);
        let (begin, end) = (node_end - 4, node_end - 1);
        // `name_node.source[0...offset]`: a negative offset (a node shorter
        // than four characters, e.g. a `<<A` heredoc opener) counts from the
        // end of the source, as Ruby's `String#[]` does.
        let source = &self.src[node_begin..node_end];
        let prefix_len = if begin >= node_begin {
            begin - node_begin
        } else {
            source.len().saturating_sub(node_begin - begin)
        };
        if source[..prefix_len].ends_with(b"\\") {
            return;
        }
        let mut c = Corrector::new(self.src.len());
        let _ = c.remove(begin, end);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(c),
            ..Offense::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}
