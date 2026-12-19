//! `Style/Dir`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (no `&.`):
//!
//! ```text
//! {(send (const {nil? cbase} :File) :expand_path (send (const {nil? cbase} :File) :dirname  #file_keyword?))
//!  (send (const {nil? cbase} :File) :dirname     (send (const {nil? cbase} :File) :realpath #file_keyword?))}
//! ```
//!
//! where `file_keyword?` is a `str` whose source is exactly `__FILE__`
//! (Parser turns `__FILE__` into a `str`; Prism into a SourceFileNode).
//!
//! Parser-vs-Prism mapping: both calls are CallNodes without `&.` (the dot
//! may be `::`) on a `File` ConstantReadNode or parentless `::File`
//! ConstantPathNode, each with exactly one argument and no `&blk` (a block
//! pass is an argument in Parser). The inner call must have no block at all
//! (with a literal block Parser's argument is a `block` node, not a `send`);
//! the outer call may carry a literal block, since Parser's `on_send` sees
//! the `send` inside the `block`, and then the offense range stops before
//! the block. The offense is that `send` range, replaced by `__dir__`.
//! `TargetRubyVersion` 2.0 (`minimum_target_ruby_version`) is the lowest
//! upstream accepts, and the runner applies it anyway.

use super::nodes::NodeIndex;
use super::util::{is_global_const, offense, send_range};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Style/Dir";

const MSG: &str = "Use `__dir__` to get an absolute path to the current file's directory.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DirCop),
    notes: "zero diffs: spec corpus, 5 repos src/default, rubocop spec suite, -a/-A on the repos and the spec mini corpus; no options; adversarial inputs at 2.7 and 3.4 (block/numblock/`it` on the outer call, `&blk`, `::`/`::File`, `&.`, parenthesized/splat/trailing-comma args, nested and chained calls, interpolation, heredocs, lambdas, comments, directives, CRLF, BOM, Latin-1, Shift_JIS, binary, __END__)",
};

pub struct DirCop;

struct Configured;

impl super::NativeCop for DirCop {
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
        check(file.nodes())
    }
}

pub fn check(nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    for (_, node) in nodes.calls() {
        v.check_call(&node);
    }
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
}

/// `(send (const {nil? cbase} :File) :<name> $_)`: the single argument of a
/// `File.<name>(arg)` call, with `outer` allowing a literal block.
fn file_call_arg<'pr>(call: &CallNode<'pr>, name: &[u8], outer: bool) -> Option<Node<'pr>> {
    if call.name().as_slice() != name || call.is_safe_navigation() {
        return None;
    }
    match call.block() {
        None => {}
        Some(b) if outer && b.as_block_node().is_some() => {}
        Some(_) => return None,
    }
    if !call
        .receiver()
        .is_some_and(|r| is_global_const(&r, &[b"File"]))
    {
        return None;
    }
    let args = call.arguments()?;
    let mut it = args.arguments().iter();
    let arg = it.next()?;
    if it.next().is_some() {
        return None;
    }
    Some(arg)
}

fn dir_replacement(call: &CallNode<'_>) -> bool {
    let (arg, inner_name): (Node<'_>, &[u8]) =
        if let Some(arg) = file_call_arg(call, b"expand_path", true) {
            (arg, b"dirname")
        } else if let Some(arg) = file_call_arg(call, b"dirname", true) {
            (arg, b"realpath")
        } else {
            return false;
        };
    let Some(inner) = arg.as_call_node() else {
        return false;
    };
    file_call_arg(&inner, inner_name, false).is_some_and(|a| a.as_source_file_node().is_some())
}

impl Checker {
    fn check_call(&mut self, node: &CallNode<'_>) {
        if dir_replacement(node) {
            let (begin, end) = send_range(node);
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                begin,
                end,
                Some(vec![Edit {
                    begin,
                    end,
                    replacement: b"__dir__".to_vec(),
                    replacement_json: None,
                }]),
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&NodeIndex::build(&result.node()))
            .into_iter()
            .map(|o| src[o.begin..o.end].to_string())
            .collect()
    }

    #[test]
    fn offenses() {
        assert_eq!(
            run("File.expand_path(File.dirname(__FILE__))"),
            vec!["File.expand_path(File.dirname(__FILE__))"]
        );
        assert_eq!(
            run("::File.dirname(::File.realpath(__FILE__))"),
            vec!["::File.dirname(::File.realpath(__FILE__))"]
        );
        assert_eq!(
            run("File::expand_path File.dirname __FILE__"),
            vec!["File::expand_path File.dirname __FILE__"]
        );
        assert_eq!(
            run("File.expand_path(File.dirname(__FILE__)) { _1 }"),
            vec!["File.expand_path(File.dirname(__FILE__))"]
        );
        assert_eq!(
            run("File.expand_path(File.dirname(File.realpath(__FILE__)))"),
            vec!["File.dirname(File.realpath(__FILE__))"]
        );
    }

    #[test]
    fn no_offenses() {
        assert!(run("File.expand_path(File.dirname('__FILE__'))").is_empty());
        assert!(run("File&.expand_path(File.dirname(__FILE__))").is_empty());
        assert!(run("File.expand_path(File&.dirname(__FILE__))").is_empty());
        assert!(run("File.expand_path(File.dirname(__FILE__), &b)").is_empty());
        assert!(run("File.expand_path(File.dirname(__FILE__, &b))").is_empty());
        assert!(run("File.expand_path(File.dirname(__FILE__) {})").is_empty());
        assert!(run("File.expand_path(File.dirname(__FILE__), x)").is_empty());
        assert!(run("File.expand_path((File.dirname(__FILE__)))").is_empty());
        assert!(run("Foo::File.dirname(File.realpath(__FILE__))").is_empty());
        assert!(run("File.dirname(File.expand_path(__FILE__))").is_empty());
        assert!(run("File.expand_path(File.dirname(__dir__))").is_empty());
    }
}
