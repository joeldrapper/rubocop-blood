//! `Style/YAMLFileRead`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (no `&.`), for
//! `load`, `safe_load` and `parse`:
//!
//! ```text
//! (send (const {cbase nil?} :YAML) _
//!   (send (const {cbase nil?} :File) :read $_) $...)
//! ```
//!
//! skipping `safe_load` when the target Ruby is 2.7 or older. The offense
//! runs from the outer selector to the end of the outer `send`, and is
//! replaced by `<method>_file(<path>[, <rest>...])`, which is also the
//! message's preferred form.
//!
//! Parser-vs-Prism mapping: both calls are CallNodes without `&.` on a
//! `YAML`/`File` ConstantReadNode or parentless ConstantPathNode. `File.read`
//! has exactly one Parser argument (a `&blk` alone counts) and no literal
//! block (Parser's argument would be a `block` node); the outer call may
//! carry a literal block (its `send` still gets `on_send`, and the range
//! stops before the block), and a `&blk` on it is one of the rest arguments.

use super::nodes::NodeIndex;
use super::util::{is_global_const, send_range};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Location, Node};

pub const COP_NAME: &str = "Style/YAMLFileRead";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&YamlFileReadCop),
    notes: "0 diffs vs 1.92.3: copdiff (spec+default+src, 18 offenses), difftest real-world + rubocop specs, autocorrect a/A on corpus and minicorpus; no options; edge file (blocks/numblock/itblock, &., heredoc, CRLF, multibyte, splats) at Ruby 2.7/3.4 and parser_prism",
};

pub struct YamlFileReadCop;

struct Configured {
    /// `target_ruby_version <= 2.7`: `safe_load` is not checked.
    skip_safe_load: bool,
}

impl super::NativeCop for YamlFileReadCop {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            skip_safe_load: config.target_ruby_version() <= 2.7,
        }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self.skip_safe_load)
    }
}

pub fn check(source: &SourceFile, nodes: &NodeIndex<'_>, skip_safe_load: bool) -> Vec<Offense> {
    let mut v = Checker {
        source,
        skip_safe_load,
        offenses: vec![],
    };
    for (_, node) in nodes.calls() {
        v.on_send(&node);
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    skip_safe_load: bool,
    offenses: Vec<Offense>,
}

/// A call's arguments in Parser's sense: its arguments, then a `&blk`.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut out: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        out.push(b);
    }
    out
}

/// The `File.read` argument and the rest of the outer call's arguments.
fn yaml_file_read<'pr>(call: &CallNode<'pr>) -> Option<(Node<'pr>, Vec<Node<'pr>>)> {
    if call.is_safe_navigation() || !is_global_const(&call.receiver()?, &[b"YAML"]) {
        return None;
    }
    let mut args = parser_args(call);
    if args.is_empty() {
        return None;
    }
    let inner = args.remove(0);
    let inner = inner.as_call_node()?;
    if inner.name().as_slice() != b"read"
        || inner.is_safe_navigation()
        || inner.block().is_some_and(|b| b.as_block_node().is_some())
        || !is_global_const(&inner.receiver()?, &[b"File"])
    {
        return None;
    }
    let mut inner_args = parser_args(&inner);
    if inner_args.len() != 1 {
        return None;
    }
    Some((inner_args.remove(0), args))
}

fn text(source: &SourceFile, loc: &Location<'_>, out: &mut Vec<u8>) {
    source.buffer_bytes(loc.start() as usize, loc.end() as usize, out);
}

impl Checker<'_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name().as_slice();
        if matches!(name, b"load" | b"safe_load" | b"parse")
            && !(name == b"safe_load" && self.skip_safe_load)
            && let Some((path, rest)) = yaml_file_read(node)
            && let Some(selector) = node.message_loc()
        {
            let mut prefer = name.to_vec();
            prefer.extend_from_slice(b"_file(");
            text(self.source, &path.location(), &mut prefer);
            for arg in &rest {
                prefer.extend_from_slice(b", ");
                text(self.source, &arg.location(), &mut prefer);
            }
            prefer.push(b')');
            // The edit keeps the source's bytes (binary files may hold
            // non-UTF-8 bytes); only the message is lossy.
            let message = String::from_utf8_lossy(&prefer).into_owned();
            let begin = selector.start() as usize;
            let end = send_range(node).1;
            self.offenses.push(super::util::offense(
                COP_NAME,
                Severity::Convention,
                format!("Use `{message}` instead."),
                begin,
                end,
                Some(vec![Edit {
                    begin,
                    end,
                    replacement: prefer,
                    replacement_json: None,
                }]),
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run(src: &str, skip: bool) -> Vec<(String, String)> {
        let source = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&source, &NodeIndex::build(&result.node()), skip)
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    #[test]
    fn offenses() {
        assert_eq!(
            run("YAML.load(File.read(path))", false),
            vec![(
                "load(File.read(path))".into(),
                "Use `load_file(path)` instead.".into()
            )]
        );
        assert_eq!(
            run("::YAML.safe_load(::File.read(p), aliases: true, &b)", false),
            vec![(
                "safe_load(::File.read(p), aliases: true, &b)".into(),
                "Use `safe_load_file(p, aliases: true, &b)` instead.".into()
            )]
        );
        assert_eq!(
            run("YAML.parse File.read(&b)", false),
            vec![(
                "parse File.read(&b)".into(),
                "Use `parse_file(&b)` instead.".into()
            )]
        );
        assert_eq!(run("YAML.parse(File.read(p))", true).len(), 1);
        assert_eq!(
            run("YAML.load(File.read(p)) { }", false)[0].0,
            "load(File.read(p))"
        );
    }

    #[test]
    fn no_offenses() {
        assert!(run("YAML.safe_load(File.read(p))", true).is_empty());
        assert!(run("YAML&.load(File.read(p))", false).is_empty());
        assert!(run("YAML.load(File&.read(p))", false).is_empty());
        assert!(run("YAML.load(File.read(p) {})", false).is_empty());
        assert!(run("YAML.load(File.read(p, x))", false).is_empty());
        assert!(run("YAML.load(File.read(p, &b))", false).is_empty());
        assert!(run("YAML.load(File.read)", false).is_empty());
        assert!(run("YAML.load((File.read(p)))", false).is_empty());
        assert!(run("Foo::YAML.load(File.read(p))", false).is_empty());
        assert!(run("YAML.load(Foo::File.read(p))", false).is_empty());
        assert!(run("YAML.load_file(File.read(p))", false).is_empty());
        assert!(run("YAML.load(x, File.read(p))", false).is_empty());
    }
}
