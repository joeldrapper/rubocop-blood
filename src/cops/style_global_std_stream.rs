//! `Style/GlobalStdStream`, matched on Prism's AST.
//!
//! Upstream's `on_const` flags every Parser `const` named `STDIN`, `STDOUT`
//! or `STDERR` with no namespace or a `cbase` one (`STDOUT`, `::STDOUT`),
//! except the direct value of `$stdout = STDOUT` (a `gvasgn` of the
//! matching global whose value is an unscoped `const`). In Prism a Parser
//! `const` is a `ConstantReadNode` or a `ConstantPathNode`, except the
//! targets of `ConstantPath*WriteNode`s (Parser `casgn`, whose scope is
//! still a `const`). The offense covers the const's source: for the
//! hash shorthand `{STDOUT:}` Prism's node includes the colon, Parser's
//! does not.
//!
//! The replacement is a Symbol (`corrector.replace(node, gvar_name.to_sym)`),
//! so the correction is a corrector with a Symbol replacement: it rewrites
//! Ruby like the String, but clobbers an equal String replacement of the
//! same range, and ends the run on a Markdown file (rubocop-md calls `gsub!`
//! on it).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    ConstantPathAndWriteNode, ConstantPathNode, ConstantPathOperatorWriteNode,
    ConstantPathOrWriteNode, ConstantPathWriteNode, ConstantReadNode, GlobalVariableWriteNode,
    Node, Visit,
};

pub const COP_NAME: &str = "Style/GlobalStdStream";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&GlobalStdStream),
    notes: "0 offense diffs: spec corpus, spec suite, 5 repos src/default, Ruby 2.7/3.4, \
            parser_prism, Safe/SafeAutoCorrect, adversarial inputs (CRLF, Shift_JIS, binary, \
            heredocs, `{STDOUT:}`). -a 0 diffs; -A 0 diffs except rails src: with rubocop-md, \
            upstream's Symbol replacement (`gvar_name.to_sym`) makes rubocop-md's `rewrite` \
            raise (`gsub!` on a Symbol) on a Markdown file and aborts the whole run (exit 2). \
            Runner gap: bridge corrections differ the same way, so native autocorrect stays on.",
};

pub struct GlobalStdStream;

struct Configured {
    /// `safe_autocorrect?`.
    safe: bool,
}

impl super::NativeCop for GlobalStdStream {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(&file.parse.node());
        let len = file.source.raw.len();
        for o in &mut offenses {
            o.correction_safe = self.safe;
            o.corrector = super::util::symbol_corrector(len, &o.edits, |_| true);
        }
        offenses
    }
}

pub fn check(root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    v.visit(root);
    v.offenses
}

/// The global for a standard stream constant's name.
fn gvar_for(name: &[u8]) -> Option<&'static str> {
    match name {
        b"STDIN" => Some("$stdin"),
        b"STDOUT" => Some("$stdout"),
        b"STDERR" => Some("$stderr"),
        _ => None,
    }
}

struct Checker {
    offenses: Vec<Offense>,
}

impl Checker {
    fn add(&mut self, name: &[u8], begin: usize, end: usize) {
        let Some(gvar) = gvar_for(name) else {
            return;
        };
        let message = format!(
            "Use `{gvar}` instead of `{}`.",
            String::from_utf8_lossy(name)
        );
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: gvar.as_bytes().to_vec(),
                replacement_json: None,
            }]),
        ));
    }

    /// A `casgn` target: not a `const` itself, but its scope is visited.
    fn visit_target(&mut self, target: &ConstantPathNode<'_>) {
        if let Some(parent) = target.parent() {
            self.visit(&parent);
        }
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_constant_read_node(&mut self, node: &ConstantReadNode<'pr>) {
        let name = node.name().as_slice();
        // Not the location: in `{STDOUT:}` Prism's includes the colon.
        let begin = node.location().start() as usize;
        self.add(name, begin, begin + name.len());
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        match node.parent() {
            Some(parent) => self.visit(&parent),
            None => {
                if let Some(name) = node.name() {
                    let loc = node.location();
                    self.add(name.as_slice(), loc.start() as usize, loc.end() as usize);
                }
            }
        }
    }

    fn visit_global_variable_write_node(&mut self, node: &GlobalVariableWriteNode<'pr>) {
        let value = node.value();
        if let Some(c) = value.as_constant_read_node()
            && gvar_for(c.name().as_slice()).map(str::as_bytes) == Some(node.name().as_slice())
        {
            return;
        }
        self.visit(&value);
    }

    fn visit_constant_path_write_node(&mut self, node: &ConstantPathWriteNode<'pr>) {
        self.visit_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_or_write_node(&mut self, node: &ConstantPathOrWriteNode<'pr>) {
        self.visit_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_and_write_node(&mut self, node: &ConstantPathAndWriteNode<'pr>) {
        self.visit_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        self.visit_target(&node.target());
        self.visit(&node.value());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&result.node())
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    fn ranges(src: &str) -> Vec<String> {
        run(src).into_iter().map(|(r, _)| r).collect()
    }

    #[test]
    fn flags_unscoped_and_cbase() {
        assert_eq!(
            run("STDOUT.puts('hello')"),
            vec![(
                "STDOUT".to_string(),
                "Use `$stdout` instead of `STDOUT`.".to_string()
            )]
        );
        assert_eq!(ranges("::STDERR.puts"), vec!["::STDERR"]);
        assert_eq!(ranges("def m(out = STDIN); end"), vec!["STDIN"]);
        assert_eq!(ranges("{STDOUT:}"), vec!["STDOUT"]);
        assert_eq!(ranges("STDOUT::Foo"), vec!["STDOUT"]);
        assert_eq!(ranges("::STDOUT::Foo"), vec!["::STDOUT"]);
        assert_eq!(ranges("class ::STDOUT; end"), vec!["::STDOUT"]);
        assert_eq!(ranges("STDOUT::A ||= 1"), vec!["STDOUT"]);
        assert_eq!(ranges("STDOUT::A = STDERR"), vec!["STDOUT", "STDERR"]);
    }

    #[test]
    fn ignores_namespaced_targets_and_matching_assignment() {
        assert!(ranges("Foo::STDOUT.puts").is_empty());
        assert!(ranges("::Foo::STDOUT.puts").is_empty());
        assert!(ranges("foo::STDOUT.puts").is_empty());
        assert!(ranges("$stdin = STDIN").is_empty());
        assert!(ranges("::STDOUT ||= 1").is_empty());
        assert!(ranges("::STDOUT = 1").is_empty());
        assert!(ranges("STDOUT = 1").is_empty());
        assert_eq!(ranges("$stdout = STDERR"), vec!["STDERR"]);
        assert_eq!(ranges("$stdout = ::STDOUT"), vec!["::STDOUT"]);
        assert_eq!(ranges("$stdout = (STDOUT)"), vec!["STDOUT"]);
        assert_eq!(ranges("$stdout ||= STDOUT"), vec!["STDOUT"]);
    }
}
