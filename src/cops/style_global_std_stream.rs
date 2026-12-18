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

use super::nodes::{Id, Kind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};

pub const COP_NAME: &str = "Style/GlobalStdStream";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&GlobalStdStream),
    notes: "0 diffs (offenses, -a, -A): spec corpus, spec suite, 5 repos src/default, \
            Ruby 2.7/3.4, parser_prism, Safe/SafeAutoCorrect, adversarial inputs (CRLF, \
            Shift_JIS, binary, heredocs, `{STDOUT:}`). Upstream's Symbol replacement \
            (`gvar_name.to_sym`) makes rubocop-md's `rewrite` raise (`gsub!` on a Symbol) under \
            -A on a Markdown file, aborting the run (exit 2, rails src); reproduced via #375.",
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
        let mut offenses = check(file.nodes());
        let len = file.source.raw.len();
        for o in &mut offenses {
            o.correction_safe = self.safe;
            o.corrector = super::util::symbol_corrector(len, &o.edits, |_| true);
        }
        offenses
    }
}

pub fn check(nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    for id in nodes.ids_of_any(&[Kind::ConstantReadNode, Kind::ConstantPathNode]) {
        v.check_node(nodes, id);
    }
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

    fn check_node(&mut self, nodes: &NodeIndex<'_>, id: Id) {
        let node = nodes.node(id);
        if let Some(node) = node.as_constant_read_node() {
            // The direct value of `$stdout = STDOUT` is not visited.
            if let Some(w) = nodes
                .parent_node(id)
                .and_then(|p| p.as_global_variable_write_node())
                && gvar_for(node.name().as_slice()).map(str::as_bytes) == Some(w.name().as_slice())
            {
                return;
            }
            let name = node.name().as_slice();
            // Not the location: in `{STDOUT:}` Prism's includes the colon.
            let begin = node.location().start() as usize;
            self.add(name, begin, begin + name.len());
        } else if let Some(node) = node.as_constant_path_node() {
            // A `casgn` target (its parent's first child): not a `const`
            // itself, but its scope is visited.
            if let Some(p) = nodes.parent(id)
                && p + 1 == id
                && matches!(
                    nodes.kind(p),
                    Kind::ConstantPathWriteNode
                        | Kind::ConstantPathOrWriteNode
                        | Kind::ConstantPathAndWriteNode
                        | Kind::ConstantPathOperatorWriteNode
                )
            {
                return;
            }
            if node.parent().is_none()
                && let Some(name) = node.name()
            {
                let loc = node.location();
                self.add(name.as_slice(), loc.start() as usize, loc.end() as usize);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&NodeIndex::build(&result.node()))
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
