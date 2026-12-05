//! `Style/OneClassPerFile`, matched on Prism's AST.
//!
//! Upstream (`on_class`/`on_module`) collects every top-level `class` or
//! `module` whose short name is not in `AllowedClasses`, and flags each one
//! after the first, from the `class`/`module` keyword to the end of its name
//! (`loc.name`, the whole constant path, `::Foo` and `Foo::Bar` included).
//!
//! "Top level" is Parser's: the node is the AST root, or its parent is a
//! `begin` that is the root. In Prism that is a statement of the program's
//! `StatementsNode` (several statements are Parser's implicit root `begin`,
//! one is the root itself), plus, when the program is a single
//! parenthesized expression, a statement inside those parentheses (Parser's
//! root is then that `begin`). A definition in nested parentheses or in a
//! parenthesized statement among others is not top level. `class << self`
//! is an `sclass` and never counts.
//!
//! `AllowedClasses` is compared with the definition's short name (the last
//! segment), so an entry like `Foo::Bar` never matches anything, as
//! upstream. Entries must be strings or symbols (`String#intern`,
//! `Symbol#intern`); any other value (`nil`, a number, a hash) makes
//! upstream raise when it checks a top-level definition, so such a
//! configuration goes to the bridge. No autocorrect.

use crate::config::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::Node;

pub const COP_NAME: &str = "Style/OneClassPerFile";

const MSG: &str = "Do not define multiple classes/modules at the top level in a single file.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OneClassPerFile),
    notes: "0 diffs: spec corpus (122), 5 repos src/default, default repos with a non-empty `AllowedClasses` \
            (-c); edge cases (parenthesized programs, nested parens, kwbegin, modifiers, `self::`/`::` paths, \
            `__END__`, Latin-1 names, Ruby 2.7/3.4) match upstream; no autocorrect",
};

pub struct OneClassPerFile;

struct Configured {
    allowed_classes: Vec<String>,
}

impl super::NativeCop for OneClassPerFile {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config.fetch('AllowedClasses', []).map(&:intern)`
        let allowed_classes = match cop_config.get("AllowedClasses") {
            None => Vec::new(),
            Some(Value::Array(a)) => a
                .iter()
                .map(|v| match v {
                    Value::Str(s) | Value::Sym(s) => Ok(s.clone()),
                    _ => Err("AllowedClasses entry without `intern`".to_string()),
                })
                .collect::<Result<_, _>>()?,
            Some(_) => return Err("AllowedClasses is not an array".to_string()),
        };
        Ok(Box::new(Configured { allowed_classes }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), &self.allowed_classes, &|b| {
            file.source.decode_bytes(b).into_owned()
        })
    }
}

/// The program's top-level statements in Parser's sense (see the module
/// docs).
fn top_level_statements<'pr>(root: &Node<'pr>) -> Vec<Node<'pr>> {
    let Some(program) = root.as_program_node() else {
        return vec![];
    };
    let stmts: Vec<Node<'pr>> = program.statements().body().iter().collect();
    if let [only] = stmts.as_slice()
        && let Some(parens) = only.as_parentheses_node()
    {
        return match parens.body() {
            Some(body) => match body.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![body],
            },
            None => vec![],
        };
    }
    stmts
}

/// `decode` turns a constant name's source bytes into UTF-8, as Parser's
/// buffer re-encodes them, so names in non-UTF-8 files compare with the
/// (UTF-8) `AllowedClasses` entries as upstream's do.
pub fn check(
    root: &Node<'_>,
    allowed_classes: &[String],
    decode: &dyn Fn(&[u8]) -> String,
) -> Vec<Offense> {
    let mut offenses = vec![];
    let mut definitions = 0usize;
    for node in top_level_statements(root) {
        let (begin, name_end, short_name) = if let Some(c) = node.as_class_node() {
            (
                c.location().start() as usize,
                c.constant_path().location().end() as usize,
                c.name(),
            )
        } else if let Some(m) = node.as_module_node() {
            (
                m.location().start() as usize,
                m.constant_path().location().end() as usize,
                m.name(),
            )
        } else {
            continue;
        };
        let short_name = decode(short_name.as_slice());
        if allowed_classes.iter().any(|a| *a == short_name) {
            continue;
        }
        definitions += 1;
        if definitions > 1 {
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin,
                end: name_end,
                correctable: false,
                ..Default::default()
            });
        }
    }
    offenses
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found_with(src: &str, allowed: &[&str]) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let allowed: Vec<String> = allowed.iter().map(|s| s.to_string()).collect();
        check(&result.node(), &allowed, &|b| {
            String::from_utf8_lossy(b).into_owned()
        })
        .into_iter()
        .map(|o| src[o.begin..o.end].to_string())
        .collect()
    }

    fn found(src: &str) -> Vec<String> {
        found_with(src, &[])
    }

    #[test]
    fn multiple_top_level() {
        assert_eq!(found("class Foo\nend\nclass Bar\nend\n"), vec!["class Bar"]);
        assert_eq!(
            found("module Foo; end; class Bar < X; end; module ::Baz; end"),
            vec!["class Bar", "module ::Baz"]
        );
        assert_eq!(
            found("require 'x'\nclass Foo::Baz\nend\nclass Bar::Qux\nend\n"),
            vec!["class Bar::Qux"]
        );
    }

    #[test]
    fn single_or_nested() {
        assert!(found("class Foo\n  class Bar; end\n  class Baz; end\nend\n").is_empty());
        assert!(found("").is_empty());
        assert!(found("class Foo; end\nclass << self\nend\n").is_empty());
    }

    #[test]
    fn parentheses() {
        assert_eq!(found("(class A; end; class B; end)"), vec!["class B"]);
        assert!(found("((class A; end; class B; end))").is_empty());
        assert_eq!(
            found("(class A; end; class B; end); class C; end"),
            Vec::<String>::new()
        );
        assert_eq!(
            found("class C; end; (class A; end); class D; end"),
            vec!["class D"]
        );
    }

    #[test]
    fn allowed_classes() {
        assert!(found_with("class Foo; end\nclass E; end\n", &["E"]).is_empty());
        assert_eq!(
            found_with("class Foo; end\nclass X::E; end\nclass B; end\n", &["E"]),
            vec!["class B"]
        );
        assert_eq!(
            found_with("class Foo; end\nclass X::E; end\n", &["X::E"]),
            vec!["class X::E"]
        );
    }
}
