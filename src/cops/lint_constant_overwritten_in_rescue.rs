//! `Lint/ConstantOverwrittenInRescue`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(resbody nil? $(casgn _ _) nil?)`: a
//! rescue clause with no exception list, a constant as its `=>` target
//! (`Foo`, `::Foo`, `Foo::Bar`, `expr::Foo`) and no body. The offense is on
//! the `=>` (`loc.assoc`), the message quotes the constant's source, and the
//! correction removes from the end of the `rescue` keyword to the end of
//! `=>`, so `rescue => Foo` becomes `rescue Foo`.
//!
//! Parser-vs-Prism mapping: `resbody` is a Prism RescueNode (the modifier
//! form, RescueModifierNode, has no `=>` target). No exception list =
//! `exceptions` empty; the `casgn` target is a ConstantTargetNode or
//! ConstantPathTargetNode `reference`; a `nil` body is `statements` being
//! `None` (a rescue clause holding only comments or `;` has none, while any
//! expression, `()` included, gives Parser a body too).

use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{RescueNode, Visit};

pub const COP_NAME: &str = "Lint/ConstantOverwrittenInRescue";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&ConstantOverwrittenInRescue),
    notes: "0 diffs: spec corpus, corpus (own/default config and --only)",
};

pub struct ConstantOverwrittenInRescue;

struct Cfg;

impl super::NativeCop for ConstantOverwrittenInRescue {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node())
    }
}

pub fn check(source: &SourceFile, root: &ruby_prism::Node<'_>) -> Vec<Offense> {
    let mut w = Walker {
        source,
        offenses: vec![],
    };
    w.visit(root);
    w.offenses
}

struct Walker<'s> {
    source: &'s SourceFile,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        self.on_resbody(node);
        ruby_prism::visit_rescue_node(self, node);
    }
}

impl Walker<'_> {
    fn on_resbody(&mut self, node: &RescueNode<'_>) {
        if !node.exceptions().is_empty() || node.statements().is_some() {
            return;
        }
        let Some(reference) = node.reference() else {
            return;
        };
        if reference.as_constant_target_node().is_none()
            && reference.as_constant_path_target_node().is_none()
        {
            return;
        }
        let Some(assoc) = node.operator_loc() else {
            return;
        };
        let constant = reference.location();
        // The message quotes the constant in Parser's (UTF-8 transcoded)
        // buffer text, so non-UTF-8 sources decode through the source.
        let constant = self
            .source
            .text(constant.start() as usize, constant.end() as usize);
        let (begin, end) = (assoc.start() as usize, assoc.end() as usize);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message: format!("`{constant}` is overwritten by `rescue =>`."),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin: node.keyword_loc().end() as usize,
                end,
                replacement: vec![],
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, corrected source) per offense.
    fn run(src: &str) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&source, &result.node())
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                let fixed = format!("{}{}", &src[..e.begin], &src[e.end..]);
                (src[o.begin..o.end].to_string(), o.message, fixed)
            })
            .collect()
    }

    #[test]
    fn flags_constant_targets() {
        let r = run("begin\n  something\nrescue => StandardError\nend\n");
        assert_eq!(
            r,
            vec![(
                "=>".to_string(),
                "`StandardError` is overwritten by `rescue =>`.".to_string(),
                "begin\n  something\nrescue StandardError\nend\n".to_string()
            )]
        );
        for (code, constant) in [
            ("begin; rescue => ::Foo; end", "::Foo"),
            ("begin; rescue => Foo::Bar; end", "Foo::Bar"),
            ("begin; rescue => foo.class::Bar; end", "foo.class::Bar"),
            ("def x; rescue => Foo; end", "Foo"),
            ("x do; rescue => Foo; end", "Foo"),
            ("begin; rescue => Foo # c\nend", "Foo"),
            ("begin; rescue => Foo then; end", "Foo"),
        ] {
            let r = run(code);
            assert_eq!(r.len(), 1, "{code}");
            assert_eq!(
                r[0].1,
                format!("`{constant}` is overwritten by `rescue =>`.")
            );
        }
        assert_eq!(
            run("begin; rescue A; rescue => B; end")[0].2,
            "begin; rescue A; rescue B; end"
        );
    }

    #[test]
    fn ignores_other_shapes() {
        for code in [
            "begin; rescue Foo => Bar; end",
            "begin; rescue A, B => Bar; end",
            "begin; rescue; end",
            "begin; rescue => e; end",
            "begin; rescue => @a; end",
            "begin; rescue => foo.bar; end",
            "begin; rescue => Foo; x; end",
            "begin; rescue => Foo; nil; end",
            "begin; rescue => Foo; (); end",
            "x rescue Foo",
        ] {
            assert!(run(code).is_empty(), "{code}");
        }
    }
}
