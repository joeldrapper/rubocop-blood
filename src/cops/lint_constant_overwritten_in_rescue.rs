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
//!
//! Under `ParserEngine: parser_whitequark` (the default below Ruby 3.3) the
//! Parser gem lexes a name starting with a non-ASCII letter (`Ünicode`) as
//! an identifier, so `rescue => Ünicode` is an `lvasgn` and
//! `rescue => A::Ñame` a `send` (`A.Ñame=`): neither is a `casgn`. Prism
//! makes both constant targets, so the target's own name is checked for a
//! non-ASCII first byte there (a non-ASCII scope, `Ñ::B`, is still a
//! `casgn`).

use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{RescueNode, Visit};

pub const COP_NAME: &str = "Lint/ConstantOverwrittenInRescue";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ConstantOverwrittenInRescue),
    notes: "0 diffs (no options; native-confirmed): spec corpus; rails, mastodon, discourse, sinatra, rubocop-rspec with own and default config; edge files (constant, ::, nested and expression-scoped targets, rescue lists, splat/nil lists, non-constant targets, modifier rescue, begin/block/numblock/itblock/lambda/class/module bodies, else/ensure, comment-only/;/then/nil/() bodies, spacing, comments and line continuation around `=>`, non-ASCII names, CRLF, BOM, ISO-8859-1, no final newline, __END__, dynamic-constant syntax errors) at default target, 2.7, 3.4, 3.4 parser_prism and 3.4 parser_whitequark, with -a/-A; difftest -a and -A on rails/mastodon/discourse and the rubocop spec corpus",
};

pub struct ConstantOverwrittenInRescue;

struct Cfg {
    /// `ParserEngine: parser_whitequark`: non-ASCII-initial names are not
    /// constants.
    whitequark: bool,
}

impl super::NativeCop for ConstantOverwrittenInRescue {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node(), self.whitequark)
    }
}

pub fn check(source: &SourceFile, root: &ruby_prism::Node<'_>, whitequark: bool) -> Vec<Offense> {
    let mut w = Walker {
        source,
        whitequark,
        offenses: vec![],
    };
    w.visit(root);
    w.offenses
}

struct Walker<'s> {
    source: &'s SourceFile,
    whitequark: bool,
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
        // The first byte of the target's own name.
        let first = if let Some(c) = reference.as_constant_target_node() {
            c.name().as_slice().first().copied()
        } else if let Some(c) = reference.as_constant_path_target_node() {
            c.name().and_then(|n| n.as_slice().first().copied())
        } else {
            return;
        };
        if self.whitequark && !first.is_some_and(|b| b.is_ascii()) {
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
        run_with(src, false)
    }

    fn run_with(src: &str, whitequark: bool) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&source, &result.node(), whitequark)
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
    fn non_ascii_names_under_parser_whitequark() {
        for code in [
            "begin; rescue => \u{dc}nicode; end",
            "begin; rescue => A::\u{d1}ame; end",
        ] {
            assert_eq!(run_with(code, false).len(), 1, "{code}");
            assert!(run_with(code, true).is_empty(), "{code}");
        }
        for code in [
            "begin; rescue => \u{d1}::B; end",
            "begin; rescue => A::\u{d1}::B; end",
            "begin; rescue => Caf\u{e9}; end",
        ] {
            assert_eq!(run_with(code, true).len(), 1, "{code}");
        }
    }

    /// `configure` must succeed natively (no bridge) under the default
    /// config (the cop has no options) and with the cop enabled explicitly,
    /// and still flag a constant target.
    #[test]
    fn configures_natively() {
        use crate::config::{ConfigOptions, ConfigStore};
        use crate::cops::{FileContext, NativeCop};
        let variants = ["", "Lint/ConstantOverwrittenInRescue: {Enabled: true}\n"];
        for (i, extra) in variants.iter().enumerate() {
            let dir = std::env::temp_dir().join(format!(
                "rubocop-native-constant-overwritten-{}-{i}",
                std::process::id()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            let yml = format!("AllCops: {{NewCops: disable}}\n{extra}");
            std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
            let mut opts = ConfigOptions::new(dir.clone());
            opts.home = None;
            opts.xdg_config_home = None;
            let store = ConfigStore::new(opts).unwrap();
            let config = store.for_dir(&dir).unwrap();
            let cop_config = config.for_badge_owned(COP_NAME);
            let cop = ConstantOverwrittenInRescue
                .configure(&cop_config, &config)
                .unwrap_or_else(|e| panic!("variant {i} bridged: {e}"));
            let path = dir.join("t.rb");
            let src = "begin\n  x\nrescue => Foo\nend\n";
            let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
            let parse = ruby_prism::parse(&source.raw);
            let file = FileContext::new(&path, &source, &parse, &config);
            let offenses = cop.investigate(&file);
            let _ = std::fs::remove_dir_all(&dir);
            assert_eq!(offenses.len(), 1, "variant {i}");
        }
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
