//! `Style/TrailingBodyOnModule`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `module` with the `TrailingBody`
//! mixin and corrects with `LineBreakCorrector.correct_trailing_body`,
//! exactly as `Style/TrailingBodyOnClass` does for classes; both share
//! [`super::style_trailing_body_on_method_definition::trailing_body`], which documents
//! how Prism's `ModuleNode#body` maps onto Parser's body.

use super::style_trailing_body_on_method_definition::trailing_body;
use crate::offense::Offense;
use ruby_prism::{ModuleNode, Visit};

pub const COP_NAME: &str = "Style/TrailingBodyOnModule";

pub const COP: super::Cop = super::Cop {
    native: Some(&TrailingBodyOnModule),
    status: super::Status::Verified,
    notes: "0 diffs: copdiff spec corpus + corpus src/default, difftest --only (corpus + specs), -a/-A difftests (corpus + spec mini corpus); edge fixtures with none/-a/-A for TargetRubyVersion 2.7/3.4, parser_prism 3.4, Layout/IndentationWidth Width 4/0/nil, cop IndentationWidth 3/false/\"4\" (string: bridge fallback, upstream TypeError), AutoCorrect false, CRLF, BOM, tabs, multibyte, heredocs, rescue/ensure, comments, `;;`, backslash continuation, nested module/class/sclass, _1/it, &. (upstream infinite loops reproduced)",
};

const MSG: &str = "Place the first line of module body on its own line.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingBodyOnModule;

pub struct Config {
    width: usize,
    prism: bool,
}

impl super::NativeCop for TrailingBodyOnModule {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config {
            width: trailing_body::configured_indentation_width(cop_config, config)?,
            prism: trailing_body::prism_engine(config)?,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Config,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.on_module(node);
        ruby_prism::visit_module_node(self, node);
    }
}

impl Checker<'_, '_> {
    fn on_module(&mut self, node: &ModuleNode<'_>) {
        let Some(body) = node.body() else {
            return;
        };
        let file = self.file;
        let Some(body) = trailing_body::body(&body, &file.source.raw, self.cfg.prism) else {
            return;
        };
        let loc = node.location();
        let range = (loc.start() as usize, loc.end() as usize);
        if !trailing_body::trailing_body(file.source.line_index(), range, &body) {
            return;
        }
        let keyword = node.module_keyword_loc().start() as usize;
        if let Some(o) =
            trailing_body::offense(file, COP_NAME, MSG, range, keyword, &body, self.cfg.width)
        {
            self.offenses.push(o);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{ConfiguredCop, FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense source, source corrected by that offense alone) per
    /// offense, and the number of cop errors.
    fn run(src: &str, ruby: &str) -> (Vec<(String, String)>, usize) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-trailing-body-module-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: {ruby}\n"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = TrailingBodyOnModule
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let out = offenses
            .iter()
            .map(|o| {
                let c = o.corrector.as_ref().unwrap();
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(c.rewrite(src.as_bytes())).unwrap(),
                )
            })
            .collect();
        let errors = file.errors.borrow().len();
        let _ = std::fs::remove_dir_all(&dir);
        (out, errors)
    }
    #[test]
    fn module_body() {
        let (offs, _) = run("module Foo extend self\nend\n", "3.4");
        assert_eq!(
            offs,
            vec![(
                "extend self".into(),
                "module Foo \n  extend self\nend\n".into()
            )]
        );
        let (offs, _) = run("x; module M; class C; y\nend; end\n", "2.7");
        assert_eq!(offs[0].0, "class C; y\nend");
        assert!(run("module M; end\n", "3.4").0.is_empty());
    }
}
