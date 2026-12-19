//! `Style/TrailingBodyOnClass`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `class` and `sclass` with the
//! `TrailingBody` mixin: the node spans several lines and its body (the
//! last child) starts on the node's first line. The offense is
//! `first_part_of(body)`: the first child of a `begin` body, otherwise the
//! whole body. The correction is `LineBreakCorrector.correct_trailing_body`.
//! Both live in the shared [`trailing_body`] mixin (in
//! `style_trailing_body_on_method_definition.rs`), also used by
//! `Style/TrailingBodyOnModule`.
//!
//! Prism's `ClassNode#body` / `SingletonClassNode#body` maps onto Parser's
//! body as follows:
//!
//! * A `StatementsNode` with one statement is that statement; with several
//!   it is an implicit `begin` (first part: the first statement).
//! * A `ParenthesesNode` is a `begin` with parentheses (first part: its
//!   first statement). `()` is an empty `(begin)`: `children.first` is nil
//!   and upstream raises `NoMethodError` (reproduced as a cop error).
//! * A `BeginNode` without `begin` is Parser's `rescue`/`ensure` (from
//!   `begin_body`), whose range [`trailing_body::body`] rebuilds as each
//!   parser engine does.

use super::nodes::Kind;
use super::style_trailing_body_on_method_definition::trailing_body;
use crate::offense::Offense;
use ruby_prism::Node;

pub const COP_NAME: &str = "Style/TrailingBodyOnClass";

pub const COP: super::Cop = super::Cop {
    native: Some(&TrailingBodyOnClass),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff spec/src/default, difftest native + rubocop specs, -a/-A (corpus + minicorpus, native_autocorrect); Layout/IndentationWidth Width 0/1/2/4 and cop IndentationWidth 3; edge file (sclass, rescue/ensure, heredoc, CRLF, multibyte, &., _1/it, ;) at 2.7, 3.4 and parser_prism",
};

const MSG: &str = "Place the first line of class body on its own line.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingBodyOnClass;

pub struct Config {
    width: usize,
    prism: bool,
}

impl super::NativeCop for TrailingBodyOnClass {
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
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::ClassNode, Kind::SingletonClassNode]) {
            let n = nodes.node(id);
            if let Some(node) = n.as_class_node() {
                let l = node.location();
                v.on_class(
                    node.body(),
                    (l.start() as usize, l.end() as usize),
                    node.class_keyword_loc().start() as usize,
                );
            } else if let Some(node) = n.as_singleton_class_node() {
                let l = node.location();
                v.on_class(
                    node.body(),
                    (l.start() as usize, l.end() as usize),
                    node.class_keyword_loc().start() as usize,
                );
            }
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Config,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn on_class(&mut self, body: Option<Node<'_>>, range: (usize, usize), keyword: usize) {
        let Some(body) = body else {
            return;
        };
        let file = self.file;
        let Some(body) = trailing_body::body(&body, &file.source.raw, self.cfg.prism) else {
            return;
        };
        if !trailing_body::trailing_body(file.source.line_index(), range, &body) {
            return;
        }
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
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense source, source corrected by that offense alone) per
    /// offense, and the number of cop errors.
    fn run(src: &str, ruby: &str) -> (Vec<(String, String)>, usize) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-trailing-body-class-{}-{}",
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
        let cop = TrailingBodyOnClass.configure(&cop_config, &config).unwrap();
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
    fn class_and_sclass() {
        let (offs, _) = run("class Foo; a; b # c\nend\n", "3.4");
        assert_eq!(
            offs,
            vec![("a".into(), "# c\nclass Foo \n  a; b \nend\n".into())]
        );
        let (offs, _) = run("  class << self; x\n  end\n", "2.7");
        assert_eq!(
            offs,
            vec![("x".into(), "  class << self \n    x\n  end\n".into())]
        );
    }

    #[test]
    fn accepted_and_errors() {
        assert!(run("class A; end\nclass B\n  a\nend\n", "3.4").0.is_empty());
        let (offs, errors) = run("class E; ()\nend\n", "3.4");
        assert!(offs.is_empty());
        assert_eq!(errors, 1);
    }
}
