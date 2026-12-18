//! `Style/IfUnlessModifierOfIfUnless`, matched on Prism's AST.
//!
//! Upstream's `on_if` flags a modifier `if`/`unless` (a Parser `if` with a
//! keyword `if`/`unless` and no `end`: not a ternary, not an `elsif`) whose
//! `if_branch` is itself a Parser `if`. In Prism that is an `IfNode` with an
//! `if` keyword or an `UnlessNode`, without `end`, whose single statement is
//! an `IfNode` (ternaries included) or an `UnlessNode`. Pattern guards
//! (`in pat if cond`), which Prism also builds as `IfNode`/`UnlessNode`, have
//! a pattern as their statement, never a conditional.
//!
//! The correction is upstream's: `wrap` the branch in `<keyword> <condition>\n`
//! and `\nend`, then `remove` from the branch's end to the condition's end.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{IfNode, Location, Node, StatementsNode, UnlessNode};

pub const COP_NAME: &str = "Style/IfUnlessModifierOfIfUnless";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IfUnlessModifierOfIfUnless),
    notes: "zero diffs: spec corpus and real-world corpus. Verified vs 1.92.3: no config options; native with worker disabled at TargetRubyVersion 2.7/3.3/3.4; copdiff spec+default+src 0 diffs; difftest spec and repos 0 diffs; edge dir (CRLF, binary/Latin-1/Shift_JIS, multibyte, comments and heredocs in branch/condition, csend, numblock/itblock, nested modifiers, ternary/if-else/unless-else/elsif bodies, parenthesized body, pattern guard, endless def, rescue/while modifiers) 0 diffs at 2.7/3.3/3.4; -a/-A on repos and edge dir 0 diffs.",
};

pub struct IfUnlessModifierOfIfUnless;

struct Configured;

impl super::NativeCop for IfUnlessModifierOfIfUnless {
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
            file,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_if_node() {
                v.visit_if(&node);
            } else if let Some(node) = node.as_unless_node() {
                v.visit_unless(&node);
            }
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    /// `on_if` for a modifier conditional with keyword `keyword`.
    fn check(
        &mut self,
        keyword: Location<'_>,
        predicate: &Node<'_>,
        statements: Option<StatementsNode<'_>>,
    ) {
        let Some(statements) = statements else {
            return;
        };
        let body = statements.body();
        if body.len() != 1 {
            return;
        }
        let Some(branch) = body.iter().next() else {
            return;
        };
        if branch.as_if_node().is_none() && branch.as_unless_node().is_none() {
            return;
        }
        let kw = String::from_utf8_lossy(keyword.as_slice()).into_owned();
        let source = self.file.source;
        let (bb, be) = (
            branch.location().start() as usize,
            branch.location().end() as usize,
        );
        let ce = predicate.location().end() as usize;
        let mut before = format!("{kw} ").into_bytes();
        source.buffer_bytes(predicate.location().start() as usize, ce, &mut before);
        before.push(b'\n');
        let mut c = Corrector::new(source.raw.len());
        let _ = c.wrap(bb, be, before, "\nend");
        let _ = c.remove(be, ce);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Avoid modifier `{kw}` after another conditional."),
            begin: keyword.start() as usize,
            end: keyword.end() as usize,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        });
    }
}

impl Checker<'_, '_> {
    fn visit_if(&mut self, node: &IfNode<'_>) {
        if node.end_keyword_loc().is_none()
            && let Some(kw) = node.if_keyword_loc()
            && kw.as_slice() == b"if"
        {
            self.check(kw, &node.predicate(), node.statements());
        }
    }

    fn visit_unless(&mut self, node: &UnlessNode<'_>) {
        if node.end_keyword_loc().is_none() {
            self.check(
                node.unless_keyword_loc(),
                &node.predicate(),
                node.statements(),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::source::SourceFile;

    type Edits = Vec<(usize, usize, String)>;

    fn run(src: &str) -> Vec<(usize, usize, String, Edits)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-iumoiu-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            "AllCops:\n  TargetRubyVersion: 3.4\n",
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let path = dir.join("t.rb");
        let file = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&file.raw);
        let ctx = super::super::FileContext::new(&path, &file, &parse, &config);
        let mut out: Vec<_> = super::super::ConfiguredCop::investigate(&Configured, &ctx)
            .into_iter()
            .map(|o| {
                let edits = o
                    .corrector
                    .as_ref()
                    .unwrap()
                    .as_replacements()
                    .into_iter()
                    .map(|(b, e, r)| (b, e, String::from_utf8(r).unwrap()))
                    .collect();
                (o.begin, o.end, o.message, edits)
            })
            .collect();
        out.sort();
        out
    }

    #[test]
    fn ternary_under_unless() {
        assert_eq!(
            run("a ? b : c unless d\n"),
            vec![(
                10,
                16,
                "Avoid modifier `unless` after another conditional.".into(),
                vec![
                    (0, 0, "unless d\n".into()),
                    (9, 9, "\nend".into()),
                    (9, 18, String::new()),
                ]
            )]
        );
    }

    #[test]
    fn nested_modifiers() {
        let got = run("a ? b : c if d if e\n");
        assert_eq!(got.len(), 2);
        assert_eq!((got[0].0, got[0].1), (10, 12));
        assert_eq!((got[1].0, got[1].1), (15, 17));
    }

    #[test]
    fn no_offense() {
        assert!(run("if a\n  b if c\nend\n").is_empty());
        assert!(run("a if b\n").is_empty());
        assert!(run("(a ? b : c) if d\n").is_empty());
        assert!(run("if a\n  b ? c : d\nend if e\n").len() == 1);
        assert!(run("case x\nin Integer if y\nend\n").is_empty());
    }
}
