//! `Lint/DuplicateCaseCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_case` walks the `when` branches in order,
//! keeps one `Set` of the conditions seen so far across all branches, and
//! reports every condition `Set#add?` rejects.
//!
//! * Parser `case` is Prism's `CaseNode`, with or without a subject; Parser
//!   `case_match` (`case`/`in`, Prism's `CaseMatchNode`) has no `on_case`.
//! * `when_node.conditions` are the `WhenNode`'s conditions, a `*splat`
//!   included (Parser `splat`, compared as a node like any other).
//! * `Set` membership is `hash`/`eql?`, i.e. type and children; it is
//!   reproduced with `util::ParserEq`, with the options `Lint/DuplicateHashKey`
//!   uses (`__FILE__` is the file path, `- 1` folds and a `<<~` heredoc's
//!   stale cached `hash` under parser_whitequark, transcoded sources).
//!   Blocks and `->` lambdas compare structurally (`when foo { 1 }, foo do
//!   1 end`); only `it` blocks, rescue bodies and splat destructuring in
//!   block parameters still compare by source text.
//! * The offense is the condition's range.

use super::nodes::Kind;
use super::util::{ParserEq, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::CaseNode;
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/DuplicateCaseCondition";
const MSG: &str = "Duplicate `when` condition detected.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicateCaseCondition),
    notes: "0 diffs: spec corpus (7 offenses), 10 real-repo runs own/default config (0 offenses); no options, no autocorrect; Set (eql?/hash) via ParserEq::sexp. edge cases (14, incl. blocks/lambdas differing only in layout)",
};

pub struct DuplicateCaseCondition;

pub struct Cfg;

impl super::NativeCop for DuplicateCaseCondition {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut c = Checker {
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: whitequark,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            offenses: vec![],
        };
        for (_, n) in file.nodes().of(Kind::CaseNode) {
            c.check_case(&n.as_case_node().unwrap());
        }
        c.offenses
    }
}

struct Checker<'a> {
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn check_case(&mut self, node: &CaseNode<'_>) {
        let mut seen = HashSet::new();
        for w in node.conditions().iter().filter_map(|n| n.as_when_node()) {
            for cond in &w.conditions() {
                if seen.insert(self.eq.sexp(&cond)) {
                    continue;
                }
                let l = cond.location();
                self.offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.into(),
                    l.start() as usize,
                    l.end() as usize,
                    None,
                ));
            }
        }
    }
}
