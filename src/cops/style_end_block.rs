//! `Style/EndBlock`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_postexe`: every Parser
//! `postexe` node (`END { ... }`) is an offense at its `END` keyword
//! (`loc.keyword`), corrected by replacing the keyword with `at_exit`.
//! Parser's `postexe` is Prism's `PostExecutionNode`, whose `keyword_loc` is
//! the same `END` range. The cop reads no parameters; `Severity`,
//! `AutoCorrect` and `Safe`/`SafeAutoCorrect` are applied by the runner.

use super::nodes::Kind;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};

pub const COP_NAME: &str = "Style/EndBlock";

pub const COP: super::Cop = super::Cop {
    native: Some(&EndBlock),
    status: super::Status::Verified,
    notes: "0 diffs: copdiff spec+default+src, difftest default/specs, -a/-A difftest default+minicorpus; edge file (nested END, heredoc, multibyte, CRLF, iso-8859-1, END in def/class, `;`-shared lines) at 2.7/3.4, parser_prism, parser_whitequark, Severity/AutoCorrect: false/Safe: false/SafeAutoCorrect: false; no cop options",
};

const MSG: &str = "Avoid the use of `END` blocks. Use `Kernel#at_exit` instead.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct EndBlock;

impl super::NativeCop for EndBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = vec![];
        for (_, node) in file.nodes().of(Kind::PostExecutionNode) {
            let node = node.as_post_execution_node().unwrap();
            let kw = node.keyword_loc();
            let (begin, end) = ((kw.start() as usize), (kw.end() as usize));
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin,
                end,
                correctable: true,
                edits: vec![Edit {
                    begin,
                    end,
                    replacement: b"at_exit".to_vec(),
                    replacement_json: None,
                }],
                ..Default::default()
            });
        }
        offenses
    }
}
