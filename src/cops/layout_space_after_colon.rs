//! `Layout/SpaceAfterColon` (rubocop 1.92.3), matched directly on Prism's AST.
//!
//! Upstream checks the colon of every `pair` written with one (`a: 1`,
//! `"a": 1`, including keyword arguments and hash patterns, but not the
//! shorthand `{a:}`) and of every `kwoptarg` (`def m(a: 1)`, `->(a: 1) {}`,
//! `|a: 1|`). Required keyword arguments (`kwarg`) and ternaries are not
//! checked. A colon whose next character is not whitespace (`/\s/`) is an
//! offense, corrected with `insert_after(colon, ' ')`.
//!
//! | upstream | Prism |
//! |---|---|
//! | `on_pair` with `colon?` | `AssocNode` without an `operator_loc` (a `=>` pair has one), in a `HashNode`, `KeywordHashNode` or `HashPatternNode`; the colon is the last byte of the key (`a:`, `"a":`) |
//! | `value_omission?` | the value is an `ImplicitNode` |
//! | `on_kwoptarg` | `OptionalKeywordParameterNode`; Prism's `name_loc` (`a:`) ends with the colon |
//!
//! No tokens: only node locations and the next byte of the source. The
//! character after the colon is one of `/\s/`'s ASCII characters exactly
//! when its first raw byte is, and a CRLF's `\r` is whitespace as its `\n`
//! is in the buffer's source.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{AssocNode, OptionalKeywordParameterNode};

pub const COP_NAME: &str = "Layout/SpaceAfterColon";

const MSG: &str = "Space missing after colon.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceAfterColon),
    notes: "0 diffs incl. -a/-A: spec corpus (2 offenses), edge cases (40: string/interpolated keys, kwargs, patterns, kwoptargs in defs/lambdas/blocks, ternaries, CRLF, BOM, Shift_JIS), 5 default repos, 2 config variants",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceAfterColon;

struct Settings;

impl super::NativeCop for SpaceAfterColon {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: &file.source.raw,
            offenses: vec![],
        };
        use super::nodes::Kind;
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::AssocNode, Kind::OptionalKeywordParameterNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_assoc_node() {
                v.on_pair(&node);
            } else if let Some(node) = node.as_optional_keyword_parameter_node() {
                v.on_kwoptarg(&node);
            }
        }
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `register_offense(colon) unless followed_by_space?(colon)`, for the
    /// colon at byte `colon`.
    fn check_colon(&mut self, colon: usize) {
        if self.followed_by_space(colon + 1) {
            return;
        }
        // `register_offense`: `corrector.insert_after(colon, ' ')`.
        let mut corrector = Corrector::new(self.src.len());
        let _ = corrector.insert_after(colon, colon + 1, " ");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: colon,
            end: colon + 1,
            correctable: true,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }

    /// `followed_by_space?`: `/\s/.match?(source[colon.end_pos])` (false
    /// at the end of the source).
    fn followed_by_space(&self, pos: usize) -> bool {
        matches!(
            self.src.get(pos),
            Some(b' ' | b'\t' | b'\n' | b'\r' | b'\x0b' | b'\x0c')
        )
    }
}

impl Checker<'_> {
    /// `on_pair`: `return if !node.colon? || node.value_omission?`.
    fn on_pair(&mut self, node: &AssocNode<'_>) {
        if node.operator_loc().is_none() && node.value().as_implicit_node().is_none() {
            self.check_colon(node.key().location().end() as usize - 1);
        }
    }

    /// `on_kwoptarg`: `node.loc.name.end.resize(1)`.
    fn on_kwoptarg(&mut self, node: &OptionalKeywordParameterNode<'_>) {
        self.check_colon(node.name_loc().end() as usize - 1);
    }
}
