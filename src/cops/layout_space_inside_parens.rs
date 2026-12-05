//! `Layout/SpaceInsideParens`, on the token stream (rubocop 1.92.3).
//!
//! A line-by-line port of upstream's `on_new_investigation` over
//! `processed_source.sorted_tokens` ([`crate::tokens::Tokens::sorted`]),
//! one pair of neighbouring tokens at a time. No AST is used.
//!
//! Upstream's quirks are kept:
//! - `left_parens?` is `tLPAREN`/`tLPAREN2` only, so the `(` of a
//!   `tLPAREN_ARG` (`foo (1)`) is never checked, while its `)` is;
//! - `compact` removes the space between two parens only when it is exactly
//!   one space (`( (` is an offense, `(  (` is not);
//! - a pair whose second token is a comment is skipped, and the "no space"
//!   offense covers one character of the token after `(`, the whole `)`
//!   before which a space is missing.
//!
//! Corrections are built as a [`Corrector`] the way upstream's are:
//! `corrector.remove(range)` and `corrector.insert_before(range, ' ')` on
//! the offense range (so a missing space is an insertion wrapping that
//! range, not a replacement of an empty one). Native autocorrect is on.

use super::FileContext;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::tokens::{Token, Tokens};
use std::collections::HashSet;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceInsideParens),
    status: super::Status::Ported,
    notes: "Token-based (`sorted_tokens`); native autocorrect: 0 diffs incl. edits on spec corpus (g01-g03, TRV 2.7 and 3.4) and all 10 corpus variants (offenses, -a, -A).",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceInsideParens";
const MSG: &str = "Space inside parentheses detected.";
const MSG_SPACE: &str = "No space inside parentheses detected.";

/// The native-cop hook.
pub struct SpaceInsideParens;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Style {
    NoSpace,
    Space,
    Compact,
}

#[derive(Debug, Clone)]
pub struct Cfg {
    pub style: Style,
}

impl super::NativeCop for SpaceInsideParens {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let Some(name) = cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) else {
            return Err("unsupported EnforcedStyle".into());
        };
        let style = match name {
            "no_space" => Style::NoSpace,
            "space" => Style::Space,
            "compact" => Style::Compact,
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStyles`; let the bridge reproduce that.
        if cop_config.get("SupportedStyles").is_some()
            && !cop_config
                .strings("SupportedStyles")
                .iter()
                .any(|s| s == name)
        {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        Ok(Box::new(Cfg { style }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        check(file, self)
    }
}

/// Runs the cop over one file.
pub fn check(file: &FileContext<'_>, cfg: &Cfg) -> Vec<Offense> {
    let mut c = Checker {
        file,
        toks: file.tokens(),
        seen: HashSet::new(),
        offenses: vec![],
    };
    for i in 1..c.toks.len() {
        let t1 = c.toks.sorted_at(i - 1);
        let t2 = c.toks.sorted_at(i);
        match cfg.style {
            Style::Space => {
                c.correct_extraneous_space_in_empty_parens(t1, t2);
                c.correct_missing_space(t1, t2);
            }
            Style::Compact => {
                c.correct_extraneous_space_in_empty_parens(t1, t2);
                let left = t1.left_parens() && t2.left_parens();
                let right = t1.right_parens() && t2.right_parens();
                if !left && !right {
                    c.correct_missing_space(t1, t2);
                } else {
                    c.correct_extraneous_space_between_consecutive_parens(t1, t2);
                }
            }
            Style::NoSpace => c.correct_extraneous_space(t1, t2),
        }
    }
    c.offenses
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    toks: &'a Tokens<'c>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn raw(&self, begin: usize, end: usize) -> &[u8] {
        &self.file.source.raw[begin..end]
    }

    fn same_line(&self, t1: &Token, t2: &Token) -> bool {
        self.toks.line(t1) == self.toks.line(t2)
    }

    fn correct_extraneous_space(&mut self, t1: &Token, t2: &Token) {
        if !parens(t1, t2) {
            return;
        }
        // If the second token is a comment, a line break follows, and the
        // rules for space inside don't apply.
        if t2.comment() {
            return;
        }
        if !(self.same_line(t1, t2) && self.toks.space_after(t1)) {
            return;
        }
        self.remove(t1.end, t2.begin);
    }

    fn correct_extraneous_space_between_consecutive_parens(&mut self, t1: &Token, t2: &Token) {
        if self.raw(t1.end, t2.begin) != b" " {
            return;
        }
        self.remove(t1.end, t2.begin);
    }

    fn correct_extraneous_space_in_empty_parens(&mut self, t1: &Token, t2: &Token) {
        if !(t1.left_parens() && t2.right_parens()) {
            return;
        }
        if self.raw(t1.begin, t2.end) == b"()" {
            return;
        }
        self.remove(t1.end, t2.begin);
    }

    fn correct_missing_space(&mut self, t1: &Token, t2: &Token) {
        if self.can_be_ignored(t1, t2) {
            return;
        }
        // `can_be_ignored?` is true unless `parens?`, so one branch holds.
        let (begin, end) = if t1.left_parens() {
            (t2.begin, self.next_char(t2.begin))
        } else {
            (t2.begin, t2.end)
        };
        // `corrector.insert_before(range, ' ')`.
        let mut c = Corrector::new(self.file.source.raw.len());
        let _ = c.insert_before(begin, end, " ");
        self.add(begin, end, MSG_SPACE, c);
    }

    fn can_be_ignored(&self, t1: &Token, t2: &Token) -> bool {
        if !parens(t1, t2) {
            return true;
        }
        // Ignore empty parentheses.
        if self.raw(t1.begin, t2.end) == b"()" {
            return true;
        }
        if t2.comment() {
            return true;
        }
        !self.same_line(t1, t2) || self.toks.space_after(t1)
    }

    /// The byte after the buffer character at `b`
    /// (`range_between(pos, pos + 1)`): a CRLF is one `\n`, and a
    /// multi-byte character is one character.
    fn next_char(&self, b: usize) -> usize {
        let raw = &self.file.source.raw;
        if raw.get(b) == Some(&b'\r') && raw.get(b + 1) == Some(&b'\n') {
            return b + 2;
        }
        // A byte is not a character of its own when the character offset
        // does not grow past it.
        let idx = self.file.source.line_index();
        let mut e = b + 1;
        while e < raw.len() && idx.char_offset(e + 1) == idx.char_offset(e) {
            e += 1;
        }
        e
    }

    fn remove(&mut self, begin: usize, end: usize) {
        // `corrector.remove(range)`.
        let mut c = Corrector::new(self.file.source.raw.len());
        let _ = c.remove(begin, end);
        self.add(begin, end, MSG, c);
    }

    fn add(&mut self, begin: usize, end: usize, message: &str, corrector: Corrector) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        let edits = corrector
            .as_replacements()
            .into_iter()
            .map(|(begin, end, replacement)| Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            })
            .collect();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            edits,
            corrector: Some(corrector),
            ..Default::default()
        });
    }
}

fn parens(t1: &Token, t2: &Token) -> bool {
    t1.left_parens() || t2.right_parens()
}

#[cfg(test)]
mod tests;
