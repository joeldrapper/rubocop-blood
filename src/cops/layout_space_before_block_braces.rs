//! `Layout/SpaceBeforeBlockBraces` (rubocop 1.92.3).
//!
//! Upstream's `on_block`/`on_numblock`/`on_itblock` over Prism's brace
//! blocks: a `BlockNode` (the block of a call, `super` or `zsuper`) or a
//! `LambdaNode` (`-> {}`, Parser's `(block (lambda) ...)`) whose opening is
//! `{`. `do`...`end` blocks are `keywords?` and skipped.
//!
//! `range_with_surrounding_space(left_brace)` walks left over spaces and
//! tabs, then newlines, in Parser's buffer (CRLF counts as one newline);
//! only its start matters. The conflict check reads
//! `Style/BlockDelimiters`' `EnforcedStyle` from the whole configuration,
//! as upstream does. The corrector removes the space, inserts one before
//! the brace, or, when the space crosses a line, removes the backslash
//! continuation with its surrounding spaces; when no backslash precedes
//! the newline (a heredoc body between them) the corrector is empty and the
//! offense is not correctable, as upstream's.

use super::FileContext;
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, LambdaNode, Location, Visit};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceBeforeBlockBraces),
    status: super::Status::Verified,
    notes: "Brace `BlockNode`s and `LambdaNode`s; reads `Style/BlockDelimiters` for the \
            `no_space`/`line_count_based` conflict (multi-line = the braces' lines, as \
            `BlockNode#multiline?`). Native autocorrect.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceBeforeBlockBraces";
const MISSING_MSG: &str = "Space missing to the left of {.";
const DETECTED_MSG: &str = "Space detected to the left of {.";

/// The native-cop hook.
pub struct SpaceBeforeBlockBraces;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Space,
    NoSpace,
}

#[derive(Debug, Clone)]
struct Cfg {
    style: Style,
    empty_style: Style,
    /// `block_delimiters_style == 'line_count_based' && style == :no_space`.
    skip_multiline: bool,
}

fn style_value(v: Option<&Value>) -> Option<Style> {
    // `cop_config['EnforcedStyle'].to_sym`, checked against `SupportedStyles`.
    let s = match v? {
        Value::Str(s) | Value::Sym(s) => s.as_str(),
        _ => return None,
    };
    match s {
        "space" => Some(Style::Space),
        "no_space" => Some(Style::NoSpace),
        _ => None,
    }
}

impl super::NativeCop for SpaceBeforeBlockBraces {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // Upstream raises for an unknown style only when it reads it; the
        // bridge reproduces that.
        let style =
            style_value(cop_config.get("EnforcedStyle")).ok_or("unsupported EnforcedStyle")?;
        let empty_style = match cop_config.get("EnforcedStyleForEmptyBraces") {
            None | Some(Value::Nil) => style,
            Some(Value::Str(s)) if s == "space" => Style::Space,
            Some(Value::Str(s)) if s == "no_space" => Style::NoSpace,
            Some(_) => return Err("unsupported EnforcedStyleForEmptyBraces".into()),
        };
        let line_count_based = config
            .for_cop_owned("Style/BlockDelimiters")
            .str("EnforcedStyle")
            == Some("line_count_based");
        Ok(Box::new(Cfg {
            style,
            empty_style,
            skip_multiline: line_count_based && style == Style::NoSpace,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn on_block(&mut self, opening: &Location<'_>, closing: &Location<'_>) {
        if opening.as_slice() != b"{" {
            return;
        }
        let brace = opening.start() as usize;
        let brace_end = opening.end() as usize;
        let close = closing.start() as usize;
        let idx = self.file.source.line_index();
        // `BlockNode#multiline?` compares the braces' lines, not the
        // block's whole expression.
        if self.cfg.skip_multiline && idx.line_of(brace) != idx.line_of(close) {
            return;
        }
        let space_begin = surrounding_space_begin(&self.file.source.raw, brace);
        let used = if space_begin == brace {
            Style::NoSpace
        } else {
            Style::Space
        };
        // `check_empty` / `check_non_empty`: with two styles, deciding by
        // the expected style (as `check_empty` does) is the same as by the
        // used one (as `check_non_empty` does).
        let expected = if brace_end == close {
            self.cfg.empty_style
        } else {
            self.cfg.style
        };
        if used == expected {
            return;
        }
        let (begin, end, msg) = match expected {
            Style::Space => (brace, brace_end, MISSING_MSG),
            Style::NoSpace => (space_begin, brace, DETECTED_MSG),
        };
        let corrector = self.autocorrect(begin, end);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: msg.to_string(),
            begin,
            end,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }

    /// Upstream's `autocorrect(corrector, range)`; `None` for an empty
    /// corrector.
    fn autocorrect(&self, begin: usize, end: usize) -> Option<Corrector> {
        let raw = &self.file.source.raw;
        let range = &raw[begin..end];
        let mut c = Corrector::new(raw.len());
        if range.contains(&b'\n') {
            // `remove_line_continuation`
            if begin == 0 || raw[begin - 1] != b'\\' {
                return None;
            }
            let mut b = begin;
            while b > 0 && matches!(raw[b - 1], b' ' | b'\t' | b'\\') {
                b -= 1;
            }
            c.remove(b, end).ok()?;
        } else if range
            .iter()
            .any(|&b| matches!(b, b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c))
        {
            c.remove(begin, end).ok()?;
        } else {
            c.insert_before(begin, end, b" ".to_vec()).ok()?;
        }
        Some(c)
    }
}

/// The start of `range_with_surrounding_space(left_brace)`: spaces and
/// tabs, then newlines (a CRLF is one LF in Parser's buffer).
fn surrounding_space_begin(raw: &[u8], brace: usize) -> usize {
    let mut p = brace;
    while p > 0 && matches!(raw[p - 1], b' ' | b'\t') {
        p -= 1;
    }
    while p > 0 && raw[p - 1] == b'\n' {
        p -= 1;
        if p > 0 && raw[p - 1] == b'\r' {
            p -= 1;
        }
    }
    p
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        self.on_block(&node.opening_loc(), &node.closing_loc());
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.on_block(&node.opening_loc(), &node.closing_loc());
        ruby_prism::visit_lambda_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    //! Spot checks; expectations taken from upstream RuboCop 1.92.3.

    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (begin, end, message, correctable) per offense, and the corrected
    /// source.
    fn run(src: &[u8], yml: &str) -> (Vec<(usize, usize, &'static str, bool)>, Vec<u8>) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-space-before-block-braces-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: 3.4\n{yml}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = SpaceBeforeBlockBraces
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let mut all = Corrector::new(src.len());
        for o in &offenses {
            if let Some(c) = &o.corrector {
                all.merge(c).unwrap();
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
        let summary = offenses
            .iter()
            .map(|o| {
                let m = if o.message == MISSING_MSG {
                    MISSING_MSG
                } else {
                    DETECTED_MSG
                };
                (o.begin, o.end, m, o.correctable)
            })
            .collect();
        (summary, all.rewrite(src))
    }

    #[test]
    fn space_style() {
        let (o, out) = run(b"foo.map{ 1 }\nfoo.map {}\n7.times{}\n-> { 1 }\n->{}\n", "");
        assert_eq!(
            o,
            vec![
                (7, 8, MISSING_MSG, true),
                (31, 32, MISSING_MSG, true),
                (45, 46, MISSING_MSG, true),
            ]
        );
        assert_eq!(
            out,
            b"foo.map { 1 }\nfoo.map {}\n7.times {}\n-> { 1 }\n-> {}\n"
        );
    }

    #[test]
    fn no_space_style() {
        let yml = "Layout/SpaceBeforeBlockBraces:\n  EnforcedStyle: no_space\n";
        let (o, out) = run(b"a.map  { 1 }\nb.map {\n  2\n}\nc.map {}\n", yml);
        // Multi-line braces are skipped under `line_count_based`; empty
        // braces keep their default style, `space`.
        assert_eq!(o, vec![(5, 7, DETECTED_MSG, true)]);
        assert_eq!(out, b"a.map{ 1 }\nb.map {\n  2\n}\nc.map {}\n");
    }

    #[test]
    fn multiline_is_the_braces_lines() {
        let yml = "Layout/SpaceBeforeBlockBraces:\n  EnforcedStyle: no_space\n";
        let (o, _) = run(b"foo\n  .map { 1 }\nbar.map {\n}\n", yml);
        assert_eq!(o, vec![(10, 11, DETECTED_MSG, true)]);
    }

    #[test]
    fn line_continuation() {
        let yml = "Layout/SpaceBeforeBlockBraces:\n  EnforcedStyle: no_space\n\
                   Style/BlockDelimiters:\n  EnforcedStyle: braces_for_chaining\n";
        let (o, out) = run(b"foo.bar \\\r\n  { 1 }\r\n", yml);
        assert_eq!(o, vec![(9, 13, DETECTED_MSG, true)]);
        assert_eq!(out, b"foo.bar{ 1 }\r\n");
    }

    #[test]
    fn heredoc_between_continuation_and_brace() {
        let yml = "Layout/SpaceBeforeBlockBraces:\n  EnforcedStyle: no_space\n";
        let (o, _) = run(b"bar(<<~A) \\\nb\nA\n{ 3 }\n", yml);
        assert_eq!(o, vec![(15, 16, DETECTED_MSG, false)]);
    }
}
