//! `Layout/SpaceInsideHashLiteralBraces` (rubocop 1.92.3).
//!
//! Upstream's `on_hash`/`on_hash_pattern` over `processed_source.tokens`.
//! Parser's `hash` nodes are Prism's `HashNode` and `KeywordHashNode`
//! (a braceless hash argument, same range); `hash_pattern` is
//! `HashPatternNode`. A pattern opened by `(` or `[` (`Foo(a:)`) or by
//! nothing (`in a:`) is a braceless `hash_pattern` in Parser whose first
//! token is a key, so upstream returns at once; only `{...}` patterns are
//! checked here.
//!
//! Upstream's quirks are kept:
//!
//! - a braceless hash whose first token is `{` and whose last is `}`
//!   (`foo({ a: 1 } => x.tap {})`) is checked like a literal, so the block's
//!   `{}` can be reported as `Space inside } missing.`;
//! - whether there is space is `space_after?` (any `\s`), the removed range
//!   only spaces and tabs: after a lone `\r`, `\f` or `\v` the offense is an
//!   empty range, corrected by inserting a space;
//! - `check_whitespace_only_hash` reports the inside of a whitespace-only
//!   `{}` even across lines; at the range a same-line check already
//!   reported, it is dropped (`current_offense_locations`).
//!
//! The `ConfigurableEnforcedStyle` bookkeeping (`correct_style_detected` and
//! friends) only feeds `--auto-gen-config`, so it is not reproduced.

use super::FileContext;
use super::mixins::surrounding_space::{SurroundingSpace, single_space};
use super::nodes::Kind;
use super::util::is_space;
use crate::config::{Config, CopConfig};
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use crate::tokens::{Token, Tokens};
use ruby_prism::Node;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceInsideHashLiteralBraces),
    status: super::Status::Verified,
    notes: "Built on `SurroundingSpace` (`src/cops/mixins`). Native autocorrect. Every style and empty-braces style checked on the corpus and edge cases.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceInsideHashLiteralBraces";

/// The native-cop hook.
pub struct SpaceInsideHashLiteralBraces;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Space,
    NoSpace,
    Compact,
}

#[derive(Debug, Clone)]
struct Settings {
    style: Style,
    /// `enforce_no_space_style_for_empty_braces?`.
    no_space_for_empty: bool,
}

impl super::NativeCop for SpaceInsideHashLiteralBraces {
    fn name(&self) -> &'static str {
        COP_NAME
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
            "space" => Style::Space,
            "no_space" => Style::NoSpace,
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
        Ok(Box::new(Settings {
            style,
            no_space_for_empty: cop_config
                .get("EnforcedStyleForEmptyBraces")
                .and_then(|v| v.as_str())
                == Some("no_space"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            tokens: file.tokens(),
            ss: SurroundingSpace::new(file, COP_NAME, Severity::Convention),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::HashNode, Kind::KeywordHashNode, Kind::HashPatternNode])
        {
            v.check_node(nodes.node(id));
        }
        v.ss.offenses
    }
}

struct Checker<'a, 'c> {
    cfg: &'a Settings,
    tokens: &'a Tokens<'c>,
    ss: SurroundingSpace<'a, 'c, ()>,
}

const MSG_EMPTY_DETECTED: &str = "Space inside empty hash literal braces detected.";

impl Checker<'_, '_> {
    /// `on_hash(node)`: `begin..end` is the node's range, `inside` the
    /// range between its braces (`range_inside_hash`, the whole range for a
    /// node without `loc.begin`).
    fn on_hash(&mut self, begin: usize, end: usize, inside: (usize, usize)) {
        let tokens: Vec<&Token> = self.tokens.within(begin, end).collect();
        let (Some(first), Some(last)) = (tokens.first(), tokens.last()) else {
            return;
        };
        if !(first.left_brace() && last.right_curly_brace()) {
            return;
        }
        let n = tokens.len();
        if n >= 2 {
            self.check(tokens[0], tokens[1]);
        }
        if n > 2 {
            self.check(tokens[n - 2], tokens[n - 1]);
        }
        if self.cfg.no_space_for_empty {
            self.check_whitespace_only_hash(inside);
        }
    }

    fn check(&mut self, token1: &Token, token2: &Token) {
        // No offense if line break inside.
        if self.tokens.line(token1) < self.tokens.line(token2) {
            return;
        }
        if token2.comment() {
            return;
        }
        let is_empty_braces = token1.left_brace() && token2.right_curly_brace();
        let expect_space = self.expect_space(token1, token2);
        // `offense?(token1, expect_space)`.
        if self.tokens.space_after(token1) != expect_space {
            self.incorrect_style_detected(token1, token2, expect_space, is_empty_braces);
        }
    }

    fn expect_space(&self, token1: &Token, token2: &Token) -> bool {
        let is_same_braces = token1.kind == token2.kind;
        let is_empty_braces = token1.left_brace() && token2.right_curly_brace();
        if is_same_braces && self.cfg.style == Style::Compact {
            false
        } else if is_empty_braces {
            !self.cfg.no_space_for_empty
        } else {
            self.cfg.style != Style::NoSpace
        }
    }

    fn incorrect_style_detected(
        &mut self,
        token1: &Token,
        token2: &Token,
        expect_space: bool,
        is_empty_braces: bool,
    ) {
        let brace = if token1.left_brace() { token1 } else { token2 };
        let src = self.ss.src();
        let brace_source = &src[brace.begin..brace.end];
        let range = if expect_space {
            (brace.begin, brace.end)
        } else {
            space_range(src, brace, brace_source)
        };
        let inside_what = if is_empty_braces {
            "empty hash literal braces".to_string()
        } else {
            String::from_utf8_lossy(brace_source).into_owned()
        };
        let problem = if expect_space { "missing" } else { "detected" };
        let message = format!("Space inside {inside_what} {problem}.");
        let _ = self.ss.add_offense(range.0, range.1, message, |ss, c| {
            autocorrect(ss.src(), c, range)
        });
    }

    fn check_whitespace_only_hash(&mut self, (begin, end): (usize, usize)) {
        let src = self.ss.src();
        // `range.source.match?(/\A\s+\z/m)`.
        if begin >= end || !src[begin..end].iter().all(|&b| is_space(b)) {
            return;
        }
        let _ = self
            .ss
            .add_offense(begin, end, MSG_EMPTY_DETECTED.to_string(), |_, c| {
                c.remove(begin, end)
            });
    }
}

/// `space_range(token_range)`: the spaces and tabs inside the brace.
fn space_range(src: &[u8], brace: &Token, brace_source: &[u8]) -> (usize, usize) {
    if brace_source == b"{" {
        // `range_of_space_to_the_right`.
        let mut end = brace.end;
        while src.get(end).is_some_and(|&b| single_space(b)) {
            end += 1;
        }
        (brace.begin + 1, end)
    } else {
        // `range_of_space_to_the_left` (a `}` is never at offset 0, so
        // upstream's `src[-1]` does not come up).
        let mut begin = brace.begin;
        while begin > 0 && single_space(src[begin - 1]) {
            begin -= 1;
        }
        (begin, brace.end - 1)
    }
}

/// `autocorrect(corrector, range)`.
fn autocorrect(
    src: &[u8],
    c: &mut Corrector,
    (begin, end): (usize, usize),
) -> Result<(), CorrectorError> {
    let text = &src[begin..end];
    if text.iter().any(|&b| is_space(b)) {
        c.remove(begin, end)
    } else if text == b"{" {
        c.insert_after(begin, end, " ")
    } else {
        c.insert_before(begin, end, " ")
    }
}

impl Checker<'_, '_> {
    fn check_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_hash_node() {
            let loc = node.location();
            let inside = (
                node.opening_loc().end() as usize,
                node.closing_loc().start() as usize,
            );
            self.on_hash(loc.start() as usize, loc.end() as usize, inside);
        } else if let Some(node) = node.as_keyword_hash_node() {
            let loc = node.location();
            let range = (loc.start() as usize, loc.end() as usize);
            self.on_hash(range.0, range.1, range);
        } else if let Some(node) = node.as_hash_pattern_node()
            && let (Some(open), Some(close)) = (node.opening_loc(), node.closing_loc())
            && open.as_slice() == b"{"
        {
            let loc = node.location();
            self.on_hash(
                loc.start() as usize,
                loc.end() as usize,
                (open.end() as usize, close.start() as usize),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use crate::source::SourceFile;

    /// (begin, end, message) per offense and the source with every
    /// offense's correction merged.
    fn run(src: &str, options: &str) -> (Vec<(usize, usize, String)>, String) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-sihlb-{}-{}",
            std::process::id(),
            options.len() * 1000 + src.len()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: 3.4\n{COP_NAME}:\n{options}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = SpaceInsideHashLiteralBraces
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let mut all = Corrector::new(source.raw.len());
        for o in &offenses {
            all.merge(o.corrector.as_ref().unwrap()).unwrap();
        }
        let _ = std::fs::remove_dir_all(&dir);
        (
            offenses
                .iter()
                .map(|o| (o.begin, o.end, o.message.clone()))
                .collect(),
            String::from_utf8(all.rewrite(&source.raw)).unwrap(),
        )
    }

    #[test]
    fn space_style() {
        let (o, out) = run("h = {a: 1, b: 2}\n", "  EnforcedStyle: space\n");
        assert_eq!(
            o,
            vec![
                (4, 5, "Space inside { missing.".into()),
                (15, 16, "Space inside } missing.".into())
            ]
        );
        assert_eq!(out, "h = { a: 1, b: 2 }\n");
    }

    #[test]
    fn no_space_and_compact() {
        let (_, out) = run("h = { a: { b: 1 } }\n", "  EnforcedStyle: no_space\n");
        assert_eq!(out, "h = {a: {b: 1}}\n");
        let (_, out) = run("h = { a: { b: 1 } }\n", "  EnforcedStyle: compact\n");
        assert_eq!(out, "h = { a: { b: 1 }}\n");
    }

    #[test]
    fn empty_braces() {
        let (o, out) = run("a = { }\nb = {\n}\n", "  EnforcedStyle: space\n");
        assert_eq!(o.len(), 2);
        assert!(o.iter().all(|x| x.2 == MSG_EMPTY_DETECTED));
        assert_eq!(out, "a = {}\nb = {}\n");
        let (o, out) = run("a = {}\n", "  EnforcedStyleForEmptyBraces: space\n");
        assert_eq!(
            o,
            vec![(
                4,
                5,
                "Space inside empty hash literal braces missing.".into()
            )]
        );
        assert_eq!(out, "a = { }\n");
    }
}
