//! `Layout/SpaceInsideStringInterpolation` (rubocop 1.92.3).
//!
//! Upstream's `Interpolation` mixin (`on_dstr`, `on_xstr`, `on_dsym`,
//! `on_regexp`: every `begin` child) over Prism's interpolated nodes: an
//! `EmbeddedStatementsNode` part of an `InterpolatedStringNode`,
//! `InterpolatedXStringNode`, `InterpolatedSymbolNode`,
//! `InterpolatedRegularExpressionNode` or `InterpolatedMatchLastLineNode`
//! (Parser's `match_current_line` wraps a `regexp`) is exactly a `begin`
//! child of Parser's `dstr`/`xstr`/`dsym`/`regexp`, at `#{`..`}`. Parts are
//! checked before descending, as `Commissioner` calls `on_dstr` before
//! walking the children.
//!
//! The delimiters are `processed_source.first_token_of`/`last_token_of` the
//! `begin` node, and `empty_brackets?` looks them up in `tokens_within` it,
//! as upstream. The offenses and corrections come from
//! [`super::mixins::surrounding_space`] (`SurroundingSpace`,
//! `SpaceCorrector`).

use super::FileContext;
use super::mixins::surrounding_space::{self as ss, SurroundingSpace};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::tokens::Token;
use ruby_prism::{NodeList, Visit};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceInsideStringInterpolation),
    status: super::Status::Verified,
    notes: "Uses `SurroundingSpace`/`SpaceCorrector` (`src/cops/mixins`); both styles and \
            autocorrect (-a/-A) diffed.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceInsideStringInterpolation";
const MSG: &str = "%<command>s space inside string interpolation.";

/// The native-cop hook.
pub struct SpaceInsideStringInterpolation;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    NoSpace,
    Space,
}

#[derive(Debug, Clone)]
struct Cfg {
    style: Style,
}

impl super::NativeCop for SpaceInsideStringInterpolation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises on anything else; the
        // bridge reproduces that.
        let style = match cop_config.str("EnforcedStyle") {
            Some("no_space") => Style::NoSpace,
            Some("space") => Style::Space,
            other => return Err(format!("EnforcedStyle {other:?}")),
        };
        Ok(Box::new(Cfg { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            style: self.style,
            ss: SurroundingSpace::new(file, COP_NAME, Severity::Convention),
            failed: false,
        };
        v.visit(&file.parse.node());
        v.ss.offenses
    }
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    style: Style,
    ss: SurroundingSpace<'a, 'c, (usize, usize)>,
    /// A corrector raised (a `ClobberingError` upstream; not expected
    /// here): upstream's investigation of the file stops there.
    failed: bool,
}

impl Checker<'_, '_> {
    /// `on_node_with_interpolations`: every `begin` child.
    fn on_parts(&mut self, parts: &NodeList<'_>) {
        for part in parts.iter() {
            if self.failed {
                return;
            }
            if let Some(e) = part.as_embedded_statements_node() {
                let begin = e.opening_loc().start() as usize;
                let end = e.closing_loc().end() as usize;
                self.on_interpolation(begin, end);
            }
        }
    }

    fn on_interpolation(&mut self, begin: usize, end: usize) {
        let file = self.file;
        let idx = file.source.line_index();
        // `begin_node.multiline?`
        if idx.line_of(begin) != idx.line_of(end) {
            return;
        }
        let tokens = file.tokens();
        // `delimiters(begin_node)`
        let (Some(li), Some(ri)) = (tokens.first_index_of(begin), tokens.last_index_of(end)) else {
            return;
        };
        let left: &Token = tokens.sorted_at(li);
        let right: &Token = tokens.sorted_at(ri);
        let within: Vec<&Token> = tokens.within(begin, end).collect();
        if ss::empty_brackets(&within, left, right) {
            return;
        }
        let src: &[u8] = &file.source.raw;
        let node = (begin, end);
        let result = match self.style {
            Style::NoSpace => {
                let ac = |c: &mut Corrector| ss::remove_space(src, c, left, right);
                self.ss
                    .no_space_offenses(node, Some(left), Some(right), MSG, false, false, &ac)
            }
            Style::Space => {
                let ac = |c: &mut Corrector| ss::add_space(src, c, left, right);
                self.ss
                    .space_offenses(node, Some(left), Some(right), MSG, false, false, &ac)
            }
        };
        if result.is_err() {
            self.failed = true;
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.on_parts(&node.parts());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.on_parts(&node.parts());
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }

    fn visit_interpolated_symbol_node(&mut self, node: &ruby_prism::InterpolatedSymbolNode<'pr>) {
        self.on_parts(&node.parts());
        ruby_prism::visit_interpolated_symbol_node(self, node);
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.on_parts(&node.parts());
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.on_parts(&node.parts());
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (line, 1-based column, length, message) per offense, and the source
    /// with every correction applied.
    fn run(src: &str, style: &str) -> (Vec<(usize, usize, usize, String)>, String) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-space-inside-string-interpolation-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: 3.4\n{COP_NAME}:\n  EnforcedStyle: {style}\n"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = SpaceInsideStringInterpolation
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let idx = source.line_index();
        let mut all = Corrector::new(source.raw.len());
        let summary = offenses
            .iter()
            .map(|o| {
                if let Some(c) = &o.corrector {
                    all.merge(c).unwrap();
                }
                let (l, c) = idx.line_col(o.begin);
                (l, c + 1, idx.char_len(o.begin, o.end), o.message.clone())
            })
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        let out = String::from_utf8(all.rewrite(&source.raw)).unwrap();
        (summary, out)
    }

    const NO: &str = "Do not use space inside string interpolation.";
    const USE: &str = "Use space inside string interpolation.";

    #[test]
    fn no_space() {
        let (o, out) = run(
            "\"#{   var   }\"\n/r #{ v}/\n`x #{ v}`\n:\"s #{ v}\"\n\"#{}\" \"#{ }\"\n",
            "no_space",
        );
        let o: Vec<_> = o
            .iter()
            .map(|(l, c, n, m)| (*l, *c, *n, m.as_str()))
            .collect();
        assert_eq!(
            o,
            vec![
                (1, 4, 3, NO),
                (1, 10, 3, NO),
                (2, 6, 1, NO),
                (3, 6, 1, NO),
                (4, 7, 1, NO)
            ]
        );
        assert_eq!(
            out,
            "\"#{var}\"\n/r #{v}/\n`x #{v}`\n:\"s #{v}\"\n\"#{}\" \"#{ }\"\n"
        );
    }

    #[test]
    fn space_and_multiline() {
        let (o, out) = run("\"#{var}\"\n\"#{ a}\"\n\"#{\na}\"\n", "space");
        let o: Vec<_> = o
            .iter()
            .map(|(l, c, n, m)| (*l, *c, *n, m.as_str()))
            .collect();
        assert_eq!(o, vec![(1, 2, 2, USE), (1, 7, 1, USE), (2, 6, 1, USE)]);
        assert_eq!(out, "\"#{ var }\"\n\"#{ a }\"\n\"#{\na}\"\n");
    }
}
