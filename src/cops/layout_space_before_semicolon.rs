//! `Layout/SpaceBeforeSemicolon` (rubocop 1.92.3).
//!
//! Upstream's class only defines `kind(token)` (`'semicolon' if
//! token.semicolon?`); the work is `SpaceBeforePunctuation`, in
//! [`super::mixins::space_before_punctuation`], over the sorted token
//! stream ([`FileContext::tokens`]).

use super::FileContext;
use super::mixins::space_before_punctuation::{Punctuation, SpaceBeforePunctuation};
use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use crate::tokens::Token;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceBeforeSemicolon),
    status: super::Status::Verified,
    notes: "Shares `SpaceBeforePunctuation` (`src/cops/mixins`). 0 diffs: spec corpus, \
            rails/discourse/mastodon/sinatra/rubocop-rspec (src+default), \
            SpaceInsideBlockBraces/SpaceInsideParens style variants, edge cases; \
            native autocorrect a/A 0 diffs.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceBeforeSemicolon";

/// The native-cop hook.
pub struct SpaceBeforeSemicolon;

impl super::NativeCop for SpaceBeforeSemicolon {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg(SpaceBeforePunctuation::new(config))))
    }

    /// `difftest --autocorrect a` and `A` show 0 diffs.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// The cop for one configuration.
pub struct Cfg(SpaceBeforePunctuation);

impl Punctuation for Cfg {
    fn cop_name(&self) -> &'static str {
        COP_NAME
    }

    /// `kind(token)`: `'semicolon' if token.semicolon?`.
    fn kind(&self, token: &Token) -> Option<&'static str> {
        token.semicolon().then_some("semicolon")
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        self.0.on_new_investigation(file, self)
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

    /// (line, 1-based column, length) per offense, and the corrected
    /// source, under `extra` appended to the project configuration.
    fn run_with(src: &str, extra: &str) -> (Vec<(usize, usize, usize)>, String) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-space-before-semicolon-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: 3.4\n{extra}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = SpaceBeforeSemicolon
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let idx = source.line_index();
        let mut all = crate::corrector::Corrector::new(source.raw.len());
        let summary = offenses
            .iter()
            .map(|o| {
                assert_eq!(o.message, "Space found before semicolon.");
                assert!(o.correctable);
                all.merge(o.corrector.as_ref().unwrap()).unwrap();
                let (l, c) = idx.line_col(o.begin);
                (l, c + 1, idx.char_len(o.begin, o.end))
            })
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        let out = String::from_utf8(all.rewrite(&source.raw)).unwrap();
        (summary, out)
    }

    fn run(src: &str) -> (Vec<(usize, usize, usize)>, String) {
        run_with(src, "")
    }

    #[test]
    fn upstream_spec() {
        assert_eq!(
            run("x = 1 ; y = 2\n"),
            (vec![(1, 6, 1)], "x = 1; y = 2\n".into())
        );
        assert_eq!(run("x = 1; y = 2\n"), (vec![], "x = 1; y = 2\n".into()));
        assert_eq!(
            run("x = 1  ; y = 2\n"),
            (vec![(1, 6, 2)], "x = 1; y = 2\n".into())
        );
        assert_eq!(
            run("<<~STR ; x = 1\n  text\nSTR\n"),
            (vec![(1, 7, 1)], "<<~STR; x = 1\n  text\nSTR\n".into())
        );
    }

    #[test]
    fn block_braces() {
        // Default `Layout/SpaceInsideBlockBraces` style is `space`.
        assert_eq!(run("test { ; }\n"), (vec![], "test { ; }\n".into()));
        assert_eq!(run("-> { ; }\n"), (vec![], "-> { ; }\n".into()));
        assert_eq!(run("test {; }\n"), (vec![], "test {; }\n".into()));
        let no_space = "Layout/SpaceInsideBlockBraces:\n  EnforcedStyle: no_space\n";
        assert_eq!(
            run_with("test { ; }\n", no_space),
            (vec![(1, 7, 1)], "test {; }\n".into())
        );
    }

    #[test]
    fn parens() {
        // Default `Layout/SpaceInsideParens` style is `no_space`.
        assert_eq!(run("( ; )\n"), (vec![(1, 2, 1)], "(; )\n".into()));
        for style in ["space", "compact"] {
            let cfg = format!("Layout/SpaceInsideParens:\n  EnforcedStyle: {style}\n");
            assert_eq!(run_with("( ; )\n", &cfg), (vec![], "( ; )\n".into()));
        }
        let disabled = "Layout/SpaceInsideParens:\n  Enabled: false\n  EnforcedStyle: space\n";
        assert_eq!(
            run_with("( ; )\n", disabled),
            (vec![(1, 2, 1)], "(; )\n".into())
        );
    }

    #[test]
    fn multibyte_and_tabs() {
        assert_eq!(
            run("x = 'é' \t; y\n"),
            (vec![(1, 8, 2)], "x = 'é'; y\n".into())
        );
    }
}
