//! `Layout/SpaceBeforeComma` (rubocop 1.92.3).
//!
//! Upstream's class only defines `kind(token)` (`'comma' if token.comma?`);
//! the work is `SpaceBeforePunctuation`, in
//! [`super::mixins::space_before_punctuation`], over the sorted token
//! stream ([`FileContext::tokens`]).

use super::FileContext;
use super::mixins::space_before_punctuation::{Punctuation, SpaceBeforePunctuation};
use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use crate::tokens::Token;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceBeforeComma),
    status: super::Status::Verified,
    notes: "Verified against 1.92.3: 0 diffs on the spec corpus, 10 corpus dirs (src+default, own config), src/* under stress configs (SpaceInsideBlockBraces no_space + SpaceInsideParens space; SpaceInsideParens compact disabled + AutoCorrect false + Severity warning; SpaceInsideParens compact + Exclude) and Prism 3.4, and adversarial files (CRLF, binary encoding, multibyte, tabs, heredocs, comments, `&.`, `_1`/`it` blocks, directives, `__END__`, line continuations) at Ruby 2.7 and Prism 3.4; -a/-A identical on spec corpus, adversarial dirs, sinatra and discourse. The cop has no options of its own; it reads SpaceInsideBlockBraces/SpaceInsideParens styles. No configs go to the bridge.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceBeforeComma";

/// The native-cop hook.
pub struct SpaceBeforeComma;

impl super::NativeCop for SpaceBeforeComma {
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

    /// `kind(token)`: `'comma' if token.comma?`.
    fn kind(&self, token: &Token) -> Option<&'static str> {
        token.comma().then_some("comma")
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

    /// (line, 1-based column, length) per offense, and the corrected source.
    fn run(src: &str) -> (Vec<(usize, usize, usize)>, String) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-space-before-comma-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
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
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = SpaceBeforeComma.configure(&cop_config, &config).unwrap();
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
                assert_eq!(o.message, "Space found before comma.");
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

    #[test]
    fn upstream_spec() {
        assert_eq!(
            run("each { |s , t| }\n"),
            (vec![(1, 10, 1)], "each { |s, t| }\n".into())
        );
        assert_eq!(
            run("formats[0 , 1]\n"),
            (vec![(1, 10, 1)], "formats[0, 1]\n".into())
        );
        assert_eq!(run("a(1, 2)\n"), (vec![], "a(1, 2)\n".into()));
        assert_eq!(
            run("each { |s  , t| a(1  , formats[0  , 1])}\n"),
            (
                vec![(1, 10, 2), (1, 20, 2), (1, 33, 2)],
                "each { |s, t| a(1, formats[0, 1])}\n".into()
            )
        );
        assert_eq!(
            run("a(<<~STR , 2)\n  text\nSTR\n"),
            (vec![(1, 9, 1)], "a(<<~STR, 2)\n  text\nSTR\n".into())
        );
    }

    #[test]
    fn multibyte_and_tabs() {
        assert_eq!(
            run("f('é' \t, 2)\n"),
            (vec![(1, 6, 2)], "f('é', 2)\n".into())
        );
        // A comma at the start of a continuation line is not on the
        // preceding token's line.
        assert_eq!(run("f(1\n  , 2)\n"), (vec![], "f(1\n  , 2)\n".into()));
    }
}
