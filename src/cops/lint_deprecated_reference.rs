//! `Lint/DeprecatedReference`, native: it never reports, which is
//! upstream's behaviour without a project index. With
//! `AllCops: UseProjectIndex` on, `configure` returns `Err` and the cop runs
//! in the bridge, so a user whose bridge can load `rubydex` gets upstream's
//! index-backed results.
//!
//! Upstream (rubocop 1.92.3) has no options and no list of deprecated
//! names of its own: it reports references to methods and constants whose
//! *definitions* carry a YARD `@deprecated` tag, and finds those definitions
//! through the project-wide index. Both of its hooks, `on_send`/`on_csend`
//! and `on_const`, start with `return unless project_index`. The index exists
//! only when `AllCops/UseProjectIndex` is enabled *and* the `rubydex` gem
//! loads (`ProjectIndexLoader.available?`). With the option off, upstream's
//! `project_index` is `nil` and the cop returns before looking at anything,
//! for every TargetRubyVersion (Parser below 3.3, Prism from 3.3): the
//! parser never matters. With it on, the bridge decides (as
//! `Lint/DuplicateMethods` and `Lint/ConstantReassignment` do). `ProjectIndexHelp#external_dependency_checksum`
//! is `nil` without an index too, and the cop has no autocorrect.
//!
//! For a future native index, the shapes upstream would check, in Prism
//! terms: CallNode with no receiver or a `self` receiver (looked up in the
//! enclosing class/module, singleton side directly in the body, under
//! `def self.x` or `class << self`), CallNode whose receiver is a constant
//! (ConstantReadNode / ConstantPathNode; singleton member of that
//! namespace), `&.` included, the offense on the selector (`message_loc`);
//! and every Parser `const` (ConstantReadNode, ConstantPathNode and the
//! `const` targets inside writes) except the name of a `class`/`module`
//! definition, the offense on the whole constant. References from inside a
//! `def`/`defs`/`class`/`module` whose comments mention `@deprecated` are
//! allowed. Whether a declaration is deprecated, and the message detail,
//! come from `rubydex`, which has no native counterpart.

use crate::config::{Config, CopConfig, Value};
use crate::offense::Offense;

pub const COP_NAME: &str = "Lint/DeprecatedReference";

pub const COP: super::Cop = super::Cop {
    native: Some(&DeprecatedReference),
    status: super::Status::Verified,
    notes: "native no-op: upstream returns unless `project_index`, which needs rubydex; \
            UseProjectIndex goes to the bridge; no options, no autocorrect. Verified: \
            copdiff spec+default+src 0 diffs; difftest 5 repos src/default and rubocop \
            spec suite (31234 files) 0 diffs (rubocop-rspec src sets UseProjectIndex: \
            bridged, 0 diffs); edge dirs at Ruby 2.7 and 3.4 (enabled, unknown options, \
            UseProjectIndex: true) with @deprecated defs/consts, implicit/self/const/`::Const` \
            receivers, `&.`, numblock/itblock, `class << self`, op-assign, heredoc, CRLF, \
            Latin-1, Shift_JIS, binary: 0 diffs, native under RUBOCOP_NATIVE_EXPECT_NATIVE",
};

pub struct DeprecatedReference;

struct Cfg;

impl super::NativeCop for DeprecatedReference {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, _file: &super::FileContext<'_>) -> Vec<Offense> {
        vec![]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// Offense count, or `None` when the config goes to the bridge.
    fn run(yml: &str, src: &str) -> Option<usize> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-deprecated-reference-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let Ok(cop) = DeprecatedReference.configure(&cop_config, &config) else {
            std::fs::remove_dir_all(&dir).ok();
            return None;
        };
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let n = cop.investigate(&file).len();
        std::fs::remove_dir_all(&dir).ok();
        Some(n)
    }

    const SRC: &str = "class Api\n  # @deprecated Use `#new_method` instead.\n  def old_method\n  end\n\n  # @deprecated\n  OLD_TIMEOUT = 10\nend\n\nclass Client < Api\n  def call\n    old_method\n    self&.old_method\n    Api.old_method\n  end\n\n  def timeout\n    OLD_TIMEOUT + Api::OLD_TIMEOUT\n  end\nend\n";

    #[test]
    fn never_reports_without_a_project_index() {
        for ruby in ["2.7", "3.2", "3.3", "3.4"] {
            let yml = format!(
                "AllCops:\n  TargetRubyVersion: {ruby}\nLint/DeprecatedReference:\n  Enabled: true\n"
            );
            assert_eq!(run(&yml, SRC), Some(0));
            let off = yml.replace("AllCops:\n", "AllCops:\n  UseProjectIndex: false\n");
            assert_eq!(run(&off, SRC), Some(0));
        }
        let yml = "Lint/DeprecatedReference:\n  Enabled: true\n  Foo: [1, {a: 2}]\n";
        assert_eq!(run(yml, SRC), Some(0));
    }

    #[test]
    fn project_index_goes_to_the_bridge() {
        for value in ["true", "1", "yes_please"] {
            let yml = format!("AllCops:\n  UseProjectIndex: {value}\n");
            assert_eq!(run(&yml, SRC), None, "{value}");
        }
    }
}
