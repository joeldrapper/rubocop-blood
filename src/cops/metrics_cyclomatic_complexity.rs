//! `Metrics/CyclomaticComplexity`: see `metrics_method_complexity.rs`, which holds the
//! `MethodComplexity` mixin and the scoring shared by the three cops.

use super::mixins::method_complexity::{self as mc, Kind};

pub const COP_NAME: &str = "Metrics/CyclomaticComplexity";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CyclomaticComplexity),
    notes: "Verified (native, no bridge), 0 diffs: spec corpus (26), 5 repos own+default config (6918), edge files at Ruby 2.7/3.4/parser_prism (default and Max 0), Max 0 at 2.7/3.4/parser_prism and Max 3 on default repos, AllowedMethods, AllowedPatterns, deprecated IgnoredMethods/ExcludedMethods/IgnoredPatterns, define_method(__FILE__) with AllowedMethods/AllowedPatterns",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct CyclomaticComplexity;

impl super::NativeCop for CyclomaticComplexity {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        mc::configure(Kind::Cyclomatic, COP_NAME, cop_config, config)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;

    /// `configure` must succeed natively (no bridge) under the default config
    /// and the option variants that were verified, and still score a method.
    #[test]
    fn configures_natively() {
        let variants = [
            "",
            "Metrics/CyclomaticComplexity: {Max: 0}\n",
            "Metrics/CyclomaticComplexity: {Max: 0, AllowedMethods: [initialize, ~]}\n",
            "Metrics/CyclomaticComplexity: {Max: 0, AllowedPatterns: ['^test_', !ruby/regexp '/_for\\z/']}\n",
            "Metrics/CyclomaticComplexity: {Max: 0, IgnoredMethods: [!ruby/regexp '/\\Ato_/', call], IgnoredPatterns: ['^handle'], ExcludedMethods: [x]}\n",
        ];
        for (i, extra) in variants.iter().enumerate() {
            let dir = std::env::temp_dir().join(format!(
                "rubocop-native-cyclomatic-{}-{i}",
                std::process::id()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            let yml = format!("AllCops: {{NewCops: disable}}\n{extra}");
            std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
            let mut opts = ConfigOptions::new(dir.clone());
            opts.home = None;
            opts.xdg_config_home = None;
            let store = ConfigStore::new(opts).unwrap();
            let config = store.for_dir(&dir).unwrap();
            let cop_config = config.for_badge_owned(COP_NAME);
            let cop = CyclomaticComplexity
                .configure(&cop_config, &config)
                .unwrap_or_else(|e| panic!("variant {i} bridged: {e}"));
            let src = "def zzz\n".to_string() + &"  a if b\n".repeat(8) + "end\n";
            let path = dir.join("t.rb");
            let source = SourceFile::from_bytes(path.clone(), src.into_bytes());
            let parse = ruby_prism::parse(&source.raw);
            let file = FileContext::new(&path, &source, &parse, &config);
            let offenses = cop.investigate(&file);
            let _ = std::fs::remove_dir_all(&dir);
            assert_eq!(offenses.len(), 1, "variant {i}");
        }
    }
}
