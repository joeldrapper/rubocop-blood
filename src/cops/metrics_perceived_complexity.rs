//! `Metrics/PerceivedComplexity`: see `metrics_method_complexity.rs`, which holds the
//! `MethodComplexity` mixin and the scoring shared by the three cops.

use super::mixins::method_complexity::{self as mc, Kind};

pub const COP_NAME: &str = "Metrics/PerceivedComplexity";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PerceivedComplexity),
    notes: "0 diffs (native-confirmed under every config): spec corpus (26), 5 repos own+default (5849), default repos at Max 0 Ruby 2.7/3.4/parser_prism, AllowedMethods, AllowedPatterns (string+regexp), Max 3, deprecated IgnoredMethods/IgnoredPatterns, plus edge files (__ENCODING__/__FILE__ patterns, define_method names, numblock/itblock) under all variants; also edge files at Ruby 2.7/3.4 for Max 0-8, Float Max (printed truncated), non-numeric Max (ArgumentError per method), case/when/in, &., ||=, iterating/numblock/it blocks, define_method, and CRLF/Latin-1/Shift_JIS/binary/broken-UTF-8 names against ASCII and non-ASCII AllowedMethods/AllowedPatterns (CompatibilityError/ArgumentError like upstream), full formatter output compared",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct PerceivedComplexity;

impl super::NativeCop for PerceivedComplexity {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        mc::configure(Kind::Perceived, COP_NAME, cop_config, config)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;

    /// `configure` must succeed natively (an `Err` silently sends the cop
    /// to the Ruby bridge) for the default config and the verified variants.
    #[test]
    fn configures_natively() {
        let variants = [
            "",
            "Metrics/PerceivedComplexity:\n  Max: 0\n",
            "Metrics/PerceivedComplexity:\n  Max: 3\n  AllowedMethods: [call]\n  AllowedPatterns: ['^test_']\n",
        ];
        for (i, yml) in variants.iter().enumerate() {
            let dir = std::env::temp_dir().join(format!(
                "rubocop-native-perceived-complexity-{}-{i}",
                std::process::id()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
            let mut opts = ConfigOptions::new(dir.clone());
            opts.home = None;
            opts.xdg_config_home = None;
            let store = ConfigStore::new(opts).unwrap();
            let config = store.for_dir(&dir).unwrap();
            let cop_config = config.for_badge_owned(COP_NAME);
            let ok = PerceivedComplexity.configure(&cop_config, &config).is_ok();
            let _ = std::fs::remove_dir_all(&dir);
            assert!(ok, "configure returned Err for {yml:?}");
        }
    }
}
