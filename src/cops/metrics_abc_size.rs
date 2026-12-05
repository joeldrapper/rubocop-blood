//! `Metrics/AbcSize`: see `metrics_method_complexity.rs`, which holds the
//! `MethodComplexity` mixin and the scoring shared by the three cops.

use super::mixins::method_complexity::{self as mc, Kind};

pub const COP_NAME: &str = "Metrics/AbcSize";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AbcSize),
    notes: "0 diffs, native confirmed per config with the Ruby worker disabled: spec corpus, 5 repos own+default config, Max:0 stress at Ruby 2.7/3.4/parser_prism 3.3+3.4 with and without CountRepeatedAttributes, AllowedMethods/AllowedPatterns/Ignored*/ExcludedMethods, float Max 2.5/4.12/17.5, Max 12345, hand-written edge files incl. define_method(__FILE__) and op-assign RHS cases; negative Max/-0.0 bridged (shared %.4g formatter drops the sign)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct AbcSize;

impl super::NativeCop for AbcSize {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        // The shared `%.4g` formatter drops the sign of a negative `Max`
        // (upstream prints `1.73/-1`, `1.73/-0` for `-0.0`): bridge those.
        match cop_config.get("Max") {
            Some(Value::Int(i)) if *i < 0 => return Err(format!("negative Max {i}")),
            Some(Value::Float(f)) if f.is_sign_negative() => {
                return Err(format!("negative Max {f}"));
            }
            _ => {}
        }
        mc::configure(Kind::AbcSize, COP_NAME, cop_config, config)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// Whether `configure` keeps the cop native under this `.rubocop.yml`.
    fn native(yml: &str) -> bool {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-abc-size-{}-{}",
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
        let ok = AbcSize.configure(&cop_config, &config).is_ok();
        let _ = std::fs::remove_dir_all(&dir);
        ok
    }

    #[test]
    fn configures_natively() {
        assert!(native("AllCops:\n  NewCops: disable\n"));
        assert!(native("Metrics/AbcSize:\n  Max: 0\n"));
        assert!(native(
            "Metrics/AbcSize:\n  Max: 2.5\n  CountRepeatedAttributes: false\n"
        ));
        assert!(native(
            "Metrics/AbcSize:\n  Max: 0\n  AllowedPatterns: ['^e\\d']\n"
        ));
        assert!(!native("Metrics/AbcSize:\n  Max: -1\n"));
        assert!(!native("Metrics/AbcSize:\n  Max: -0.0\n"));
    }
}
