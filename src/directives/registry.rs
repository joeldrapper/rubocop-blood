//! What the directive machinery needs to know about cops: the global cop
//! registry (`CopRegistry`) and the configuration that applies to one file
//! under the run's options (`DirectiveConfig`).
//!
//! `CopIndex` is a ready-made `CopRegistry` over a list of cop names in
//! registry order; the runner can build one from `Config::cop_names` and share
//! it. `StaticConfig` is a `DirectiveConfig` for tests, built from the 1.92.3
//! default configuration (`cops_1_92_3.tsv`, generated from the gem's
//! registry order and `config/default.yml`).

use std::collections::{HashMap, HashSet};

/// The global cop registry (`RuboCop::Cop::Registry.global`), as directives
/// see it.
pub trait CopRegistry {
    /// Every registered cop, in registration order (`Registry#names`).
    fn cop_names(&self) -> Vec<&str>;
    /// The departments, in the order their first cop was registered
    /// (`Registry#departments`).
    fn departments(&self) -> Vec<&str>;
    /// `Registry#names.include?(name)`: an exact, qualified cop name.
    fn cop_exists(&self, name: &str) -> bool;
    /// `Registry#department?(name)`.
    fn department_exists(&self, name: &str) -> bool;
    /// `Registry#names_for_department(dept)`, in registration order.
    fn cops_in_department(&self, dept: &str) -> Vec<&str>;
}

/// The run's view of the configuration for one file. The lead implements
/// this on the real `Config` plus run options.
pub trait DirectiveConfig {
    /// `Registry#disabled_names(config)` on the run's registry, i.e.
    /// `Cop::Registry.global` filtered the way `Runner#mobilized_cop_classes`
    /// filters it (no `Test` department, `--except` cops removed, only the
    /// `--only` cops when given, cops without default config removed,
    /// `StyleGuideCopsOnly`): the names of the cops in it that are not
    /// enabled (`Registry#enabled_cop_name?` is false), in registry order.
    fn config_disabled_cops(&self) -> Vec<String>;
    /// `config.dig(cop, 'Enabled') == true` (the merged configuration hash,
    /// not `for_cop`).
    fn enabled_set_to_true(&self, cop: &str) -> bool;
    /// `Registry#enabled_cop_name?(cop, config)` with the run's options:
    /// true when `--only` names the cop, else `Enabled` is `true`, or
    /// `pending` with new cops enabled, or `preview` under preview; and with
    /// `--safe`, the cop must be `Safe`.
    fn cop_enabled(&self, cop: &str) -> bool;
    /// `for_cop(cop)['Enabled'] == 'pending' && !registry.enabled_pending_cop?(...)`.
    fn pending_not_enabled(&self, cop: &str) -> bool;
    /// `preview? && default_configuration[cop]['Preview']['Enabled'] == false
    /// && !config.cop_enabled?(cop)` (the first half of
    /// `RedundantCopDisableDirective#disabled_by_preview?` after its registry
    /// check).
    fn disabled_by_preview(&self, cop: &str) -> bool;
    /// `cop.excluded_file?(path)` for the cop (its `Exclude` patterns).
    fn cop_excluded_for_file(&self, cop: &str) -> bool;
}

/// A `CopRegistry` over a fixed list of qualified cop names.
#[derive(Debug, Clone)]
pub struct CopIndex {
    names: Vec<String>,
    set: HashSet<String>,
    departments: Vec<String>,
    by_department: HashMap<String, Vec<usize>>,
}

impl CopIndex {
    /// `names` in registry order. A cop's department is everything before
    /// its last `/` (`RSpec/Rails/HttpStatus` is in `RSpec/Rails`).
    pub fn new<I, S>(names: I) -> CopIndex
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let names: Vec<String> = names.into_iter().map(Into::into).collect();
        let mut departments = Vec::new();
        let mut by_department: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, name) in names.iter().enumerate() {
            let Some(slash) = name.rfind('/') else {
                continue;
            };
            let dept = &name[..slash];
            let entry = by_department.entry(dept.to_string()).or_insert_with(|| {
                departments.push(dept.to_string());
                Vec::new()
            });
            entry.push(i);
        }
        let set = names.iter().cloned().collect();
        CopIndex {
            names,
            set,
            departments,
            by_department,
        }
    }

    /// The cops of RuboCop 1.92.3 (no plugins), in registry order.
    pub fn rubocop_1_92_3() -> CopIndex {
        CopIndex::new(default_cops().map(|(name, _, _)| name))
    }
}

impl CopRegistry for CopIndex {
    fn cop_names(&self) -> Vec<&str> {
        self.names.iter().map(String::as_str).collect()
    }

    fn departments(&self) -> Vec<&str> {
        self.departments.iter().map(String::as_str).collect()
    }

    fn cop_exists(&self, name: &str) -> bool {
        self.set.contains(name)
    }

    fn department_exists(&self, name: &str) -> bool {
        self.by_department.contains_key(name)
    }

    fn cops_in_department(&self, dept: &str) -> Vec<&str> {
        self.by_department
            .get(dept)
            .map(|ix| ix.iter().map(|&i| self.names[i].as_str()).collect())
            .unwrap_or_default()
    }
}

const DEFAULT_COPS: &str = include_str!("cops_1_92_3.tsv");

/// (name, `Enabled`, `Preview: Enabled`) for every 1.92.3 cop.
fn default_cops() -> impl Iterator<Item = (&'static str, &'static str, &'static str)> {
    DEFAULT_COPS
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
        .map(|l| {
            let mut parts = l.split('\t');
            let name = parts.next().unwrap_or_default();
            let enabled = parts.next().unwrap_or_default();
            let preview = parts.next().unwrap_or("-");
            (name, enabled, preview)
        })
}

/// A `DirectiveConfig` for the 1.92.3 default configuration with default
/// options (no `--only`, `--except`, `--safe`, new cops not enabled, no
/// preview), optionally with overrides. For tests and differential checks.
#[derive(Debug, Clone, Default)]
pub struct StaticConfig {
    /// cop name -> `Enabled` value (`true`, `false`, `pending`, `preview`).
    pub enabled: HashMap<String, String>,
    /// Registry order of the cops above.
    pub order: Vec<String>,
    /// Cops `--only` names (they count as enabled).
    pub only: Vec<String>,
    /// Cops removed from the run's registry (`--except`).
    pub except: Vec<String>,
    /// Cops whose `Exclude` matches the file.
    pub excluded: HashSet<String>,
}

impl StaticConfig {
    pub fn rubocop_1_92_3() -> StaticConfig {
        let mut cfg = StaticConfig::default();
        for (name, enabled, _) in default_cops() {
            cfg.order.push(name.to_string());
            cfg.enabled.insert(name.to_string(), enabled.to_string());
        }
        cfg
    }

    /// Sets a cop's `Enabled` value, registering it if unknown.
    pub fn set_enabled(&mut self, cop: &str, value: &str) {
        if !self.enabled.contains_key(cop) {
            self.order.push(cop.to_string());
        }
        self.enabled.insert(cop.to_string(), value.to_string());
    }

    fn in_run_registry(&self, cop: &str) -> bool {
        let dept = cop.rsplit_once('/').map(|(d, _)| d);
        let excepted = self
            .except
            .iter()
            .any(|e| e == cop || Some(e.as_str()) == dept);
        let only_ok = self.only.is_empty()
            || self
                .only
                .iter()
                .any(|e| e == cop || Some(e.as_str()) == dept);
        !excepted && only_ok
    }
}

impl DirectiveConfig for StaticConfig {
    fn config_disabled_cops(&self) -> Vec<String> {
        self.order
            .iter()
            .filter(|c| self.in_run_registry(c) && !self.cop_enabled(c))
            .cloned()
            .collect()
    }

    fn enabled_set_to_true(&self, cop: &str) -> bool {
        self.enabled.get(cop).map(String::as_str) == Some("true")
    }

    fn cop_enabled(&self, cop: &str) -> bool {
        self.only.iter().any(|c| c == cop) || self.enabled_set_to_true(cop)
    }

    fn pending_not_enabled(&self, cop: &str) -> bool {
        self.enabled.get(cop).map(String::as_str) == Some("pending")
    }

    fn disabled_by_preview(&self, _cop: &str) -> bool {
        false
    }

    fn cop_excluded_for_file(&self, cop: &str) -> bool {
        self.excluded.contains(cop)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn index_of_default_cops() {
        let idx = CopIndex::rubocop_1_92_3();
        assert_eq!(idx.cop_names().len(), 613);
        assert!(idx.cop_exists("Layout/LineLength"));
        assert!(!idx.cop_exists("LineLength"));
        assert!(idx.department_exists("Lint"));
        assert!(!idx.department_exists("Lint/Syntax"));
        assert_eq!(
            idx.departments(),
            [
                "Bundler",
                "Gemspec",
                "Layout",
                "Lint",
                "Metrics",
                "Migration",
                "Naming",
                "Security",
                "Style"
            ]
        );
        assert!(
            idx.cops_in_department("Bundler")
                .contains(&"Bundler/OrderedGems")
        );
    }

    #[test]
    fn default_config_disabled_cops() {
        let cfg = StaticConfig::rubocop_1_92_3();
        let disabled = cfg.config_disabled_cops();
        assert_eq!(disabled.len(), 56 + 163);
        assert!(disabled.contains(&"Style/Copyright".to_string()));
        assert!(!cfg.cop_enabled("Style/Copyright"));
        assert!(cfg.cop_enabled("Layout/LineLength"));
    }
}
