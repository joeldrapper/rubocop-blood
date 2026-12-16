//! Upstream's `AllowedMethods` and `AllowedPattern` mixins
//! (`lib/rubocop/cop/mixin/allowed_{methods,pattern}.rb`), read once per
//! configuration.
//!
//! * `allowed_method?(name)` is `allowed_methods.include?(name.to_s)`: only
//!   string entries can match (a symbol or regexp entry never equals a
//!   string). `allowed_methods` is `AllowedMethods` plus the deprecated
//!   `IgnoredMethods` and `ExcludedMethods`, unless one of the deprecated
//!   values is a regexp, in which case the deprecated values are patterns.
//! * `matches_allowed_pattern?(str)` tries `Regexp.new(entry)` for every
//!   entry of `AllowedPatterns` and `IgnoredPatterns` (plus the deprecated
//!   method keys when they hold a regexp). A string entry compiles with no
//!   options; a regexp entry keeps its own. Any other entry, or a string
//!   Onigmo rejects, makes upstream raise: [`AllowedMethods::from_config`]
//!   returns `Err` so the cop falls back to the bridge, which reproduces it.

use crate::config::CopConfig;
use crate::config::value::{Regexp, Value};
use std::sync::Arc;

#[derive(Debug, Clone, Default)]
pub struct AllowedMethods {
    methods: Vec<String>,
    patterns: Vec<Arc<Regexp>>,
}

/// `Array(cop_config.fetch(key, []))`.
fn array(cop_config: &CopConfig, key: &str) -> Vec<Value> {
    cop_config.get(key).map(Value::to_array).unwrap_or_default()
}

impl AllowedMethods {
    pub fn from_config(cop_config: &CopConfig) -> Result<AllowedMethods, String> {
        let mut deprecated = array(cop_config, "IgnoredMethods");
        deprecated.extend(array(cop_config, "ExcludedMethods"));
        let deprecated_patterns = deprecated.iter().any(|v| matches!(v, Value::Regexp(_)));

        let mut method_values = array(cop_config, "AllowedMethods");
        let mut pattern_values = array(cop_config, "AllowedPatterns");
        pattern_values.extend(array(cop_config, "IgnoredPatterns"));
        if deprecated_patterns {
            pattern_values.extend(deprecated);
        } else {
            method_values.extend(deprecated);
        }

        let methods = method_values
            .into_iter()
            .filter_map(|v| match v {
                Value::Str(s) => Some(s),
                _ => None,
            })
            .collect();
        let mut patterns = Vec::with_capacity(pattern_values.len());
        for v in pattern_values {
            let re = match v {
                Value::Str(s) => Arc::new(Regexp::new(s, 0)),
                Value::Regexp(r) => r,
                other => {
                    return Err(format!(
                        "allowed pattern {} is not a string or regexp",
                        other.inspect()
                    ));
                }
            };
            if re.compiled().is_none() {
                return Err(format!("invalid allowed pattern /{}/", re.source));
            }
            patterns.push(re);
        }
        Ok(AllowedMethods { methods, patterns })
    }

    /// The string entries of `allowed_methods` (what `allowed_method?`
    /// compares names with).
    pub fn methods(&self) -> &[String] {
        &self.methods
    }

    /// The patterns `matches_allowed_pattern?` tries, in order.
    pub fn patterns(&self) -> &[Arc<Regexp>] {
        &self.patterns
    }

    /// Whether `matches_allowed_pattern?` has any pattern to try.
    pub fn has_patterns(&self) -> bool {
        !self.patterns.is_empty()
    }

    /// `allowed_method?(name)`.
    pub fn allowed_method(&self, name: &str) -> bool {
        self.methods.iter().any(|m| m == name)
    }

    /// `matches_allowed_pattern?(text)`.
    pub fn matches_allowed_pattern(&self, text: &str) -> bool {
        self.patterns.iter().any(|re| re.is_match(text))
    }

    /// `allowed_method?(name) || matches_allowed_pattern?(name)`.
    pub fn allowed(&self, name: &str) -> bool {
        self.allowed_method(name) || self.matches_allowed_pattern(name)
    }
}
