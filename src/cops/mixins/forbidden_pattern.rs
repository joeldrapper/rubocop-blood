//! Upstream's `ForbiddenPattern` (`lib/rubocop/cop/mixin/forbidden_pattern.rb`):
//! `forbidden_pattern?(name)` is whether any `Regexp.new(entry)` of
//! `ForbiddenPatterns` matches the name (sigils included).
//!
//! `cop_config.fetch('ForbiddenPatterns', []).map { Regexp.new(_1) }`: a
//! value that is not an array, an entry that is neither a string nor a
//! regexp, or a string Onigmo rejects makes upstream raise, so those are
//! `Err` (the bridge reproduces it).

use crate::config::CopConfig;
use crate::config::Value;
use crate::config::value::Regexp;
use std::sync::Arc;

#[derive(Debug, Clone, Default)]
pub struct ForbiddenPatterns {
    patterns: Vec<Arc<Regexp>>,
}

impl ForbiddenPatterns {
    pub fn from_config(cop_config: &CopConfig) -> Result<ForbiddenPatterns, String> {
        let values = match cop_config.get("ForbiddenPatterns") {
            None => return Ok(ForbiddenPatterns::default()),
            Some(Value::Array(a)) => a,
            Some(other) => {
                return Err(format!(
                    "ForbiddenPatterns is not an array: {}",
                    other.inspect()
                ));
            }
        };
        let mut patterns = Vec::with_capacity(values.len());
        for v in values.iter() {
            let re = match v {
                Value::Str(s) => Arc::new(Regexp::new(s.clone(), 0)),
                Value::Regexp(r) => r.clone(),
                other => return Err(format!("forbidden pattern {}", other.inspect())),
            };
            if re.compiled().is_none() {
                return Err(format!("invalid forbidden pattern /{}/", re.source));
            }
            patterns.push(re);
        }
        Ok(ForbiddenPatterns { patterns })
    }

    /// `forbidden_pattern?(name)`.
    pub fn matches(&self, name: &str) -> bool {
        self.patterns.iter().any(|re| re.is_match(name))
    }
}
