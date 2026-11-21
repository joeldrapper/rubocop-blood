//! Upstream's `AllowedIdentifiers` and `ForbiddenIdentifiers`
//! (`lib/rubocop/cop/mixin/{allowed,forbidden}_identifiers.rb`): the same
//! lookup on two keys.
//!
//! `allowed_identifier?(name)` is `allowed_identifiers.include?(name.to_s.delete('@$'))`
//! (and `forbidden_identifier?` the same on `ForbiddenIdentifiers`): every
//! `@` and `$` is dropped from the name, and only string entries can equal
//! it. A missing key is `[]`; any other non-array value (`nil`, a string,
//! whose `include?` is a substring test) is `Err`, so the bridge reproduces
//! what upstream does with it.

use crate::config::CopConfig;
use crate::config::Value;

#[derive(Debug, Clone, Default)]
pub struct Identifiers {
    names: Vec<String>,
}

impl Identifiers {
    /// `AllowedIdentifiers` (`key` is the config key).
    pub fn from_config(cop_config: &CopConfig, key: &str) -> Result<Identifiers, String> {
        let names = match cop_config.get(key) {
            None => vec![],
            Some(Value::Array(a)) => a
                .iter()
                .filter_map(|v| match v {
                    Value::Str(s) => Some(s.clone()),
                    _ => None,
                })
                .collect(),
            Some(other) => return Err(format!("{key} is not an array: {}", other.inspect())),
        };
        Ok(Identifiers { names })
    }

    /// `allowed_identifier?(name)` / `forbidden_identifier?(name)`.
    pub fn include(&self, name: &str) -> bool {
        if self.names.is_empty() {
            return false;
        }
        let bare: String = name.chars().filter(|&c| c != '@' && c != '$').collect();
        self.names.contains(&bare)
    }
}
