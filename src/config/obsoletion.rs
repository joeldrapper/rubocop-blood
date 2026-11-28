//! `ConfigObsoletion` and its rules (renamed, removed, split and extracted
//! cops; changed parameters and enforced styles), loaded from
//! `config/obsoletion.yml` plus any files extensions add.

use super::registry::Badge;
use super::value::{Hash, Value, hget};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub enum Rule {
    Renamed {
        old: String,
        new: String,
        severity: Option<String>,
    },
    Removed {
        old: String,
        reason: Option<String>,
        alternatives: Vec<String>,
        severity: Option<String>,
    },
    Split {
        old: String,
        alternatives: Vec<String>,
    },
    Extracted {
        old: String,
        gem: String,
    },
    ChangedParameter {
        cop: String,
        parameter: String,
        meta: Hash,
    },
    ChangedEnforcedStyles {
        cop: String,
        parameter: String,
        meta: Hash,
    },
}

#[derive(Clone, Debug, Default)]
pub struct Obsoletion {
    pub rules: Vec<Rule>,
}

/// What the rules inspect of the configuration being checked.
pub struct Subject<'a> {
    pub hash: &'a Hash,
    pub smart_loaded_path: String,
    pub loaded_plugins: &'a [String],
    pub loaded_features: &'a [String],
    pub target_ruby_version: &'a dyn Fn() -> f64,
}

fn str_of(v: Option<&Value>) -> Option<String> {
    match v {
        Some(Value::Str(s)) => Some(s.clone()),
        Some(Value::Nil) | None => None,
        Some(other) => Some(other.to_s()),
    }
}

fn strings(v: Option<&Value>) -> Vec<String> {
    v.map(|v| v.to_array().iter().map(Value::to_s).collect())
        .unwrap_or_default()
}

fn to_sentence(items: &[String], connector: &str) -> String {
    if items.len() == 1 {
        return items[0].clone();
    }
    if items.is_empty() {
        return String::new();
    }
    format!(
        "{} {connector} {}",
        items[..items.len() - 1].join(", "),
        items[items.len() - 1]
    )
}

impl Obsoletion {
    /// Loads and merges rule files as `ConfigObsoletion#load_rules` does
    /// (hashes merged, arrays concatenated).
    pub fn from_files(texts: &[String]) -> Obsoletion {
        let mut merged = Hash::new();
        for text in texts {
            let Ok((Some(Value::Hash(h)), _)) = super::yaml::load(text) else {
                continue;
            };
            for (k, v) in Arc::unwrap_or_clone(h) {
                match (merged.get_mut(&k), v) {
                    (Some(Value::Hash(first)), Value::Hash(second)) => {
                        for (k2, v2) in Arc::unwrap_or_clone(second) {
                            Arc::make_mut(first).insert(k2, v2);
                        }
                    }
                    (Some(Value::Array(first)), Value::Array(second)) => {
                        Arc::make_mut(first).extend(Arc::unwrap_or_clone(second))
                    }
                    (Some(slot), v) if matches!(slot, Value::Hash(_) | Value::Array(_)) => {
                        // Ruby's merge! block returns nil for mixed types.
                        let _ = v;
                        *slot = Value::Nil;
                    }
                    (_, v) => {
                        merged.insert(k, v);
                    }
                }
            }
        }
        let mut rules = vec![];
        for kind in ["renamed", "removed", "split", "extracted"] {
            let Some(Value::Hash(data)) = hget(&merged, kind) else {
                continue;
            };
            for (name, conf) in data.iter() {
                if !conf.truthy() {
                    continue;
                }
                let old = name.to_s();
                rules.push(match kind {
                    "renamed" => match conf {
                        Value::Hash(h) => Rule::Renamed {
                            old,
                            new: str_of(hget(h, "new_name")).unwrap_or_default(),
                            severity: str_of(hget(h, "severity")),
                        },
                        v => Rule::Renamed {
                            old,
                            new: v.to_s(),
                            severity: None,
                        },
                    },
                    "removed" => {
                        let empty = Hash::new();
                        let h = conf.as_hash().unwrap_or(&empty);
                        Rule::Removed {
                            old,
                            reason: str_of(hget(h, "reason")),
                            alternatives: strings(hget(h, "alternatives")),
                            severity: str_of(hget(h, "severity")),
                        }
                    }
                    "split" => Rule::Split {
                        old,
                        alternatives: strings(conf.get("alternatives")),
                    },
                    _ => Rule::Extracted {
                        old,
                        gem: conf.to_s(),
                    },
                });
            }
        }
        for kind in ["changed_parameters", "changed_enforced_styles"] {
            let Some(Value::Array(data)) = hget(&merged, kind) else {
                continue;
            };
            for conf in data.iter() {
                let Value::Hash(meta) = conf else { continue };
                let cops = strings(hget(meta, "cops"));
                let params = strings(hget(meta, "parameters"));
                for cop in &cops {
                    for parameter in &params {
                        rules.push(if kind == "changed_parameters" {
                            Rule::ChangedParameter {
                                cop: cop.clone(),
                                parameter: parameter.clone(),
                                meta: (**meta).clone(),
                            }
                        } else {
                            Rule::ChangedEnforcedStyles {
                                cop: cop.clone(),
                                parameter: parameter.clone(),
                                meta: (**meta).clone(),
                            }
                        });
                    }
                }
            }
        }
        Obsoletion { rules }
    }

    pub fn core() -> Obsoletion {
        Obsoletion::from_files(&[include_str!("../../vendor/rubocop/obsoletion.yml").to_string()])
    }

    /// `ConfigObsoletion#legacy_cop_names`.
    pub fn legacy_cop_names(&self) -> impl Iterator<Item = &str> {
        self.rules.iter().filter_map(|r| match r {
            Rule::Renamed { old, .. }
            | Rule::Removed { old, .. }
            | Rule::Split { old, .. }
            | Rule::Extracted { old, .. } => Some(old.as_str()),
            _ => None,
        })
    }

    pub fn deprecated_cop_name(&self, name: &str) -> bool {
        self.legacy_cop_names().any(|n| n == name)
    }

    /// `ConfigObsoletion.deprecated_names_for`.
    pub fn deprecated_names_for(&self, cop: &str) -> Vec<String> {
        self.rules
            .iter()
            .filter_map(|r| match r {
                Rule::Renamed { old, new, .. } if new == cop => Some(old.clone()),
                _ => None,
            })
            .collect()
    }

    /// `reject_obsolete!` plus the warnings: `(errors, warnings)`.
    pub fn check(&self, s: &Subject) -> (Vec<String>, Vec<String>) {
        let mut errors = vec![];
        let mut warnings = vec![];
        for rule in &self.rules {
            if !violated(rule, s) {
                continue;
            }
            let msg = message(rule, s);
            if is_warning(rule) {
                warnings.push(msg);
            } else {
                errors.push(msg);
            }
        }
        (errors, warnings)
    }

    /// `ConfigObsoletion#messages`: every violated rule but extracted ones.
    pub fn messages(&self, s: &Subject) -> Vec<String> {
        self.rules
            .iter()
            .filter(|r| !matches!(r, Rule::Extracted { .. }) && violated(r, s))
            .map(|r| message(r, s))
            .collect()
    }
}

fn is_warning(rule: &Rule) -> bool {
    match rule {
        Rule::Renamed { severity, .. } | Rule::Removed { severity, .. } => {
            severity.as_deref() == Some("warning")
        }
        Rule::ChangedParameter { meta, .. } | Rule::ChangedEnforcedStyles { meta, .. } => {
            str_of(hget(meta, "severity")).as_deref() == Some("warning")
        }
        _ => false,
    }
}

fn cop_rule_violated(old: &str, s: &Subject) -> bool {
    s.hash.contains_key(&Value::str(old))
        || s.hash.contains_key(&Value::Str(Badge::parse(old).cop_name))
}

fn applies_to_ruby(meta: &Hash, s: &Subject) -> bool {
    match hget(meta, "minimum_ruby_version") {
        None | Some(Value::Nil) => true,
        Some(Value::Float(v)) => (s.target_ruby_version)() >= *v,
        Some(Value::Int(v)) => (s.target_ruby_version)() >= *v as f64,
        Some(_) => true,
    }
}

fn violated(rule: &Rule, s: &Subject) -> bool {
    match rule {
        Rule::Renamed { old, .. } | Rule::Removed { old, .. } | Rule::Split { old, .. } => {
            cop_rule_violated(old, s)
        }
        Rule::Extracted { old, gem } => {
            if s.loaded_plugins.iter().any(|p| p == gem)
                || s.loaded_features.iter().any(|f| f == gem)
            {
                return false;
            }
            !affected_cops(old, s).is_empty()
        }
        Rule::ChangedParameter {
            cop,
            parameter,
            meta,
        } => {
            applies_to_ruby(meta, s)
                && s.hash
                    .get(&Value::str(cop))
                    .and_then(Value::as_hash)
                    .is_some_and(|h| h.contains_key(&Value::str(parameter)))
        }
        Rule::ChangedEnforcedStyles {
            cop,
            parameter,
            meta,
        } => {
            let base = applies_to_ruby(meta, s)
                && s.hash
                    .get(&Value::str(cop))
                    .and_then(Value::as_hash)
                    .is_some_and(|h| h.contains_key(&Value::str(parameter)));
            base && s
                .hash
                .get(&Value::str(cop))
                .and_then(|c| c.get(parameter))
                .zip(hget(meta, "value"))
                .is_some_and(|(a, b)| a.ruby_eq(b))
        }
    }
}

fn affected_cops(old: &str, s: &Subject) -> Vec<String> {
    let Some(prefix) = old.strip_suffix('*') else {
        // Upstream calls `any?` on the String and raises; only `Dept/*`
        // entries exist.
        return vec![old.to_string()];
    };
    let department = prefix.trim_end_matches('/');
    s.hash
        .keys()
        .filter_map(|k| k.as_str())
        .filter(|k| *k == department || k.starts_with(&format!("{department}/")))
        .map(str::to_string)
        .collect()
}

fn message(rule: &Rule, s: &Subject) -> String {
    let path = &s.smart_loaded_path;
    let cop_message =
        |m: String| format!("{m}\n(obsolete configuration found in {path}, please update it)");
    match rule {
        Rule::Renamed { old, new, .. } => {
            let ob = Badge::parse(old);
            let nb = Badge::parse(new);
            let verb = if ob.department != nb.department && ob.cop_name == nb.cop_name {
                "moved"
            } else {
                "renamed"
            };
            cop_message(format!("The `{old}` cop has been {verb} to `{new}`."))
        }
        Rule::Removed {
            old,
            reason,
            alternatives,
            ..
        } => {
            let base = format!("The `{old}` cop has been removed");
            let alts: Vec<String> = alternatives.iter().map(|a| format!("`{a}`")).collect();
            cop_message(if let Some(r) = reason {
                format!("{base} since {}.", r.trim_end_matches('\n'))
            } else if !alts.is_empty() {
                format!(
                    "{base}. Please use {} instead.",
                    to_sentence(&alts, "and/or")
                )
            } else {
                format!("{base}.")
            })
        }
        Rule::Split { old, alternatives } => {
            let alts: Vec<String> = alternatives.iter().map(|a| format!("`{a}`")).collect();
            cop_message(format!(
                "The `{old}` cop has been split into {}.",
                to_sentence(&alts, "and")
            ))
        }
        Rule::Extracted { old, gem } => {
            let affected = affected_cops(old, s);
            let department = old.rsplit_once('/').map(|(d, _)| d).unwrap_or("");
            let name = if affected.len() > 1 {
                format!("`{department}` cops have")
            } else {
                format!("`{old}` has")
            };
            cop_message(format!("{name} been extracted to the `{gem}` gem."))
        }
        Rule::ChangedParameter {
            cop,
            parameter,
            meta,
        } => {
            let base = format!("obsolete parameter `{parameter}` (for `{cop}`) found in {path}");
            if let Some(alt) = str_of(hget(meta, "alternative")) {
                format!(
                    "{base}\n`{parameter}` has been renamed to `{}`.",
                    alt.trim_end_matches('\n')
                )
            } else if let Some(alts) = hget(meta, "alternatives").filter(|v| v.truthy()) {
                let items: Vec<String> = alts
                    .to_array()
                    .iter()
                    .map(|a| format!("`{}`", a.to_s()))
                    .collect();
                format!(
                    "{base}\n`{parameter}` has been renamed to {}.",
                    to_sentence(&items, "and/or")
                )
            } else {
                let reason = str_of(hget(meta, "reason")).unwrap_or_default();
                format!("{base}\n{}", reason.trim_end_matches('\n'))
            }
        }
        Rule::ChangedEnforcedStyles {
            cop,
            parameter,
            meta,
        } => {
            let value = hget(meta, "value").map(Value::to_s).unwrap_or_default();
            let base = format!("obsolete `{parameter}: {value}` (for `{cop}`) found in {path}");
            if let Some(alt) = str_of(hget(meta, "alternative")) {
                format!(
                    "{base}\n`{parameter}: {value}` has been renamed to `{parameter}: {}`.",
                    alt.trim_end_matches('\n')
                )
            } else {
                let reason = str_of(hget(meta, "reason")).unwrap_or_default();
                format!("{base}\n{}", reason.trim_end_matches('\n'))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn loads_core_rules() {
        let o = Obsoletion::core();
        assert!(o.deprecated_cop_name("Layout/AlignArray"));
        assert!(o.deprecated_cop_name("Rails/*"));
        assert!(!o.deprecated_names_for("Layout/ArrayAlignment").is_empty());
    }
}
