//! `ConfigValidator#validate` and `NameSimilarity`.
//!
//! Messages are upstream's with Rainbow disabled (no ANSI codes); warnings
//! are reported with their color for the output sink.

use super::context::{Color, Ctx};
use super::error::ConfigError;
use super::obsoletion::Subject;
use super::value::{Hash, Value, hget};

const COMMON_PARAMS: [&str; 12] = [
    "Exclude",
    "Include",
    "Severity",
    "inherit_mode",
    "AutoCorrect",
    "StyleGuide",
    "Details",
    "Enabled",
    "Reference",
    "References",
    "Safe",
    "SafeAutoCorrect",
];
const INTERNAL_PARAMS: [&str; 10] = [
    "Description",
    "StyleGuide",
    "Preview",
    "VersionAdded",
    "VersionChanged",
    "VersionRemoved",
    "Reference",
    "References",
    "Safe",
    "SafeAutoCorrect",
];
const NEW_COPS_VALUES: [&str; 3] = ["pending", "disable", "enable"];
const SEVERITIES: [&str; 6] = [
    "info",
    "refactor",
    "convention",
    "warning",
    "error",
    "fatal",
];

/// What validation reads besides the hash itself.
pub struct Validation<'a> {
    pub ctx: &'a std::sync::Arc<Ctx>,
    pub hash: &'a Hash,
    pub loaded_path: &'a str,
    pub target_ruby_version: &'a dyn Fn() -> f64,
}

impl Validation<'_> {
    fn smart_loaded_path(&self) -> String {
        self.ctx.env.smart_path(self.loaded_path)
    }

    fn internal(&self) -> bool {
        let base = self
            .ctx
            .env
            .expand(&format!("{}/config", self.ctx.opts.rubocop_home));
        self.ctx.env.expand(self.loaded_path).starts_with(&base)
    }

    /// `ConfigValidator#validate`.
    pub fn validate(&self) -> Result<(), ConfigError> {
        check_cop_config_value(self.hash, None)?;
        self.reject_conflicting_safe_settings()?;
        if self.internal() {
            return Ok(());
        }
        let default = super::loader::default_configuration(self.ctx)?;
        let (valid, invalid): (Vec<&Value>, Vec<&Value>) =
            self.hash.keys().partition(|k| default.contains_key(*k));
        self.validate_parameter_shape(&valid)?;
        self.check_obsoletions()?;
        self.alert_about_unrecognized_cops(&invalid)?;
        self.validate_all_cops_parameters()?;
        self.validate_parameter_names(&valid, &default);
        self.validate_enforced_styles(&valid, &default)?;
        self.validate_syntax_cop(&default)?;
        self.reject_mutually_exclusive_defaults()
    }

    fn reject_conflicting_safe_settings(&self) -> Result<(), ConfigError> {
        for (name, cfg) in self.hash {
            let Value::Hash(h) = cfg else { continue };
            if hget(h, "Safe") == Some(&Value::Bool(false))
                && hget(h, "SafeAutoCorrect") == Some(&Value::Bool(true))
            {
                return Err(ConfigError::validation(format!(
                    "Unsafe cops cannot have a safe autocorrection (section {} in {})",
                    name.to_s(),
                    self.smart_loaded_path()
                )));
            }
        }
        Ok(())
    }

    fn validate_parameter_shape(&self, valid: &[&Value]) -> Result<(), ConfigError> {
        for name in valid {
            match self.hash.get(*name) {
                Some(Value::Nil) => {
                    return Err(ConfigError::validation(format!(
                        "empty section {} found in {}",
                        name.inspect(),
                        self.smart_loaded_path()
                    )));
                }
                Some(Value::Hash(_)) => {}
                Some(other) => {
                    return Err(ConfigError::validation(format!(
                        "The configuration for {} in {} is not a Hash.\n\nFound: {}\n",
                        name.inspect(),
                        self.smart_loaded_path(),
                        other.inspect()
                    )));
                }
                None => {}
            }
        }
        Ok(())
    }

    fn check_obsoletions(&self) -> Result<(), ConfigError> {
        let g = self.ctx.globals();
        let subject = Subject {
            hash: self.hash,
            smart_loaded_path: self.smart_loaded_path(),
            loaded_plugins: &g.loaded_plugins,
            loaded_features: &g.loaded_features,
            target_ruby_version: self.target_ruby_version,
        };
        let (errors, warnings) = g.obsoletion.check(&subject);
        if !errors.is_empty() {
            return Err(ConfigError::validation(errors.join("\n")));
        }
        if !warnings.is_empty() {
            self.ctx
                .warn(Color::Yellow, &format!("Warning: {}", warnings.join("\n")));
        }
        Ok(())
    }

    fn alert_about_unrecognized_cops(&self, invalid: &[&Value]) -> Result<(), ConfigError> {
        let g = self.ctx.globals();
        let mut unknown = vec![];
        for name in invalid {
            let n = name.to_s();
            if g.registry.contains_cop_matching(&[n.as_str()]) {
                continue;
            }
            if g.obsoletion.deprecated_cop_name(&n) {
                continue;
            }
            if n == "inherit_mode" {
                continue;
            }
            let suggestion = suggestion(&g.registry, &n).unwrap_or_default();
            let message = format!(
                "unrecognized cop or department {n} found in {}\n{suggestion}",
                self.smart_loaded_path()
            );
            unknown.push(message.trim_end().to_string());
        }
        if unknown.is_empty() {
            return Ok(());
        }
        if self.ctx.opts.ignore_unrecognized_cops {
            self.ctx.warn(
                Color::Yellow,
                "The following cops or departments are not recognized and will be ignored:",
            );
            self.ctx.warn(Color::None, &unknown.join("\n"));
            return Ok(());
        }
        Err(ConfigError::validation(unknown.join("\n")))
    }

    fn all_cops(&self, key: &str) -> Option<&Value> {
        hget(self.hash, "AllCops").and_then(|a| a.get(key))
    }

    fn validate_all_cops_parameters(&self) -> Result<(), ConfigError> {
        let path = self.smart_loaded_path();
        if let Some(v) = self.all_cops("NewCops") {
            let ok =
                matches!(v, Value::Nil) || v.as_str().is_some_and(|s| NEW_COPS_VALUES.contains(&s));
            if !ok {
                return Err(ConfigError::validation(format!(
                    "invalid {} for `NewCops` found in {path}\nValid choices are: pending, disable, enable",
                    v.to_s()
                )));
            }
        }
        let g = self.ctx.globals();
        for (name, section) in self.hash {
            let n = name.to_s();
            let Value::Hash(section) = section else {
                continue;
            };
            if n == "AllCops" || !g.registry.is_department(&n) {
                continue;
            }
            let Some(v) = hget(section, "NewCops") else {
                continue;
            };
            let ok = match v {
                Value::Nil | Value::Float(_) | Value::Int(_) => true,
                Value::Str(s) => {
                    NEW_COPS_VALUES.contains(&s.as_str())
                        || super::regex::compile(r"\A\d+(\.\d+)*\z", 0)
                            .is_ok_and(|r| r.find(s).is_some())
                }
                _ => false,
            };
            if !ok {
                return Err(ConfigError::validation(format!(
                    "invalid {} for `NewCops` found in {path}\nValid choices for a department are: pending, disable, enable, or a version string like '1.50'",
                    v.to_s()
                )));
            }
        }
        if let Some(v) = self.all_cops("FailLevel") {
            let ok = match v {
                Value::Nil => true,
                Value::Str(s) | Value::Sym(s) => SEVERITIES.contains(&s.as_str()),
                _ => false,
            };
            if !ok {
                return Err(ConfigError::validation(format!(
                    "invalid {} for `FailLevel` found in {path}\nValid choices are: {}",
                    v.to_s(),
                    SEVERITIES.join(", ")
                )));
            }
        }
        if let Some(v) = self.all_cops("Preview")
            && !matches!(v, Value::Nil | Value::Bool(_))
        {
            return Err(ConfigError::validation(format!(
                "invalid {} for `Preview` found in {path}\nValid choices are: true, false",
                v.to_s()
            )));
        }
        Ok(())
    }

    fn validate_parameter_names(&self, valid: &[&Value], default: &Hash) {
        let g = self.ctx.globals();
        for name in valid {
            let Some(Value::Hash(cfg)) = self.hash.get(*name) else {
                continue;
            };
            let Some(Value::Hash(dflt)) = default.get(*name) else {
                continue;
            };
            for param in cfg.keys() {
                let p = param.to_s();
                if COMMON_PARAMS.contains(&p.as_str()) || dflt.contains_key(param) {
                    continue;
                }
                if p == "NewCops" && g.registry.is_department(&name.to_s()) {
                    continue;
                }
                let supported: Vec<String> = dflt
                    .keys()
                    .map(Value::to_s)
                    .filter(|k| !INTERNAL_PARAMS.contains(&k.as_str()))
                    .collect();
                self.ctx.warn(
                    Color::Yellow,
                    &format!(
                        "Warning: {} does not support {p} parameter.\n\nSupported parameters are:\n\n  - {}\n",
                        name.to_s(),
                        supported.join("\n  - ")
                    ),
                );
            }
        }
    }

    fn validate_enforced_styles(
        &self,
        valid: &[&Value],
        default: &Hash,
    ) -> Result<(), ConfigError> {
        for name in valid {
            let Some(Value::Hash(cfg)) = self.hash.get(*name) else {
                continue;
            };
            for (style_name, style) in cfg.iter() {
                let sn = style_name.to_s();
                if !sn.starts_with("Enforced") {
                    continue;
                }
                let supported_key = to_supported_styles(&sn);
                let Some(valid_styles) = default.get(*name).and_then(|d| d.get(&supported_key))
                else {
                    continue;
                };
                if !valid_styles.truthy() {
                    continue;
                }
                let list = valid_styles.to_array();
                if list.iter().any(|v| v.ruby_eq(style)) {
                    continue;
                }
                let allow_multiple = default
                    .get(*name)
                    .and_then(|d| d.get("AllowMultipleStyles"))
                    .is_some_and(Value::truthy);
                if allow_multiple
                    && let Value::Array(formats) = style
                    && formats.iter().all(|f| list.iter().any(|v| v.ruby_eq(f)))
                {
                    continue;
                }
                let choices: Vec<String> = list.iter().map(Value::to_s).collect();
                return Err(ConfigError::validation(format!(
                    "invalid {sn} '{}' for {} found in {}\nValid choices are: {}",
                    style.to_s(),
                    name.to_s(),
                    self.smart_loaded_path(),
                    choices.join(", ")
                )));
            }
        }
        Ok(())
    }

    fn validate_syntax_cop(&self, default: &Hash) -> Result<(), ConfigError> {
        let Some(syntax) = hget(self.hash, "Lint/Syntax").filter(|v| v.truthy()) else {
            return Ok(());
        };
        let Some(Value::Hash(dflt)) = hget(default, "Lint/Syntax") else {
            return Ok(());
        };
        let mut merged = (**dflt).clone();
        if let Value::Hash(s) = syntax {
            for (k, v) in s.iter() {
                merged.insert(k.clone(), v.clone());
            }
        }
        if Value::hash(merged).ruby_eq(&Value::Hash(dflt.clone())) {
            return Ok(());
        }
        Err(ConfigError::validation(format!(
            "configuration for Lint/Syntax cop found in {}\nIt's not possible to disable this cop.",
            self.smart_loaded_path()
        )))
    }

    fn reject_mutually_exclusive_defaults(&self) -> Result<(), ConfigError> {
        let d = self
            .all_cops("DisabledByDefault")
            .is_some_and(Value::truthy);
        let e = self.all_cops("EnabledByDefault").is_some_and(Value::truthy);
        if d && e {
            return Err(ConfigError::validation(
                "Cops cannot be both enabled by default and disabled by default",
            ));
        }
        Ok(())
    }
}

/// `ConfigValidator#check_cop_config_value`.
fn check_cop_config_value(hash: &Hash, parent: Option<&Value>) -> Result<(), ConfigError> {
    for (key, value) in hash {
        if let Value::Hash(h) = value {
            check_cop_config_value(h, Some(key))?;
        }
        let Value::Str(v) = value else { continue };
        let k = key.to_s();
        let supposed = match k.as_str() {
            "Enabled" if !["pending", "preview", "override_department"].contains(&v.as_str()) => {
                "a boolean"
            }
            "AutoCorrect" if !["always", "contextual", "disabled"].contains(&v.as_str()) => {
                "`always`, `contextual`, `disabled`, or a boolean"
            }
            "References" => "an array of strings",
            _ => continue,
        };
        if !matches!(
            k.as_str(),
            "Enabled" | "Safe" | "SafeAutoCorrect" | "AutoCorrect" | "References"
        ) {
            continue;
        }
        return Err(ConfigError::validation(format!(
            "Property {k} of {} cop is supposed to be {supposed} and {v} is not.",
            parent.map(Value::to_s).unwrap_or_default()
        )));
    }
    Ok(())
}

/// `Util.to_supported_styles`.
fn to_supported_styles(enforced: &str) -> String {
    let s = match enforced.strip_prefix("Enforced") {
        Some(rest) => format!("Supported{rest}"),
        None => enforced.to_string(),
    };
    s.replacen("Style", "Styles", 1)
}

fn suggestion(registry: &super::registry::Registry, name: &str) -> Option<String> {
    let mut names: Vec<String> = registry.departments().to_vec();
    names.extend(registry.names().map(str::to_string));
    let similar = find_similar_names(name, &names);
    if !similar.is_empty() {
        return Some(format!("Did you mean `{}`?", similar.join("`, `")));
    }
    let prefix = format!("{name}/");
    let depts: Vec<&String> = registry
        .departments()
        .iter()
        .filter(|d| d.starts_with(&prefix))
        .collect();
    if depts.is_empty() {
        return None;
    }
    let list: Vec<&str> = depts.iter().map(|d| d.as_str()).collect();
    Some(format!(
        "{name} is not a department. Use `{}`.",
        list.join("`, `")
    ))
}

/// `NameSimilarity.find_similar_names` (DidYouMean::SpellChecker), with
/// Ruby's unstable `sort_by!` order for equal scores
/// ([`crate::directives::find_similar_names`]).
pub fn find_similar_names(target: &str, names: &[String]) -> Vec<String> {
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    crate::directives::find_similar_names(target, &names)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn similar_names() {
        let names: Vec<String> = [
            "Layout/LineLength",
            "Layout/LineEndStringConcatenationIndentation",
            "Style/Documentation",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert_eq!(
            find_similar_names("Layout/LineLenght", &names),
            ["Layout/LineLength"]
        );
        assert_eq!(
            to_supported_styles("EnforcedHashRocketStyle"),
            "SupportedHashRocketStyles"
        );
    }
}
