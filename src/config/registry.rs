//! The cop registry as configuration resolution sees it: names and
//! departments in registration order (`Registry.global`), `Badge` parsing
//! and `Registry#qualified_cop_name`.
//!
//! Core cops come from `vendor/rubocop/registry.json`, generated from the
//! pinned gem (`ruby ruby/config_helper.rb --registry`). Plugins and
//! required features add cops through the Ruby helper.

use serde::Deserialize;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, Deserialize)]
pub struct CopMeta {
    pub name: String,
    #[serde(default)]
    pub min_ruby: Option<f64>,
    #[serde(default)]
    pub max_ruby: Option<f64>,
    /// `requires_gem` declarations: gem name => requirement strings.
    #[serde(default)]
    pub gems: Option<HashMap<String, Vec<String>>>,
    #[serde(default)]
    pub min_rails: Option<f64>,
    /// Registered for lazy loading and not loaded yet: the fields above are
    /// unknown until the helper is asked (`Config` does that on demand).
    #[serde(default)]
    pub lazy: bool,
}

#[derive(Deserialize)]
struct RegistryJson {
    departments: Vec<String>,
    cops: Vec<CopMeta>,
}

/// A parsed `Cop::Badge`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Badge {
    pub department: Option<String>,
    pub cop_name: String,
}

impl Badge {
    /// `Badge.parse`: splits on `/` and camel-cases each part.
    pub fn parse(identifier: &str) -> Badge {
        let mut parts: Vec<String> = identifier.split('/').map(camel_case).collect();
        // Ruby's split drops trailing empty strings.
        while parts.len() > 1 && parts.last().is_some_and(|p| p.is_empty()) {
            parts.pop();
        }
        let cop_name = parts.pop().unwrap_or_default();
        let department = if parts.is_empty() {
            None
        } else {
            Some(parts.join("/"))
        };
        Badge {
            department,
            cop_name,
        }
    }

    pub fn qualified(&self) -> bool {
        self.department.is_some()
    }

    pub fn with_department(&self, dept: &str) -> Badge {
        Badge {
            department: Some(dept.to_string()),
            cop_name: self.cop_name.clone(),
        }
    }

    /// `Badge#match?`.
    pub fn matches(&self, other: &Badge) -> bool {
        self.cop_name == other.cop_name
            && (!self.qualified() || self.department == other.department)
    }

    pub fn to_s(&self) -> String {
        match &self.department {
            Some(d) => format!("{d}/{}", self.cop_name),
            None => self.cop_name.clone(),
        }
    }
}

/// `Badge.camel_case`.
fn camel_case(part: &str) -> String {
    if part == "rspec" {
        return "RSpec".into();
    }
    let b = part.as_bytes();
    let needs = b.first().is_some_and(u8::is_ascii_lowercase)
        || b.windows(2)
            .any(|w| w[0] == b'_' && w[1].is_ascii_lowercase());
    if !needs {
        return part.to_string();
    }
    let mut out = String::with_capacity(part.len());
    let chars: Vec<char> = part.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if i == 0 && chars[0].is_ascii_lowercase() {
            out.push(chars[0].to_ascii_uppercase());
            i += 1;
        } else if chars[i] == '_' && i + 1 < chars.len() && chars[i + 1].is_ascii_lowercase() {
            out.push(chars[i + 1].to_ascii_uppercase());
            i += 2;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

#[derive(Clone, Debug)]
pub struct Registry {
    cops: Vec<CopMeta>,
    badges: Vec<Badge>,
    index: HashMap<Badge, usize>,
    departments: Vec<String>,
    unqualified: HashSet<String>,
}

/// Receives `(path, message)` warnings from `qualified_cop_name`.
pub type WarnSink<'a> = &'a mut dyn FnMut(&str, String);

/// `AmbiguousCopName`.
#[derive(Clone, Debug)]
pub struct Ambiguous(pub String);

impl Registry {
    pub fn core() -> Registry {
        static CORE: std::sync::OnceLock<Registry> = std::sync::OnceLock::new();
        CORE.get_or_init(|| {
            let json: RegistryJson =
                serde_json::from_str(include_str!("../../vendor/rubocop/registry.json"))
                    .expect("vendored registry is valid");
            Registry::from_parts(json.departments, json.cops)
        })
        .clone()
    }

    /// The registry the helper reported. A lazily registered core cop takes
    /// its metadata from the vendored registry (the same gem's classes).
    pub fn from_json(value: &serde_json::Value) -> Option<Registry> {
        let json: RegistryJson = serde_json::from_value(value.clone()).ok()?;
        let core = Registry::core();
        let cops = json
            .cops
            .into_iter()
            .map(|c| match core.meta(&c.name) {
                Some(m) if c.lazy && m.name == c.name => m.clone(),
                _ => c,
            })
            .collect();
        Some(Registry::from_parts(json.departments, cops))
    }

    fn from_parts(departments: Vec<String>, cops: Vec<CopMeta>) -> Registry {
        let badges: Vec<Badge> = cops.iter().map(|c| Badge::parse(&c.name)).collect();
        let index = badges
            .iter()
            .enumerate()
            .map(|(i, b)| (b.clone(), i))
            .collect();
        let mut unqualified: HashSet<String> = cops
            .iter()
            .map(|c| c.name.rsplit('/').next().unwrap_or(&c.name).to_string())
            .collect();
        unqualified.insert("RedundantCopDisableDirective".into());
        Registry {
            cops,
            badges,
            index,
            departments,
            unqualified,
        }
    }

    /// Every registered cop, in registration order.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.cops.iter().map(|c| c.name.as_str())
    }

    pub fn cops(&self) -> &[CopMeta] {
        &self.cops
    }

    pub fn meta(&self, name: &str) -> Option<&CopMeta> {
        self.index.get(&Badge::parse(name)).map(|&i| &self.cops[i])
    }

    pub fn departments(&self) -> &[String] {
        &self.departments
    }

    /// `Registry#department?`.
    pub fn is_department(&self, name: &str) -> bool {
        self.departments.iter().any(|d| d == name)
    }

    pub fn registered(&self, badge: &Badge) -> bool {
        self.index.contains_key(badge)
    }

    pub fn contains(&self, name: &str) -> bool {
        self.index.contains_key(&Badge::parse(name))
    }

    /// `Registry#contains_cop_matching?`: a cop's qualified name or its
    /// department is among `names`.
    pub fn contains_cop_matching(&self, names: &[&str]) -> bool {
        self.badges.iter().any(|b| {
            names.contains(&b.to_s().as_str())
                || b.department.as_deref().is_some_and(|d| names.contains(&d))
        })
    }

    pub fn names_for_department(&self, dept: &str) -> Vec<&str> {
        self.cops
            .iter()
            .zip(&self.badges)
            .filter(|(_, b)| b.department.as_deref() == Some(dept))
            .map(|(c, _)| c.name.as_str())
            .collect()
    }

    /// `Registry#qualify_badge`.
    fn qualify_badge(&self, badge: &Badge) -> Vec<Badge> {
        self.departments
            .iter()
            .map(|d| badge.with_department(d))
            .filter(|b| self.registered(b))
            .collect()
    }

    /// `Registry#qualified_cop_name`. Warnings go to `warn` as
    /// `(path, message)`; the caller prints `"#{smart_path}: Warning: #{message}"`.
    pub fn qualified_cop_name(
        &self,
        name: &str,
        path: &str,
        warn: Option<WarnSink<'_>>,
        correct_namespace: bool,
    ) -> Result<String, Ambiguous> {
        let badge = Badge::parse(name);
        let mut warn = warn;
        if let Some(w) = warn.as_mut()
            && !badge.qualified()
            && self.unqualified.contains(name)
        {
            let mut message = format!("no department given for {name}.");
            if path.ends_with(".rb") {
                message.push_str(" Run `rubocop -a --only Migration/DepartmentName` to fix.");
            }
            w(path, message);
        }
        if self.registered(&badge) {
            return Ok(name.to_string());
        }
        if badge.qualified() && !correct_namespace {
            return Ok(name.to_string());
        }
        let potential = self.qualify_badge(&badge);
        match potential.len() {
            0 => Ok(name.to_string()),
            1 => {
                let real = &potential[0];
                if let Some(w) = warn.as_mut()
                    && !badge.matches(real)
                {
                    w(
                        path,
                        format!(
                            "{} has the wrong namespace - replace it with {}",
                            badge.to_s(),
                            badge
                                .with_department(real.department.as_deref().unwrap())
                                .to_s()
                        ),
                    );
                }
                Ok(real.to_s())
            }
            _ => {
                let options: Vec<String> = potential.iter().map(Badge::to_s).collect();
                Err(Ambiguous(format!(
                    "Ambiguous cop name `{}` used in {} needs department qualifier. Did you mean {}?",
                    badge.to_s(),
                    path,
                    options.join(" or ")
                )))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qualifies_names() {
        let r = Registry::core();
        assert_eq!(r.names().count(), 613);
        let mut warnings = vec![];
        let mut w = |p: &str, m: String| warnings.push(format!("{p}: {m}"));
        assert_eq!(
            r.qualified_cop_name("Lint/EndOfLine", "x.yml", Some(&mut w), true)
                .unwrap(),
            "Layout/EndOfLine"
        );
        assert_eq!(
            r.qualified_cop_name("EndOfLine", "x.yml", Some(&mut w), true)
                .unwrap(),
            "Layout/EndOfLine"
        );
        assert_eq!(
            r.qualified_cop_name("NotACop", "x.yml", Some(&mut w), true)
                .unwrap(),
            "NotACop"
        );
        assert_eq!(warnings.len(), 2);
        assert_eq!(
            Badge::parse("layout/end_of_line").to_s(),
            "Layout/EndOfLine"
        );
    }
}
