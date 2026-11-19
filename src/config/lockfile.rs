//! The parts of `Bundler::LockfileParser` (Bundler 4.0) that RuboCop's
//! `Lockfile` reads: the locked specs, sorted by full name, and their
//! source types.

use super::regex::Lazy;
use super::version::GemVersion;

#[derive(Clone, Debug, PartialEq)]
pub enum SourceType {
    Git,
    Gem,
    Path,
    Plugin,
}

#[derive(Clone, Debug)]
pub struct Spec {
    pub name: String,
    pub version: String,
    pub platform: Option<String>,
    pub source: SourceType,
}

impl Spec {
    fn full_name(&self) -> String {
        match &self.platform {
            Some(p) if p != "ruby" => format!("{}-{}-{}", self.name, self.version, p),
            _ => format!("{}-{}", self.name, self.version),
        }
    }
}

static NAME_VERSION: Lazy =
    Lazy::new(r"^( {2}| {4}| {6})(?! )(.*?)(?: \(([^-]*)(?:-(.*))?\))?(!)?(?: ([^ ]+))?$");
static CONFLICT: Lazy = Lazy::new(r"<<<<<<<|=======|>>>>>>>|\|\|\|\|\|\|\|");

/// Parses a lockfile; `None` where Bundler raises a `BundlerError` (which
/// RuboCop's `Lockfile#parser` rescues to nil).
pub fn parse(contents: &str) -> Option<Vec<Spec>> {
    if CONFLICT.is_match(contents) {
        return None;
    }
    let mut specs: Vec<(String, Spec)> = vec![];
    let mut in_source = false;
    let mut source_type: Option<SourceType> = None;
    let mut current: Option<SourceType> = None;
    for raw in contents.split('\n') {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        if line.trim().is_empty() {
            continue;
        }
        match line {
            "GIT" | "GEM" | "PATH" | "PLUGIN SOURCE" => {
                in_source = true;
                current = None;
                source_type = Some(match line {
                    "GIT" => SourceType::Git,
                    "GEM" => SourceType::Gem,
                    "PATH" => SourceType::Path,
                    _ => SourceType::Plugin,
                });
                continue;
            }
            "DEPENDENCIES" | "CHECKSUMS" | "PLATFORMS" | "RUBY VERSION" | "BUNDLED WITH" => {
                in_source = false;
                continue;
            }
            _ => {}
        }
        if !line.starts_with(' ') && !line.starts_with('\t') {
            // /^[^\s]/
            in_source = false;
            continue;
        }
        if !in_source {
            continue;
        }
        if line == "  specs:" {
            current = source_type.clone();
            continue;
        }
        if line.starts_with("  ") && !line.starts_with("   ") && line.contains(": ") {
            // OPTIONS
            let key = &line[2..line.find(':').unwrap()];
            if key.chars().all(|c| c.is_ascii_alphabetic()) && !key.is_empty() {
                continue;
            }
        }
        let Some(caps) = NAME_VERSION.get().captures(line) else {
            continue;
        };
        let spaces = caps.at(1).unwrap_or("");
        if spaces.len() != 4 {
            continue;
        }
        let Some(source) = current.clone() else {
            continue;
        };
        let name = caps.at(2).unwrap_or("").to_string();
        let version_str = caps.at(3).unwrap_or("");
        let version = {
            let v = GemVersion::new(version_str)?;
            v.string
        };
        let spec = Spec {
            name,
            version,
            platform: caps.at(4).map(str::to_string),
            source,
        };
        let full = spec.full_name();
        if let Some(slot) = specs.iter_mut().find(|(k, _)| *k == full) {
            slot.1 = spec;
        } else {
            specs.push((full, spec));
        }
    }
    specs.sort_by(|a, b| a.0.cmp(&b.0));
    Some(specs.into_iter().map(|(_, s)| s).collect())
}

/// `Lockfile#gem_versions`: name => version string, in spec order.
pub fn gem_versions(specs: &[Spec]) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = vec![];
    for s in specs {
        if let Some(slot) = out.iter_mut().find(|(n, _)| *n == s.name) {
            slot.1 = s.version.clone();
        } else {
            out.push((s.name.clone(), s.version.clone()));
        }
    }
    out
}

/// `Lockfile#path_sourced_gem_names`.
pub fn path_sourced_gem_names(specs: &[Spec]) -> Vec<String> {
    specs
        .iter()
        .filter(|s| s.source == SourceType::Path)
        .map(|s| s.name.clone())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_specs() {
        let lock = "PATH\n  remote: .\n  specs:\n    mygem (1.0)\n      rake (>= 1)\n\nGEM\n  remote: https://rubygems.org/\n  specs:\n    rake (13.0.6)\n    nokogiri (1.15.0-x86_64-linux)\n      racc (~> 1.4)\n\nPLATFORMS\n  ruby\n\nRUBY VERSION\n   ruby 3.3.6p108\n";
        let specs = parse(lock).unwrap();
        let names: Vec<_> = specs.iter().map(|s| s.full_name()).collect();
        assert_eq!(
            names,
            ["mygem-1.0", "nokogiri-1.15.0-x86_64-linux", "rake-13.0.6"]
        );
        assert_eq!(path_sourced_gem_names(&specs), ["mygem"]);
        assert_eq!(
            gem_versions(&specs)[1],
            ("nokogiri".into(), "1.15.0".into())
        );
    }
}
