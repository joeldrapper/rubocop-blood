//! `RuboCop::TargetRuby`: where the target Ruby version comes from, in
//! upstream's order (environment, `TargetRubyVersion`, gemspec
//! `required_ruby_version`, `.ruby-version`, `mise.toml`, `.tool-versions`,
//! the lockfile's `RUBY VERSION`, default 2.7).
//!
//! The gemspec is matched on Prism's AST. Divergence: upstream parses it
//! with the Parser gem (Ruby 2.7 grammar) unless `ParserEngine` is
//! `parser_prism`, so a gemspec only one of the two grammars accepts is
//! read differently.

use super::config::{bundler_lock_file_path, string_to_f, value_to_f};
use super::context::Ctx;
use super::error::ConfigError;
use super::fnmatch;
use super::regex::Lazy;
use super::value::{Hash, Value, hget};
use super::version::{GemRequirement, GemVersion};

pub const KNOWN_RUBIES: [f64; 15] = [
    2.0, 2.1, 2.2, 2.3, 2.4, 2.5, 2.6, 2.7, 3.0, 3.1, 3.2, 3.3, 3.4, 4.0, 4.1,
];
pub const DEFAULT_VERSION: f64 = 2.7;
const OBSOLETE_RUBIES: [(f64, &str); 8] = [
    (1.9, "0.41"),
    (2.0, "0.50"),
    (2.1, "0.57"),
    (2.2, "0.68"),
    (2.3, "0.81"),
    (2.4, "1.12"),
    (2.5, "1.28"),
    (2.6, "1.50"),
];

#[derive(Clone, Debug)]
pub struct TargetRuby {
    pub version: f64,
    /// The source's name, as upstream's messages print it.
    pub source: String,
}

impl TargetRuby {
    pub fn supported(&self) -> bool {
        KNOWN_RUBIES.contains(&self.version)
    }

    /// `ConfigValidator#check_target_ruby`'s message, or `None` when the
    /// version is supported.
    pub fn unsupported_message(&self) -> Option<String> {
        if self.supported() {
            return None;
        }
        let v = super::value::ruby_float_to_s(self.version);
        let last = OBSOLETE_RUBIES
            .iter()
            .find(|(r, _)| *r == self.version)
            .map(|(_, s)| *s);
        let mut msg = match last {
            Some(last) => format!(
                "RuboCop found unsupported Ruby version {v} in {}. {v}-compatible analysis was dropped after version {last}.",
                self.source
            ),
            None => format!("RuboCop found unknown Ruby version {v} in {}.", self.source),
        };
        let supported: Vec<String> = KNOWN_RUBIES
            .iter()
            .map(|r| super::value::ruby_float_to_s(*r))
            .collect();
        msg.push_str(&format!("\nSupported versions: {}", supported.join(", ")));
        Some(msg)
    }
}

static RUBY_VERSION_FILE: Lazy = Lazy::new(r"\A(?:ruby-)?(?<version>\d+\.\d+)");
static MISE_TOML: Lazy = Lazy::new(r#"^ruby = ["'](?<version>\d+\.\d+)"#);
static TOOL_VERSIONS: Lazy = Lazy::new(r"^(?:ruby )(?<version>\d+\.\d+)");
static LOCK_RUBY_SECTION: Lazy = Lazy::new(r"^\s*RUBY\s*VERSION\s*$");
static LOCK_RUBY_LINE: Lazy = Lazy::new(r"^\s*ruby\s+(\d+\.\d+)[p.\d]*\s*$");

/// Finds the target Ruby version for a configuration's `AllCops`, loaded
/// path and base directory.
pub fn find(
    ctx: &Ctx,
    all_cops: &Hash,
    loaded_path: Option<&str>,
    base_dir: &str,
) -> Result<TargetRuby, ConfigError> {
    if let Some(env) = &ctx.opts.target_ruby_version_env {
        return Ok(TargetRuby {
            version: string_to_f(env),
            source: "`RUBOCOP_TARGET_RUBY_VERSION` environment variable".into(),
        });
    }
    match hget(all_cops, "TargetRubyVersion") {
        None | Some(Value::Nil) => {}
        Some(v @ (Value::Float(_) | Value::Int(_) | Value::Str(_))) => {
            return Ok(TargetRuby {
                version: value_to_f(v),
                source: format!(
                    "`TargetRubyVersion` parameter (in {})",
                    loaded_path
                        .map(|p| ctx.env.smart_path(p))
                        .unwrap_or_default()
                ),
            });
        }
        Some(v) => {
            return Err(ConfigError::other(
                "NoMethodError",
                format!("undefined method `to_f' for {}", v.inspect()),
            ));
        }
    }
    if let Some((version, path)) = gemspec_version(ctx, base_dir)? {
        return Ok(TargetRuby {
            version,
            source: format!("`required_ruby_version` parameter (in {path})"),
        });
    }
    for (name, re) in [
        (".ruby-version", &RUBY_VERSION_FILE),
        ("mise.toml", &MISE_TOML),
        (".tool-versions", &TOOL_VERSIONS),
    ] {
        if let Some(file) = ctx.find_file_upwards(name, base_dir, None)
            && crate::rstring::fs_path(&file).is_file()
            && let Ok(bytes) = std::fs::read(crate::rstring::fs_path(&file))
        {
            let text = String::from_utf8_lossy(&bytes);
            if let Some(c) = re.get().captures(&text)
                && let Some(v) = c.at(1)
            {
                return Ok(TargetRuby {
                    version: string_to_f(v),
                    source: format!("`{name}`"),
                });
            }
        }
    }
    if let Some(lock) = bundler_lock_file_path(ctx, loaded_path, base_dir)
        && let Ok(bytes) = std::fs::read(crate::rstring::fs_path(&lock))
    {
        let text = String::from_utf8_lossy(&bytes);
        let mut in_section = false;
        for line in text.split_inclusive('\n') {
            in_section = in_section || LOCK_RUBY_SECTION.is_match(line);
            if !in_section {
                continue;
            }
            if let Some(c) = LOCK_RUBY_LINE.get().captures(line) {
                return Ok(TargetRuby {
                    version: string_to_f(c.at(1).unwrap_or("")),
                    source: format!("`{lock}`"),
                });
            }
        }
    }
    Ok(TargetRuby {
        version: DEFAULT_VERSION,
        source: "default".into(),
    })
}

/// `GemspecFile`: the only `*.gemspec` in the base directory or the
/// nearest parent up to the project root.
fn gemspec_version(ctx: &Ctx, base_dir: &str) -> Result<Option<(f64, String)>, ConfigError> {
    let mut gemspec = None;
    for dir in ctx.ascend(base_dir, ctx.project_root()) {
        let candidates = fnmatch::glob(&format!("{dir}/*.gemspec"), 0);
        if candidates.len() == 1 {
            gemspec = Some(candidates[0].clone());
            break;
        }
    }
    let Some(file) = gemspec else {
        return Ok(None);
    };
    if !crate::rstring::fs_path(&file).is_file() {
        return Ok(None);
    }
    let Ok(source) = std::fs::read(crate::rstring::fs_path(&file)) else {
        return Ok(None);
    };
    let Some(versions) = required_ruby_version(&source) else {
        return Ok(None);
    };
    let req = GemRequirement::new(&versions)
        .map_err(|m| ConfigError::other("Gem::Requirement::BadRequirementError", m))?;
    for v in KNOWN_RUBIES {
        let candidate =
            GemVersion::new(&format!("{}.99", super::value::ruby_float_to_s(v))).unwrap();
        if req.satisfied_by(&candidate) {
            return Ok(Some((v, file)));
        }
    }
    Ok(None)
}

/// The requirement strings of the first `x.required_ruby_version = ...`
/// whose right-hand side upstream understands; `None` when there is none or
/// the gemspec has syntax errors.
fn required_ruby_version(source: &[u8]) -> Option<Vec<String>> {
    let result = ruby_prism::parse(source);
    if result.errors().next().is_some() {
        return None;
    }
    let mut finder = Finder { found: None };
    ruby_prism::Visit::visit(&mut finder, &result.node());
    finder.found?
}

struct Finder {
    found: Option<Option<Vec<String>>>,
}

impl<'pr> ruby_prism::Visit<'pr> for Finder {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        if node.name().as_slice() == b"required_ruby_version="
            && !node.is_safe_navigation()
            && node.block().is_none()
            && let Some(args) = node.arguments()
        {
            let list: Vec<ruby_prism::Node<'pr>> = args.arguments().iter().collect();
            if list.len() == 1 {
                self.found = Some(version_from_rhs(&list[0]));
                return;
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}

fn str_value(node: &ruby_prism::Node) -> Option<String> {
    node.as_string_node()
        .map(|s| String::from_utf8_lossy(s.unescaped()).into_owned())
}

/// `(send $str :freeze)`.
fn frozen_str_value(node: &ruby_prism::Node) -> Option<String> {
    let call = node.as_call_node()?;
    if call.name().as_slice() != b"freeze" || call.arguments().is_some() || call.block().is_some() {
        return None;
    }
    if call.is_safe_navigation() {
        return None;
    }
    str_value(&call.receiver()?)
}

fn all_of(
    nodes: &[ruby_prism::Node],
    f: fn(&ruby_prism::Node) -> Option<String>,
) -> Option<Vec<String>> {
    if nodes.is_empty() {
        return None;
    }
    nodes.iter().map(f).collect()
}

/// `(const (const _ :Gem) :Requirement)`.
fn is_gem_requirement(node: &ruby_prism::Node) -> bool {
    let Some(path) = node.as_constant_path_node() else {
        return false;
    };
    if path.name().map(|n| n.as_slice() == b"Requirement") != Some(true) {
        return false;
    }
    match path.parent() {
        Some(parent) => {
            if let Some(read) = parent.as_constant_read_node() {
                read.name().as_slice() == b"Gem"
            } else if let Some(p) = parent.as_constant_path_node() {
                p.name().map(|n| n.as_slice() == b"Gem") == Some(true)
            } else {
                false
            }
        }
        None => false,
    }
}

fn version_from_rhs(node: &ruby_prism::Node) -> Option<Vec<String>> {
    if let Some(array) = node.as_array_node() {
        let elems: Vec<ruby_prism::Node> = array.elements().iter().collect();
        if elems.iter().all(|e| e.as_string_node().is_some()) {
            return Some(elems.iter().filter_map(str_value).collect());
        }
    }
    if let Some(call) = node.as_call_node()
        && call.name().as_slice() == b"new"
        && !call.is_safe_navigation()
        && call.block().is_none()
        && call.receiver().is_some_and(|r| is_gem_requirement(&r))
        && let Some(args) = call.arguments()
    {
        let list: Vec<ruby_prism::Node> = args.arguments().iter().collect();
        if let Some(v) = all_of(&list, str_value) {
            return Some(v);
        }
        if let Some(v) = all_of(&list, frozen_str_value) {
            return Some(v);
        }
        if list.len() == 1
            && let Some(array) = list[0].as_array_node()
        {
            let elems: Vec<ruby_prism::Node> = array.elements().iter().collect();
            if let Some(v) = all_of(&elems, str_value) {
                return Some(v);
            }
            if let Some(v) = all_of(&elems, frozen_str_value) {
                return Some(v);
            }
        }
    }
    str_value(node).map(|s| vec![s])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gemspec_rhs() {
        let v = |s: &str| required_ruby_version(s.as_bytes());
        assert_eq!(
            v("Gem::Specification.new do |s|\n  s.required_ruby_version = '>= 2.7'\nend\n"),
            Some(vec![">= 2.7".into()])
        );
        assert_eq!(
            v("s.required_ruby_version = Gem::Requirement.new('>= 3.1', '< 4')"),
            Some(vec![">= 3.1".into(), "< 4".into()])
        );
        assert_eq!(v("s.required_ruby_version = ['>= 3.0'.freeze]"), None);
        assert_eq!(v("s.required_ruby_version = \">= #{x}\""), None);
        assert_eq!(v("x = 1"), None);
    }
}
