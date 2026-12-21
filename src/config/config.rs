//! `RuboCop::Config`: a resolved configuration and what is derived from it
//! (per-cop configuration and enablement, Include/Exclude matching, target
//! Ruby and Rails versions, the lockfile's gems).

use super::context::Ctx;
use super::error::ConfigError;
use super::pathutil::{self, Env, is_absolute, match_path};
use super::registry::Badge;
use super::target_ruby::{self, TargetRuby};
use super::value::{Hash, Value, hget, hkey};
use crate::rstring::os_text;
use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

/// A cop's configuration: `Config#for_cop` (the cop's own section with
/// `Enabled` resolved) or `Config#for_badge` (merged onto its department's
/// section, which is what `Cop::Base#cop_config` returns).
#[derive(Clone, Debug)]
pub struct CopConfig {
    pub name: String,
    pub params: Hash,
}

impl CopConfig {
    pub fn get(&self, key: &str) -> Option<&Value> {
        hget(&self.params, key)
    }

    /// The resolved `Enabled` value: `true`, `false`, `"pending"`,
    /// `"preview"`, ...
    pub fn enabled(&self) -> &Value {
        self.get("Enabled").unwrap_or(&Value::Nil)
    }

    pub fn str(&self, key: &str) -> Option<&str> {
        self.get(key).and_then(Value::as_str)
    }

    pub fn bool(&self, key: &str) -> Option<bool> {
        self.get(key).and_then(Value::as_bool)
    }

    pub fn int(&self, key: &str) -> Option<i64> {
        match self.get(key) {
            Some(Value::Int(i)) => Some(*i),
            _ => None,
        }
    }

    pub fn strings(&self, key: &str) -> Vec<String> {
        self.get(key)
            .map(|v| v.to_array().iter().map(Value::to_s).collect())
            .unwrap_or_default()
    }
}

/// `Registry` options that change which cops are enabled.
#[derive(Clone, Debug, Default)]
pub struct RegistryOptions {
    /// `--only`, qualified.
    pub only: Option<Vec<String>>,
    /// `--safe`.
    pub safe: bool,
    pub disable_pending_cops: bool,
    pub enable_pending_cops: bool,
    /// `--preview` / `--no-preview`.
    pub preview: Option<bool>,
}

pub struct Config {
    pub(crate) hash: Hash,
    loaded_path: Option<String>,
    pub(crate) ctx: Arc<Ctx>,
    all_cops: Hash,
    base_dir: OnceLock<String>,
    target_ruby: OnceLock<Result<TargetRuby, ConfigError>>,
    gem_versions: OnceLock<Option<Vec<(String, String)>>>,
    path_sourced: OnceLock<Option<Vec<String>>>,
    cop_cache: Mutex<HashMap<String, Arc<CopConfig>>>,
    cops: OnceLock<HashMap<String, Arc<CopConfig>>>,
    badges: OnceLock<HashMap<String, Arc<CopConfig>>>,
    /// [`CopFilter`]s by cop, built on first use.
    filters: RwLock<HashMap<String, Arc<CopFilter>>>,
    path_patterns: Mutex<Vec<Arc<PathPatterns>>>,
}

/// What [`Config::cop_filter`] caches for a cop: the path-independent
/// parts of `Cop::Base#relevant_file?` and `Team#roundup_relevant_cops`.
pub struct CopFilter {
    gems_ok: bool,
    ruby_ok: bool,
    rails_ok: bool,
    /// The cop's Include/Exclude, when it has either: shared by the cops
    /// that have the same ones.
    paths: Option<Arc<PathPatterns>>,
}

/// A cop's Include and Exclude, interned per configuration so that a file
/// is matched once against each distinct pair.
pub struct PathPatterns {
    /// Distinct for each distinct pair of one configuration.
    pub id: usize,
    include: Option<Value>,
    exclude: Option<Value>,
}

impl CopFilter {
    /// Whether the cop's class supports the target Ruby and Rails versions.
    pub fn supports_targets(&self) -> bool {
        self.ruby_ok && self.rails_ok
    }

    /// Whether the target satisfies the cop's `requires_gem` declarations.
    pub fn gems_ok(&self) -> bool {
        self.gems_ok
    }

    /// Its Include/Exclude, when it has either.
    pub fn paths(&self) -> Option<&PathPatterns> {
        self.paths.as_deref()
    }
}

impl std::fmt::Debug for Config {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "#<RuboCop::Config @loaded_path={:?}>", self.loaded_path)
    }
}

impl Config {
    pub(crate) fn new(hash: Hash, loaded_path: Option<String>, ctx: Arc<Ctx>) -> Config {
        let all_cops = match hget(&hash, "AllCops") {
            Some(Value::Hash(h)) => (**h).clone(),
            _ => Hash::new(),
        };
        Config {
            hash,
            loaded_path,
            ctx,
            all_cops,
            base_dir: OnceLock::new(),
            target_ruby: OnceLock::new(),
            gem_versions: OnceLock::new(),
            path_sourced: OnceLock::new(),
            cop_cache: Mutex::new(HashMap::new()),
            cops: OnceLock::new(),
            badges: OnceLock::new(),
            filters: RwLock::new(HashMap::new()),
            path_patterns: Mutex::new(vec![]),
        }
    }

    /// `Config#to_h`: the resolved hash.
    pub fn to_h(&self) -> &Hash {
        &self.hash
    }

    pub fn get(&self, key: &str) -> Option<&Value> {
        hget(&self.hash, key)
    }

    pub fn loaded_path(&self) -> Option<&str> {
        self.loaded_path.as_deref()
    }

    pub(crate) fn env(&self) -> &Env {
        &self.ctx.env
    }

    /// `Config#for_all_cops`.
    pub fn for_all_cops(&self) -> &Hash {
        &self.all_cops
    }

    pub fn all_cops(&self, key: &str) -> Option<&Value> {
        hget(&self.all_cops, key)
    }

    /// Every cop the registry knows, in registration order.
    pub fn cop_names(&self) -> Vec<String> {
        self.ctx
            .globals()
            .registry
            .names()
            .map(str::to_string)
            .collect()
    }

    /// The registry's departments, in registration order.
    pub fn department_names(&self) -> Vec<String> {
        self.ctx.globals().registry.departments().to_vec()
    }

    pub fn smart_loaded_path(&self) -> String {
        match &self.loaded_path {
            Some(p) => self.ctx.env.smart_path(p),
            None => String::new(),
        }
    }

    /// `Config#base_dir_for_path_parameters`.
    pub fn base_dir_for_path_parameters(&self) -> &str {
        self.base_dir
            .get_or_init(|| base_dir_for(&self.ctx, self.loaded_path.as_deref()))
    }

    /// `Config#path_relative_to_config`.
    pub fn path_relative_to_config(&self, path: &str) -> String {
        self.env()
            .relative_path(path, self.base_dir_for_path_parameters())
    }

    // ---- per-cop configuration ----

    fn compute_for_cop(&self, cop: &str) -> CopConfig {
        let g = self.ctx.globals();
        let params = if g.obsoletion.deprecated_cop_name(cop) {
            match self.get(cop) {
                Some(Value::Hash(h)) => (**h).clone(),
                _ => Hash::new(),
            }
        } else {
            let qualified = g
                .registry
                .qualified_cop_name(cop, self.loaded_path.as_deref().unwrap_or(""), None, true)
                .unwrap_or_else(|_| cop.to_string());
            let mut opts = match self.get(&qualified) {
                Some(Value::Hash(h)) => (**h).clone(),
                _ => Hash::new(),
            };
            let enabled = self.enable_cop(&qualified, &opts);
            opts.insert(hkey("Enabled"), enabled);
            for dep in g.obsoletion.deprecated_names_for(cop) {
                if let Some(Value::Hash(h)) = self.get(&dep)
                    && !h.is_empty()
                {
                    for (k, v) in h.iter() {
                        opts.insert(k.clone(), v.clone());
                    }
                }
            }
            opts
        };
        CopConfig {
            name: cop.to_string(),
            params,
        }
    }

    fn enable_cop(&self, qualified: &str, opts: &Hash) -> Value {
        let enabled = hget(opts, "Enabled");
        if enabled == Some(&Value::Bool(true)) || qualified == "Lint/Syntax" {
            return Value::Bool(true);
        }
        let department = self.department_of(qualified);
        let cop_enabled = match enabled {
            Some(v) => v.clone(),
            None => Value::Bool(
                !self
                    .all_cops("DisabledByDefault")
                    .is_some_and(Value::truthy),
            ),
        };
        if cop_enabled == Value::str("override_department") {
            return Value::Bool(true);
        }
        if let Some(Value::Hash(d)) = department
            && hget(d, "Enabled") == Some(&Value::Bool(false))
        {
            return Value::Bool(false);
        }
        cop_enabled
    }

    fn department_of(&self, qualified: &str) -> Option<&Value> {
        let parts: Vec<&str> = qualified.split('/').collect();
        if parts.len() < 2 {
            return None;
        }
        self.get(&parts[..parts.len() - 1].join("/"))
    }

    fn cop_keys(&self) -> Vec<String> {
        let g = self.ctx.globals();
        let mut names: Vec<String> = g.registry.names().map(str::to_string).collect();
        for k in self.hash.keys() {
            if let Some(s) = k.as_str()
                && s.contains('/')
                && !g.registry.contains(s)
            {
                names.push(s.to_string());
            }
        }
        names
    }

    /// `Config#for_cop`: the cop's section with `Enabled` resolved from its
    /// department and `AllCops`. `None` only for names neither registered
    /// nor configured; use [`Config::for_cop_owned`] for those.
    pub fn for_cop(&self, cop: &str) -> Option<&CopConfig> {
        self.cops
            .get_or_init(|| {
                self.cop_keys()
                    .into_iter()
                    .map(|n| {
                        let c = intern(self.compute_for_cop(&n));
                        (n, c)
                    })
                    .collect()
            })
            .get(cop)
            .map(|c| &**c)
    }

    /// `Config#for_cop` for any name.
    pub fn for_cop_owned(&self, cop: &str) -> Arc<CopConfig> {
        self.for_cop(cop);
        if let Some(c) = self.cops.get().and_then(|m| m.get(cop)) {
            return c.clone();
        }
        let mut cache = self.cop_cache.lock().unwrap();
        cache
            .entry(cop.to_string())
            .or_insert_with(|| Arc::new(self.compute_for_cop(cop)))
            .clone()
    }

    fn compute_for_badge(&self, cop: &str) -> CopConfig {
        let badge = Badge::parse(cop);
        let cop_config = self.for_cop_owned(&badge.to_s());
        let department = badge.department.as_deref().and_then(|d| self.get(d));
        match department {
            Some(Value::Hash(dept)) => {
                let mut merged = (**dept).clone();
                for (k, v) in &cop_config.params {
                    merged.insert(k.clone(), v.clone());
                }
                if let (Some(Value::Array(de)), Some(Value::Array(ce))) =
                    (hget(dept, "Exclude"), cop_config.get("Exclude"))
                {
                    merged.insert(hkey("Exclude"), Value::array(union(de, ce)));
                }
                CopConfig {
                    name: cop.to_string(),
                    params: merged,
                }
            }
            _ => (*cop_config).clone(),
        }
    }

    /// `Config#for_badge`: the cop's configuration merged onto its
    /// department's (`Cop::Base#cop_config`).
    pub fn for_badge(&self, cop: &str) -> Option<&CopConfig> {
        self.badges
            .get_or_init(|| {
                self.cop_keys()
                    .into_iter()
                    .map(|n| {
                        let c = intern(self.compute_for_badge(&n));
                        (n, c)
                    })
                    .collect()
            })
            .get(cop)
            .map(|c| &**c)
    }

    /// [`Config::for_badge`] as a shared value (interned: identical
    /// sections of different configs are one allocation).
    pub fn for_badge_arc(&self, cop: &str) -> Arc<CopConfig> {
        self.for_badge(cop);
        match self.badges.get().and_then(|m| m.get(cop)) {
            Some(c) => c.clone(),
            None => Arc::new(self.compute_for_badge(cop)),
        }
    }

    /// The badge configuration of a cop among [`Self::cop_keys`], without
    /// computing it again.
    pub fn cached_badge(&self, cop: &str) -> Option<Arc<CopConfig>> {
        self.for_badge(cop)?;
        self.badges.get()?.get(cop).cloned()
    }

    pub fn for_badge_owned(&self, cop: &str) -> CopConfig {
        match self.for_badge(cop) {
            Some(c) => c.clone(),
            None => self.compute_for_badge(cop),
        }
    }

    /// `Config#for_department`.
    pub fn for_department(&self, dept: &str) -> Hash {
        match self.get(dept) {
            Some(Value::Hash(h)) => (**h).clone(),
            _ => Hash::new(),
        }
    }

    /// `Config#cop_enabled?`.
    pub fn cop_enabled_in_config(&self, cop: &str) -> bool {
        self.for_cop_owned(cop).enabled().truthy()
    }

    /// `Config#missing_default_config_for?`: the default configuration has
    /// the cop but this configuration does not (a plugin this configuration
    /// doesn't load).
    pub fn missing_default_config_for(&self, cop: &str) -> bool {
        let key = hkey(cop);
        !self.hash.contains_key(&key)
            && self
                .ctx
                .globals()
                .default_config
                .as_ref()
                .is_some_and(|d| d.contains_key(&key))
    }

    /// `Registry#enabled?` (`enabled_cop_name?`) for this configuration.
    pub fn cop_enabled(&self, cop: &str, opts: &RegistryOptions) -> bool {
        if opts
            .only
            .as_ref()
            .is_some_and(|o| o.iter().any(|n| n == cop))
        {
            return true;
        }
        let cfg = self.for_cop_owned(cop);
        let enabled = cfg.enabled();
        let cop_enabled = *enabled == Value::Bool(true)
            || self.enabled_pending_cop(enabled, cop, opts)
            || (*enabled == Value::str("preview") && self.preview(opts.preview));
        if opts.safe {
            cop_enabled && cfg.get("Safe").is_none_or(Value::truthy)
        } else {
            cop_enabled
        }
    }

    fn enabled_pending_cop(&self, enabled: &Value, cop: &str, opts: &RegistryOptions) -> bool {
        if opts.disable_pending_cops {
            return false;
        }
        if *enabled != Value::str("pending") {
            return false;
        }
        if opts.enable_pending_cops {
            return true;
        }
        self.enabled_new_cop(cop)
    }

    /// The cops a run with these options mobilizes, in registry order:
    /// `Registry.global.filter_by_badge { !Test && !missing_default_config_for? }.enabled(config)`.
    pub fn enabled_cops(&self, opts: &RegistryOptions) -> Vec<String> {
        let g = self.ctx.globals();
        g.registry
            .names()
            .filter(|n| !n.starts_with("Test/"))
            .filter(|n| !self.missing_default_config_for(n))
            .filter(|n| self.cop_enabled(n, opts))
            .map(str::to_string)
            .collect()
    }

    /// The global cop registry (plugins loaded so far included).
    pub fn registry(&self) -> Arc<super::registry::Registry> {
        self.ctx.globals().registry.clone()
    }

    /// The global cop registry's names, in registration order (plugins
    /// loaded so far included).
    pub fn registry_names(&self) -> Vec<String> {
        self.ctx
            .globals()
            .registry
            .names()
            .map(str::to_string)
            .collect()
    }

    /// `ConfigLoader.default_configuration[cop]['Preview']['Enabled'] == false`.
    pub fn default_preview_disabled(&self, cop: &str) -> bool {
        let g = self.ctx.globals();
        let Some(d) = g.default_config.as_ref() else {
            return false;
        };
        match hget(d, cop) {
            Some(Value::Hash(c)) => match hget(c, "Preview") {
                Some(Value::Hash(p)) => hget(p, "Enabled") == Some(&Value::Bool(false)),
                _ => false,
            },
            _ => false,
        }
    }

    /// `Config#preview?`.
    pub fn preview(&self, option: Option<bool>) -> bool {
        match option {
            Some(p) => p,
            None => self.all_cops("Preview") == Some(&Value::Bool(true)),
        }
    }

    pub fn disabled_new_cops(&self) -> bool {
        self.all_cops("NewCops") == Some(&Value::str("disable"))
    }

    pub fn enabled_new_cops(&self) -> bool {
        self.all_cops("NewCops") == Some(&Value::str("enable"))
    }

    fn new_cops_setting_for(&self, cop: &str) -> Value {
        let dept_setting = match self.department_of(cop) {
            Some(Value::Hash(d)) => hget(d, "NewCops").cloned(),
            _ => None,
        };
        match dept_setting {
            Some(v) if v.truthy() => v,
            _ => self.all_cops("NewCops").cloned().unwrap_or(Value::Nil),
        }
    }

    /// `Config#enabled_new_cop?`.
    pub fn enabled_new_cop(&self, cop: &str) -> bool {
        let setting = self.new_cops_setting_for(cop);
        match setting.to_s().as_str() {
            "enable" => true,
            "" | "pending" | "disable" => false,
            _ => self.new_cops_version_covers(&setting, cop),
        }
    }

    fn new_cops_covered(&self, cop: &str) -> bool {
        let setting = self.new_cops_setting_for(cop);
        match setting.to_s().as_str() {
            "enable" | "disable" => true,
            "" | "pending" => false,
            _ => self.new_cops_version_covers(&setting, cop),
        }
    }

    fn new_cops_version_covers(&self, setting: &Value, cop: &str) -> bool {
        let comparable = |v: &Value| {
            let s = v.to_s();
            if s.starts_with(|c: char| c.is_ascii_digit()) {
                super::version::GemVersion::new(&s)
            } else {
                None
            }
        };
        let added = match self.get(cop) {
            Some(Value::Hash(h)) => hget(h, "VersionAdded").and_then(comparable),
            _ => None,
        };
        match (added, comparable(setting)) {
            (Some(a), Some(p)) => a <= p,
            _ => false,
        }
    }

    /// `Config#pending_cops`: names of pending cops not covered by a
    /// `NewCops` setting, outside disabled departments.
    pub fn pending_cops(&self) -> Vec<String> {
        let mut out = vec![];
        for (k, v) in &self.hash {
            let Some(name) = k.as_str() else { continue };
            if let Some(Value::Hash(d)) = self.department_of(name)
                && hget(d, "Enabled") == Some(&Value::Bool(false))
            {
                continue;
            }
            if v.get("Enabled") != Some(&Value::str("pending")) {
                continue;
            }
            if self.new_cops_covered(name) {
                continue;
            }
            out.push(name.to_string());
        }
        out
    }

    // ---- files ----

    fn patterns_to_include(&self) -> Vec<Value> {
        self.all_cops("Include")
            .map(Value::to_array)
            .unwrap_or_default()
    }

    fn patterns_to_exclude(&self) -> Vec<Value> {
        self.all_cops("Exclude")
            .map(Value::to_array)
            .unwrap_or_default()
    }

    /// `Config#possibly_include_hidden?`.
    pub fn possibly_include_hidden(&self) -> bool {
        self.patterns_to_include().iter().any(|p| match p {
            Value::Regexp(_) => true,
            Value::Str(s) | Value::Sym(s) => s.starts_with('.') || s.contains("/."),
            _ => false,
        })
    }

    /// `Config#file_to_include?`.
    pub fn file_to_include(&self, path: &Path) -> bool {
        self.file_to_include_if(&os_text(path.as_os_str()), |_| true)
    }

    pub(crate) fn file_to_include_if(&self, file: &str, keep: impl Fn(&Value) -> bool) -> bool {
        let relative = self.path_relative_to_config(file);
        let hidden = relative.starts_with('.') && !relative.starts_with("..");
        if hidden && !self.possibly_include_hidden() {
            return false;
        }
        let absolute = self.env().expand(file);
        self.patterns_to_include().iter().any(|pattern| {
            if !keep(pattern) {
                return false;
            }
            let s = pattern.to_s();
            let use_abs = is_absolute(&s) || s.starts_with("..") || relative.starts_with("..");
            match_path(
                self.env(),
                pattern,
                if use_abs { &absolute } else { &relative },
            )
        })
    }

    /// `Config#allowed_camel_case_file?`.
    pub fn allowed_camel_case_file(&self, path: &Path) -> bool {
        let file = os_text(path.as_os_str());
        if pathutil::extname(&file) == ".gemspec" {
            return true;
        }
        self.file_to_include_if(&file, |p| p.to_s().chars().any(|c| c.is_ascii_uppercase()))
    }

    /// `Config#file_to_exclude?`.
    pub fn file_to_exclude(&self, path: &Path) -> bool {
        let file = self.env().expand(&os_text(path.as_os_str()));
        self.patterns_to_exclude()
            .iter()
            .any(|p| match_path(self.env(), p, &file))
    }

    /// `Cop::Base#relevant_file?` for `cop` (Include/Exclude of its badge
    /// configuration, and its `requires_gem` declarations).
    pub fn cop_relevant_file(&self, cop: &str, path: &Path) -> bool {
        self.filter_relevant_file(&self.cop_filter(cop), &os_text(path.as_os_str()))
    }

    /// [`Self::cop_relevant_file`] for a cop's [`Self::cop_filter`] and a
    /// path as text ([`path_text`]), for callers asking it of many cops.
    pub fn filter_relevant_file(&self, f: &CopFilter, file: &str) -> bool {
        f.gems_ok && f.paths().is_none_or(|p| self.paths_select(p, file))
    }

    /// Whether a cop with these Include/Exclude patterns inspects `file`.
    pub fn paths_select(&self, p: &PathPatterns, file: &str) -> bool {
        file == "(string)"
            || (self.file_name_matches_any(file, p.include.as_ref(), true)
                && !self.file_name_matches_any(file, p.exclude.as_ref(), false))
    }

    /// The path-independent parts of [`Self::cop_relevant_file`],
    /// [`Self::cop_supports_target_ruby`] and
    /// [`Self::cop_supports_target_rails`], computed once per cop: the
    /// runner asks them for every cop on every file.
    pub fn cop_filter(&self, cop: &str) -> Arc<CopFilter> {
        if let Some(f) = self
            .filters
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .get(cop)
        {
            return f.clone();
        }
        let owned;
        let cfg = match self.for_badge(cop) {
            Some(c) => c,
            None => {
                owned = self.compute_for_badge(cop);
                &owned
            }
        };
        let meta = self.cop_meta(cop);
        let f = Arc::new(CopFilter {
            gems_ok: self.target_satisfies_gem_requirements(cop),
            ruby_ok: meta.as_ref().is_none_or(|m| {
                let v = || self.target_ruby_version();
                m.min_ruby.is_none_or(|m| v() >= m) && m.max_ruby.is_none_or(|m| v() <= m)
            }),
            rails_ok: match meta.as_ref().and_then(|m| m.min_rails) {
                Some(min) => self.target_rails_version() >= min,
                None => true,
            },
            paths: self.path_patterns(
                cfg.get("Include").filter(|v| v.truthy()).cloned(),
                cfg.get("Exclude").filter(|v| v.truthy()).cloned(),
            ),
        });
        self.filters
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .entry(cop.to_string())
            .or_insert(f)
            .clone()
    }

    fn path_patterns(
        &self,
        include: Option<Value>,
        exclude: Option<Value>,
    ) -> Option<Arc<PathPatterns>> {
        if include.is_none() && exclude.is_none() {
            return None;
        }
        let mut all = self.path_patterns.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(p) = all
            .iter()
            .find(|p| p.include == include && p.exclude == exclude)
        {
            return Some(p.clone());
        }
        let p = Arc::new(PathPatterns {
            id: all.len(),
            include,
            exclude,
        });
        all.push(p.clone());
        Some(p)
    }

    fn file_name_matches_any(&self, file: &str, patterns: Option<&Value>, default: bool) -> bool {
        let Some(patterns) = patterns else {
            return default;
        };
        let patterns = patterns.to_array();
        let matches = |path: &str| {
            patterns.iter().any(|p| match p {
                Value::Str(s) if !pathutil::is_glob(s) => s == path,
                p => match_path(self.env(), p, path),
            })
        };
        let relative = self.path_relative_to_config(file);
        if matches(&relative) {
            return true;
        }
        if default && !relative.starts_with("..") {
            // Include: absolute patterns only, against the absolute path.
            let absolute = if is_absolute(file) {
                file.to_string()
            } else {
                self.env().expand(file)
            };
            patterns.iter().any(|p| {
                let s = p.to_s();
                (is_absolute(&s) || s.starts_with("..")) && match_path(self.env(), p, &absolute)
            })
        } else {
            matches(file)
        }
    }

    /// The cop class's metadata. A plugin cop registered for lazy loading is
    /// loaded (by the helper) only now, as upstream loads it when a team
    /// is built.
    fn cop_meta(&self, cop: &str) -> Option<super::registry::CopMeta> {
        let meta = self.ctx.globals().registry.meta(cop)?.clone();
        if !meta.lazy {
            return Some(meta);
        }
        let mut cache = self.ctx.lazy_meta.lock().unwrap();
        if let Some(m) = cache.get(&meta.name) {
            return m.clone();
        }
        let resolved = super::helper::call(
            &self.ctx,
            serde_json::json!({"op": "cop_meta", "names": [meta.name]}),
        )
        .ok()
        .and_then(|r| r.get("cops")?.get(0).cloned())
        .and_then(|c| serde_json::from_value::<super::registry::CopMeta>(c).ok());
        cache.insert(meta.name.clone(), resolved.clone());
        resolved
    }

    fn target_satisfies_gem_requirements(&self, cop: &str) -> bool {
        let Some(gems) = self.cop_meta(cop).and_then(|m| m.gems) else {
            return true;
        };
        let versions = self.gem_versions_in_target();
        gems.iter().all(|(name, reqs)| {
            let Some(v) = versions
                .as_ref()
                .and_then(|vs| vs.iter().find(|(n, _)| n == name))
                .and_then(|(_, v)| super::version::GemVersion::new(v))
            else {
                return false;
            };
            super::version::GemRequirement::new(reqs).is_ok_and(|r| r.satisfied_by(&v))
        })
    }

    /// Whether the cop's class supports the target Ruby version
    /// (`minimum_target_ruby_version` / `maximum_target_ruby_version`), as
    /// `Team#roundup_relevant_cops` checks.
    pub fn cop_supports_target_ruby(&self, cop: &str) -> bool {
        self.cop_filter(cop).ruby_ok
    }

    /// Whether the cop's class supports the target Rails version.
    pub fn cop_supports_target_rails(&self, cop: &str) -> bool {
        self.cop_filter(cop).rails_ok
    }

    // ---- versions ----

    pub fn target_ruby(&self) -> Result<&TargetRuby, &ConfigError> {
        self.target_ruby
            .get_or_init(|| {
                target_ruby::find(
                    &self.ctx,
                    &self.all_cops,
                    self.loaded_path.as_deref(),
                    self.base_dir_for_path_parameters(),
                )
            })
            .as_ref()
    }

    /// `Config#target_ruby_version` (the default, 2.7, when detection
    /// failed; the error itself is reported while loading).
    pub fn target_ruby_version(&self) -> f64 {
        self.target_ruby()
            .map(|t| t.version)
            .unwrap_or(target_ruby::DEFAULT_VERSION)
    }

    /// `Config#parser_engine`, normalised as `ProcessedSource` does
    /// (`default` means `parser_whitequark` below Ruby 3.3).
    pub fn parser_engine(&self) -> String {
        let raw = self
            .all_cops("ParserEngine")
            .map(Value::to_s)
            .unwrap_or_else(|| "default".into());
        if raw == "default" {
            if self.target_ruby_version() < 3.3 {
                "parser_whitequark".into()
            } else {
                "parser_prism".into()
            }
        } else {
            raw
        }
    }

    /// Whether upstream's AST has Ruby 3.4's `itblock` and `it` lvar: target
    /// Ruby 3.4 or later under a Prism engine. Parser's `Ruby34` grammar
    /// (`parser_whitequark`) has neither: there `x.each { it }` is a plain
    /// `block` with empty args and `it` is `(send nil :it)`, as before 3.4.
    /// Cheap enough to call per file: at 3.4+ `default` is a Prism engine,
    /// so only an explicit `parser_whitequark` turns it off.
    pub fn it_block(&self) -> bool {
        self.target_ruby_version() >= 3.4
            && !matches!(
                self.all_cops("ParserEngine"),
                Some(Value::Str(s) | Value::Sym(s)) if s == "parser_whitequark"
            )
    }

    /// `Config#bundler_lock_file_path`.
    pub fn bundler_lock_file_path(&self) -> Option<String> {
        bundler_lock_file_path(
            &self.ctx,
            self.loaded_path.as_deref(),
            self.base_dir_for_path_parameters(),
        )
    }

    /// `Config#gem_versions_in_target`: the lockfile's gem versions (`None`
    /// without a lockfile, empty when Bundler can't parse it).
    pub fn gem_versions_in_target(&self) -> &Option<Vec<(String, String)>> {
        self.gem_versions.get_or_init(|| {
            let path = self.bundler_lock_file_path()?;
            let specs = self.ctx.lockfile_specs(&path)?;
            Some(super::lockfile::gem_versions(&specs))
        })
    }

    /// `Config#path_sourced_gems_in_target`.
    pub fn path_sourced_gems_in_target(&self) -> &Option<Vec<String>> {
        self.path_sourced.get_or_init(|| {
            let path = self.bundler_lock_file_path()?;
            let specs = self.ctx.lockfile_specs(&path)?;
            Some(super::lockfile::path_sourced_gem_names(&specs))
        })
    }

    /// `Config#target_rails_version`.
    pub fn target_rails_version(&self) -> f64 {
        if let Some(v) = self.all_cops("TargetRailsVersion").filter(|v| v.truthy()) {
            return value_to_f(v);
        }
        self.gem_versions_in_target()
            .as_ref()
            .and_then(|vs| vs.iter().find(|(n, _)| n == "railties"))
            .and_then(|(_, v)| super::version::GemVersion::new(v))
            .and_then(|v| v.major_minor_float())
            .unwrap_or(5.0)
    }

    /// `ConfigLoader.loaded_features`, resolved as `FeatureLoader` resolves
    /// them, for the bridge worker to require.
    pub fn requires(&self) -> Vec<String> {
        self.ctx.globals().feature_targets.clone()
    }

    /// `ConfigLoader.loaded_plugins` (their names), for the bridge worker to
    /// integrate as `Plugin.integrate_plugins` does: their cops register
    /// and their defaults join `ConfigLoader.default_configuration`, which
    /// cops read through `default_cop_config`.
    pub fn plugins(&self) -> Vec<String> {
        self.ctx.globals().loaded_plugins.clone()
    }

    /// Whether any plugin or required feature is loaded so far. Both are
    /// process-wide and grow as configurations load, so this is read when
    /// it is needed rather than cached.
    pub fn extensions_loaded(&self) -> bool {
        let g = self.ctx.globals();
        !g.feature_targets.is_empty() || !g.loaded_plugins.is_empty()
    }

    /// Whether the plugin or required feature `gem` is loaded so far
    /// (process-wide, like [`Config::extensions_loaded`]).
    pub fn extension_loaded(&self, gem: &str) -> bool {
        let g = self.ctx.globals();
        g.loaded_plugins.iter().any(|p| p == gem) || g.feature_targets.iter().any(|f| f == gem)
    }

    /// The installed gem's directory, as the config loader finds it for an
    /// `inherit_gem`; `None` when the helper can't say.
    pub fn gem_dir(&self, gem: &str) -> Option<String> {
        let resp =
            super::helper::call(&self.ctx, serde_json::json!({"op": "gem_path", "gem": gem}))
                .ok()?;
        resp.get("path")
            .and_then(|p| p.as_str())
            .filter(|p| !p.is_empty())
            .map(str::to_string)
    }
}

/// `Array#|`.
pub fn union(a: &[Value], b: &[Value]) -> Vec<Value> {
    let mut out: Vec<Value> = vec![];
    for v in a.iter().chain(b) {
        if !out.contains(v) {
            out.push(v.clone());
        }
    }
    out
}

/// `to_f` on a config value.
pub fn value_to_f(v: &Value) -> f64 {
    match v {
        Value::Float(f) => *f,
        Value::Int(i) => *i as f64,
        Value::Str(s) => string_to_f(s),
        _ => 0.0,
    }
}

/// `String#to_f`.
pub fn string_to_f(s: &str) -> f64 {
    let t = s.trim_start();
    let b = t.as_bytes();
    let mut end = 0;
    if end < b.len() && (b[end] == b'-' || b[end] == b'+') {
        end += 1;
    }
    let digits_start = end;
    while end < b.len() && (b[end].is_ascii_digit() || (b[end] == b'_' && end > digits_start)) {
        end += 1;
    }
    if end < b.len() && b[end] == b'.' && end + 1 < b.len() && b[end + 1].is_ascii_digit() {
        end += 1;
        while end < b.len() && (b[end].is_ascii_digit() || b[end] == b'_') {
            end += 1;
        }
    }
    if end < b.len() && (b[end] == b'e' || b[end] == b'E') {
        let mut e = end + 1;
        if e < b.len() && (b[e] == b'-' || b[e] == b'+') {
            e += 1;
        }
        if e < b.len() && b[e].is_ascii_digit() {
            while e < b.len() && b[e].is_ascii_digit() {
                e += 1;
            }
            end = e;
        }
    }
    let cleaned: String = t[..end].chars().filter(|c| *c != '_').collect();
    cleaned.parse().unwrap_or(0.0)
}

/// `Config#base_dir_for_path_parameters` for a loaded path.
pub(crate) fn base_dir_for(ctx: &Ctx, loaded_path: Option<&str>) -> String {
    if let Some(p) = loaded_path {
        let home_dotfile = ctx.home().map(|h| pathutil::join(h, ".rubocop.yml"));
        if pathutil::basename(p).starts_with(".rubocop") && Some(p) != home_dotfile.as_deref() {
            return ctx.env.expand(&pathutil::dirname(p));
        }
    }
    ctx.env.cwd.clone()
}

pub(crate) fn bundler_lock_file_path(
    ctx: &Ctx,
    loaded_path: Option<&str>,
    base_dir: &str,
) -> Option<String> {
    loaded_path?;
    ["Gemfile.lock", "gems.locked"]
        .iter()
        .find_map(|name| ctx.find_file_upwards(name, base_dir, None))
}

/// Every distinct cop section seen in the run, so that configs which
/// share a section (most of them share most) share its allocation. The
/// spec corpus resolves thousands of configs, each with two maps of every
/// cop's section; without this they were most of a 9 GB peak.
fn intern(c: CopConfig) -> Arc<CopConfig> {
    use std::hash::{Hash as _, Hasher};
    static TABLE: OnceLock<Mutex<HashMap<u64, Vec<Arc<CopConfig>>>>> = OnceLock::new();
    let mut h = std::collections::hash_map::DefaultHasher::new();
    c.name.hash(&mut h);
    fingerprint_hash(&c.params, &mut h);
    let key = h.finish();
    let mut table = TABLE.get_or_init(Default::default).lock().unwrap();
    let bucket = table.entry(key).or_default();
    if let Some(found) = bucket
        .iter()
        .find(|e| e.name == c.name && identical_hash(&e.params, &c.params))
    {
        return found.clone();
    }
    let c = Arc::new(c);
    bucket.push(c.clone());
    c
}

/// An order-sensitive structural hash (`Value`'s own `Hash` ignores hash
/// contents, its `==` hash order).
fn fingerprint(v: &Value, h: &mut impl std::hash::Hasher) {
    use std::hash::Hash as _;
    std::mem::discriminant(v).hash(h);
    match v {
        Value::Nil => {}
        Value::Bool(b) => b.hash(h),
        Value::Int(i) => i.hash(h),
        Value::BigInt(s) => s.hash(h),
        Value::Float(f) => f.to_bits().hash(h),
        Value::Str(s) | Value::Sym(s) => s.hash(h),
        Value::Regexp(r) => {
            r.source.hash(h);
            r.options.hash(h);
        }
        Value::Array(a) => {
            a.len().hash(h);
            a.iter().for_each(|e| fingerprint(e, h));
        }
        Value::Hash(m) => fingerprint_hash(m, h),
    }
}

fn fingerprint_hash(m: &Hash, h: &mut impl std::hash::Hasher) {
    use std::hash::Hash as _;
    m.len().hash(h);
    for (k, v) in m {
        fingerprint(k, h);
        fingerprint(v, h);
    }
}

/// Exactly the same value: same variants, floats by bits, hashes in the
/// same order.
fn identical(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Float(x), Value::Float(y)) => x.to_bits() == y.to_bits(),
        (Value::Array(x), Value::Array(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| identical(p, q))
        }
        (Value::Hash(x), Value::Hash(y)) => identical_hash(x, y),
        (Value::Regexp(x), Value::Regexp(y)) => x.source == y.source && x.options == y.options,
        _ => std::mem::discriminant(a) == std::mem::discriminant(b) && a == b,
    }
}

fn identical_hash(a: &Hash, b: &Hash) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|((ka, va), (kb, vb))| identical(ka, kb) && identical(va, vb))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn to_f() {
        assert_eq!(string_to_f("3.3"), 3.3);
        assert_eq!(string_to_f("3.3.6"), 3.3);
        assert_eq!(string_to_f("abc"), 0.0);
        assert_eq!(string_to_f(" 2"), 2.0);
    }

    /// `it_block`: Ruby 3.4+ under a Prism engine; never under
    /// `parser_whitequark`, whose `Ruby34` grammar has no `itblock`.
    #[test]
    fn it_block() {
        let cases = [
            ("", false),
            ("  TargetRubyVersion: 3.3\n", false),
            ("  TargetRubyVersion: 3.4\n", true),
            ("  TargetRubyVersion: 4.0\n", true),
            (
                "  TargetRubyVersion: 3.4\n  ParserEngine: parser_prism\n",
                true,
            ),
            ("  TargetRubyVersion: 3.4\n  ParserEngine: prism\n", true),
            (
                "  TargetRubyVersion: 3.4\n  ParserEngine: parser_whitequark\n",
                false,
            ),
            (
                "  TargetRubyVersion: 3.3\n  ParserEngine: parser_prism\n",
                false,
            ),
        ];
        for (i, (all_cops, expected)) in cases.into_iter().enumerate() {
            let dir = std::env::temp_dir().join(format!(
                "rubocop-native-it-block-{}-{i}",
                std::process::id()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(
                dir.join(".rubocop.yml"),
                format!("AllCops:\n  SuggestExtensions: false\n{all_cops}"),
            )
            .unwrap();
            let mut opts = super::super::ConfigOptions::new(dir.clone());
            opts.home = None;
            opts.xdg_config_home = None;
            let store = super::super::ConfigStore::new(opts).unwrap();
            let config = store.for_dir(&dir).unwrap();
            assert_eq!(config.it_block(), expected, "{all_cops:?}");
            let _ = std::fs::remove_dir_all(&dir);
        }
    }
}
