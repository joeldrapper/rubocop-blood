//! `ConfigLoader`, `ConfigLoaderResolver`, `ConfigFinder` and `ConfigStore`.
//!
//! Upstream mutates shared Ruby objects in a few places; this port works on
//! values, reproducing the observable effects:
//!
//! - upstream quirk: `Config#add_excludes_from_higher_level` writes into
//!   `for_all_cops`, which is a throwaway `{}` when the file has no
//!   `AllCops` section, so a parent directory's `AllCops/Exclude` is only
//!   carried into a nested configuration that has its own `AllCops`.
//! - upstream quirk: `inherit_from` globs are expanded relative to the
//!   working directory, but the files found are then read relative to the
//!   configuration's directory.
//! - upstream quirk: `override_enabled_for_disabled_departments` moves the
//!   cops it disables to the front of the configuration.
//! - upstream quirk: `handle_disabled_by_default` puts `Enabled` first in
//!   every section, `AllCops` and `inherit_mode` included.
//! - upstream quirk: `Enabled: ~` in a user file removes `Enabled`
//!   altogether (`unset_nil`), which enables the cop unless
//!   `DisabledByDefault`.
//!
//! Unfinished: remote `inherit_from` (`http(s)://`) returns an
//! `Unsupported` error instead of downloading.

use super::config::{Config, base_dir_for, union};
use super::context::{Color, ConfigOptions, Ctx, Stream};
use super::error::{ConfigError, ConfigErrorKind};
use super::helper;
use super::pathutil::{self, is_absolute, is_glob, is_remote};
use super::regex;
use super::target_ruby;
use super::validator::Validation;
use super::value::{Hash, Value, hget, hkey};
use crate::rstring::{fs_path, os_text};
use serde_json::json;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

pub const DOTFILE: &str = ".rubocop.yml";

/// A `--require` or `--plugin` from the command line, in argument order.
#[derive(Clone, Debug)]
pub enum CliLoad {
    Require(String),
    Plugin(String),
}

/// `RuboCop::ConfigStore`: finds and caches one configuration per
/// directory.
pub struct ConfigStore {
    ctx: Arc<Ctx>,
    state: Mutex<StoreState>,
}

#[derive(Default)]
struct StoreState {
    options_config: Option<Arc<Config>>,
    path_cache: HashMap<String, String>,
    object_cache: HashMap<String, Arc<Config>>,
}

impl ConfigStore {
    /// A store with `ConfigStore#apply_options!` applied (`-c`,
    /// `--force-default-config`), after the command line's `--require` and
    /// `--plugin` (`cli_loads`) are loaded.
    pub fn new(opts: ConfigOptions) -> Result<ConfigStore, ConfigError> {
        Self::with_cli_loads(opts, &[])
    }

    pub fn with_cli_loads(
        opts: ConfigOptions,
        cli_loads: &[CliLoad],
    ) -> Result<ConfigStore, ConfigError> {
        let store = ConfigStore {
            ctx: Arc::new(Ctx::new(opts)),
            state: Mutex::new(StoreState::default()),
        };
        for load in cli_loads {
            let (op, feature) = match load {
                CliLoad::Require(f) => ("cli_require", f),
                CliLoad::Plugin(f) => ("cli_plugin", f),
            };
            default_configuration(&store.ctx)?;
            let resp = helper::call(&store.ctx, json!({"op": op, "feature": feature}))?;
            helper::apply_state(&store.ctx, &resp)?;
        }
        let mut st = store.state.lock().unwrap();
        if let Some(file) = store.ctx.opts.config_file.clone() {
            let mut loader = Loader { ctx: &store.ctx };
            let (hash, _) = loader.load_file(&file, true)?;
            let config = merge_with_default(&store.ctx, hash, &file, true)?;
            st.options_config = Some(Arc::new(config));
        }
        if store.ctx.opts.force_default_config {
            let defaults = default_configuration(&store.ctx)?;
            st.options_config = Some(Arc::new(apply_default_overrides(&store.ctx, &defaults)));
        }
        drop(st);
        Ok(store)
    }

    pub fn options(&self) -> &ConfigOptions {
        &self.ctx.opts
    }

    /// `ConfigStore#for_file`.
    pub fn for_file(&self, path: &Path) -> Result<Arc<Config>, ConfigError> {
        let p = os_text(path.as_os_str());
        self.for_dir_text(pathutil::dirname(&p))
    }

    /// `ConfigStore#for_pwd`.
    pub fn for_pwd(&self) -> Result<Arc<Config>, ConfigError> {
        self.for_dir_text(self.ctx.env.cwd.clone())
    }

    /// `ConfigStore#for`: a directory, or a file's directory.
    pub fn for_path(&self, file_or_dir: &Path) -> Result<Arc<Config>, ConfigError> {
        if self.resolve(file_or_dir).is_dir() {
            self.for_dir(file_or_dir)
        } else {
            self.for_file(file_or_dir)
        }
    }

    fn resolve(&self, p: &Path) -> PathBuf {
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            Path::new(&self.ctx.env.cwd).join(p)
        }
    }

    /// `ConfigStore#for_dir`.
    pub fn for_dir(&self, dir: &Path) -> Result<Arc<Config>, ConfigError> {
        self.for_dir_text(os_text(dir.as_os_str()))
    }

    /// [`Self::for_dir`] for a directory as an [`os_text`] spelling.
    fn for_dir_text(&self, dir: String) -> Result<Arc<Config>, ConfigError> {
        let mut st = self.state.lock().unwrap();
        if let Some(c) = &st.options_config {
            return Ok(c.clone());
        }
        let path = match st.path_cache.get(&dir) {
            Some(p) => p.clone(),
            None => {
                let p = find_config_path(&self.ctx, &dir);
                st.path_cache.insert(dir.clone(), p.clone());
                p
            }
        };
        if let Some(c) = st.object_cache.get(&path) {
            return Ok(c.clone());
        }
        if self.ctx.opts.debug {
            self.ctx
                .out(Stream::Stdout, Color::None, &format!("For {dir}: "));
        }
        let mut loader = Loader { ctx: &self.ctx };
        let config = Arc::new(loader.configuration_from_file(&path, self.ctx.opts.validate)?);
        st.object_cache.insert(path, config.clone());
        Ok(config)
    }

    /// `ConfigFinder.find_config_path`.
    pub fn config_path_for(&self, dir: &Path) -> String {
        find_config_path(&self.ctx, &os_text(dir.as_os_str()))
    }

    /// `ConfigFinder.project_root`.
    pub fn project_root(&self) -> Option<String> {
        self.ctx.project_root().map(str::to_string)
    }

    /// `ConfigLoader.default_configuration`, as a `Config`.
    pub fn default_config(&self) -> Result<Config, ConfigError> {
        let h = default_configuration(&self.ctx)?;
        Ok(Config::new(
            (*h).clone(),
            Some(self.ctx.default_file()),
            self.ctx.clone(),
        ))
    }

    /// `Config.new` with no arguments: the default configuration with no
    /// loaded path, so the base directory is the working directory and no
    /// `Gemfile.lock` is consulted for the target Ruby.
    pub fn bare_default_config(&self) -> Result<Config, ConfigError> {
        let h = default_configuration(&self.ctx)?;
        Ok(Config::new((*h).clone(), None, self.ctx.clone()))
    }

    /// Whether the Ruby helper was started (for tests and diagnostics).
    pub fn started_ruby(&self) -> bool {
        self.ctx.helper.lock().unwrap().is_some()
    }

    pub(crate) fn ctx(&self) -> &Arc<Ctx> {
        &self.ctx
    }

    /// A request to the running Ruby helper, for what only Ruby can answer
    /// once plugins are loaded (e.g. a plugin's `TargetFinder` patches).
    pub(crate) fn ruby_request(
        &self,
        req: serde_json::Value,
    ) -> Result<serde_json::Value, ConfigError> {
        helper::call(&self.ctx, req)
    }

    /// How many plugins and features are loaded (changes when a
    /// configuration loads more).
    pub(crate) fn loaded_extension_count(&self) -> usize {
        let g = self.ctx.globals();
        g.loaded_plugins.len() + g.loaded_features.len()
    }
}

/// `ConfigFinder.find_config_path`.
fn find_config_path(ctx: &Ctx, target_dir: &str) -> String {
    let root = ctx.project_root().map(str::to_string);
    if let Some(f) = ctx.find_file_upwards(DOTFILE, target_dir, root.as_deref()) {
        return f;
    }
    if let Some(root) = &root {
        let dotfile = pathutil::join(root, ".config/.rubocop.yml");
        if fs_path(&dotfile).exists() {
            return dotfile;
        }
        let xdg = pathutil::join(root, ".config/rubocop/config.yml");
        if fs_path(&xdg).exists() {
            return xdg;
        }
    }
    if let Some(home) = ctx.home() {
        let f = pathutil::join(home, DOTFILE);
        if fs_path(&f).exists() {
            return f;
        }
    }
    let xdg_home = ctx
        .opts
        .xdg_config_home
        .clone()
        .unwrap_or_else(|| "~/.config".into());
    let xdg_home = if xdg_home.starts_with('~') && ctx.home().is_none() {
        xdg_home
    } else {
        ctx.env.expand(&xdg_home)
    };
    let xdg = pathutil::join(&xdg_home, "rubocop/config.yml");
    if fs_path(&xdg).exists() {
        return xdg;
    }
    ctx.default_file()
}

/// `ConfigLoader.default_configuration`.
pub(crate) fn default_configuration(ctx: &Arc<Ctx>) -> Result<Arc<Hash>, ConfigError> {
    if let Some(d) = ctx.globals().default_config {
        return Ok(d);
    }
    if ctx.opts.debug {
        ctx.out(Stream::Stdout, Color::None, "Default ");
    }
    let mut loader = Loader { ctx };
    let (hash, _) = loader.load_file(&ctx.default_file(), true)?;
    let hash = Arc::new(hash);
    let mut g = ctx.globals.write().unwrap();
    if g.default_config.is_none() {
        g.default_config = Some(hash.clone());
    }
    Ok(g.default_config.clone().unwrap())
}

/// `ConfigLoader.apply_default_overrides`.
fn apply_default_overrides(ctx: &Arc<Ctx>, defaults: &Hash) -> Config {
    let mut hash = apply_preview_defaults(defaults, ctx.opts.preview == Some(true));
    if ctx.opts.enable_all_cops || ctx.opts.disable_all_cops {
        let enabled = !ctx.opts.disable_all_cops;
        for (_, params) in hash.iter_mut() {
            if let Value::Hash(p) = params {
                Arc::make_mut(p).insert(hkey("Enabled"), Value::Bool(enabled));
            }
        }
    }
    Config::new(hash, Some(ctx.default_file()), ctx.clone())
}

/// `ConfigLoaderResolver#apply_preview_defaults`.
fn apply_preview_defaults(defaults: &Hash, preview: bool) -> Hash {
    let mut out = defaults.clone();
    for (_, params) in out.iter_mut() {
        let Value::Hash(ph) = params else { continue };
        if !matches!(hget(ph, "Preview"), Some(Value::Hash(_))) {
            continue;
        }
        let p = Arc::make_mut(ph);
        let Some(Value::Hash(preview_params)) = p.shift_remove(&hkey("Preview")) else {
            continue;
        };
        if preview {
            for (k, v) in Arc::unwrap_or_clone(preview_params) {
                p.insert(k, v);
            }
        }
    }
    out
}

/// `ConfigLoaderResolver#preview?`.
fn preview_of(ctx: &Ctx, hash: &Hash) -> bool {
    if let Some(p) = ctx.opts.preview {
        return p;
    }
    hget(hash, "AllCops").and_then(|a| a.get("Preview")) == Some(&Value::Bool(true))
}

/// `ConfigLoaderResolver#with_preview_exclude_merge`.
fn with_preview_exclude_merge(mode: Value, preview: bool) -> Value {
    if !preview {
        return mode;
    }
    let includes = |key: &str| {
        mode.get(key)
            .map(|v| v.to_array().iter().any(|x| *x == Value::str("Exclude")))
            .unwrap_or(false)
    };
    if includes("override") || includes("merge") {
        return mode;
    }
    let mut m = match &mode {
        Value::Hash(h) => (**h).clone(),
        _ => Hash::new(),
    };
    let mut merge = mode.get("merge").map(Value::to_array).unwrap_or_default();
    merge.push(Value::str("Exclude"));
    m.insert(hkey("merge"), Value::array(merge));
    Value::hash(m)
}

#[derive(Default, Clone)]
struct MergeOpts {
    inherit_mode: Value,
    unset_nil: bool,
    debug: Option<DebugInfo>,
}

#[derive(Clone)]
struct DebugInfo {
    cop_name: String,
    file: String,
    inherited_file: Option<String>,
}

/// `mode['merge']&.include?(key)` / `mode['override']&.include?(key)`.
fn mode_includes(mode: Option<&Value>, which: &str, key: &Value) -> bool {
    match mode.and_then(|m| m.get(which)) {
        Some(Value::Array(a)) => a.iter().any(|v| v.ruby_eq(key)),
        Some(Value::Str(s)) => key.as_str().is_some_and(|k| s.contains(k)),
        _ => false,
    }
}

fn should_union(derived: &Hash, base: &Hash, root_mode: &Value, key: &Value) -> bool {
    if !(base.get(key).is_some_and(Value::is_array)
        || derived.get(key).is_some_and(Value::is_array))
    {
        return false;
    }
    let derived_mode = hget(derived, "inherit_mode");
    if mode_includes(derived_mode, "override", key) {
        return false;
    }
    if mode_includes(derived_mode, "merge", key) {
        return true;
    }
    let base_mode = hget(base, "inherit_mode");
    if mode_includes(base_mode, "override", key) {
        return false;
    }
    if mode_includes(base_mode, "merge", key) {
        return true;
    }
    mode_includes(Some(root_mode), "merge", key)
}

/// `ConfigLoaderResolver#merge`.
fn merge(ctx: &Ctx, base: &Hash, derived: &Hash, opts: &MergeOpts) -> Hash {
    let mut result = base.clone();
    for (k, v) in derived {
        result.insert(k.clone(), v.clone());
    }
    for key in base.keys() {
        let Some(dv) = derived.get(key) else { continue };
        let bv = &base[key];
        if opts.unset_nil && dv.is_nil() {
            result.shift_remove(key);
        } else if let (Value::Hash(bh), Value::Hash(dh)) = (bv, dv) {
            result.insert(key.clone(), Value::hash(merge(ctx, bh, dh, opts)));
        } else if should_union(derived, base, &opts.inherit_mode, key) {
            result.insert(
                key.clone(),
                Value::array(union(&bv.to_array(), &dv.to_array())),
            );
        } else if let Some(d) = &opts.debug {
            warn_on_duplicate_setting(ctx, base, derived, key, d, &opts.inherit_mode);
        }
    }
    result
}

fn warn_on_duplicate_setting(
    ctx: &Ctx,
    base: &Hash,
    derived: &Hash,
    key: &Value,
    d: &DebugInfo,
    mode: &Value,
) {
    let Some(inherited) = &d.inherited_file else {
        return;
    };
    if inherited.starts_with("..") || base.get(key) == derived.get(key) || is_remote(inherited) {
        return;
    }
    // `Gem.path.none? { |dir| inherited_file.start_with?(dir) }`: files
    // inherited from gems are absolute paths into the gem directory.
    if is_absolute(inherited) && inherited.contains("/gems/") {
        return;
    }
    let m = mode.get("merge").or_else(|| mode.get("override"));
    if base.get(key).is_some_and(Value::is_array)
        && let Some(m) = m
        && m.to_array().iter().any(|v| v == key)
    {
        return;
    }
    ctx.puts(&format!(
        "{}: {}:{} overrides the same parameter in {}",
        ctx.env.smart_path(&d.file),
        d.cop_name,
        key.to_s(),
        inherited
    ));
}

fn disabled(hash: &Hash, department: &str) -> bool {
    matches!(hget(hash, department), Some(Value::Hash(h)) if hget(h, "Enabled") == Some(&Value::Bool(false)))
}

/// `ConfigLoaderResolver#override_department_setting_for_cops`.
fn override_department_setting_for_cops(base: &Hash, derived: &mut Hash) {
    let keys: Vec<Value> = derived.keys().cloned().collect();
    for key in keys {
        let Some(k) = key.as_str() else { continue };
        let Some(slash) = k.rfind('/') else { continue };
        let department = &k[..slash];
        if !(disabled(derived, department) || disabled(base, department)) {
            continue;
        }
        if let Some(Value::Hash(h)) = derived.get_mut(&key)
            && hget(h, "Enabled").is_some_and(Value::truthy)
        {
            Arc::make_mut(h).insert(hkey("Enabled"), Value::str("override_department"));
        }
    }
}

/// `ConfigLoaderResolver#override_enabled_for_disabled_departments`.
fn override_enabled_for_disabled_departments(ctx: &Ctx, base: &Hash, derived: &mut Hash) {
    let mut cops_to_disable: Vec<Value> = vec![];
    for key in derived.keys() {
        let Some(k) = key.as_str() else { continue };
        if !disabled(derived, k) {
            continue;
        }
        let Ok(re) = regex::compile(&format!("^{k}/"), 0) else {
            continue;
        };
        cops_to_disable.extend(
            base.keys()
                .filter(|bk| bk.as_str().is_some_and(|s| re.find(s).is_some()))
                .cloned(),
        );
    }
    for cop in cops_to_disable {
        let enabled_true =
            base.get(&cop).and_then(|c| c.get("Enabled")) == Some(&Value::Bool(true));
        if !enabled_true {
            continue;
        }
        let mut first = Hash::new();
        let mut disabled = Hash::new();
        disabled.insert(hkey("Enabled"), Value::Bool(false));
        first.insert(cop.clone(), Value::hash(disabled));
        *derived = merge(ctx, &first, derived, &MergeOpts::default());
    }
}

/// `ConfigLoaderResolver#merge_with_default`.
fn merge_with_default(
    ctx: &Arc<Ctx>,
    config: Hash,
    config_file: &str,
    unset_nil: bool,
) -> Result<Config, ConfigError> {
    let defaults = default_configuration(ctx)?;
    let preview = preview_of(ctx, &config);
    let (disabled_by_default, enabled_by_default) =
        if ctx.opts.disable_all_cops || ctx.opts.enable_all_cops {
            (ctx.opts.disable_all_cops, ctx.opts.enable_all_cops)
        } else {
            let ac = hget(&config, "AllCops");
            (
                ac.and_then(|a| a.get("DisabledByDefault"))
                    .is_some_and(Value::truthy),
                ac.and_then(|a| a.get("EnabledByDefault"))
                    .is_some_and(Value::truthy),
            )
        };
    let all_enabled = (disabled_by_default || enabled_by_default).then_some(!disabled_by_default);
    let (base_defaults, variant) = default_variant(ctx, &defaults, preview, all_enabled);
    let mut default_configuration = (*variant).clone();
    let mut config = config;
    if disabled_by_default {
        config = handle_disabled_by_default(&config, &mut default_configuration, &base_defaults)?;
    }
    override_enabled_for_disabled_departments(ctx, &default_configuration, &mut config);
    let inherit_mode = with_preview_exclude_merge(
        hget(&config, "inherit_mode")
            .filter(|v| v.truthy())
            .cloned()
            .unwrap_or_else(|| Value::hash(Hash::new())),
        preview,
    );
    let opts = MergeOpts {
        inherit_mode,
        unset_nil,
        debug: None,
    };
    let merged = merge(ctx, &default_configuration, &config, &opts);
    Ok(Config::new(
        merged,
        Some(config_file.to_string()),
        ctx.clone(),
    ))
}

/// The defaults a configuration merges onto (`base_defaults` and, with
/// every cop's `Enabled` set by `DisabledByDefault`/`EnabledByDefault`,
/// `default_configuration`), shared by every configuration that asks for
/// the same.
fn default_variant(
    ctx: &Arc<Ctx>,
    defaults: &Arc<Hash>,
    preview: bool,
    all_enabled: Option<bool>,
) -> (Arc<Hash>, Arc<Hash>) {
    let find = |vs: &[super::context::DefaultVariant]| {
        vs.iter()
            .find(|v| {
                Arc::ptr_eq(&v.defaults, defaults)
                    && v.preview == preview
                    && v.all_enabled == all_enabled
            })
            .map(|v| (v.base.clone(), v.variant.clone()))
    };
    if let Some(found) = find(&ctx.globals.read().unwrap().default_variants) {
        return found;
    }
    let base = Arc::new(apply_preview_defaults(defaults, preview));
    let variant = match all_enabled {
        None => base.clone(),
        Some(enabled) => {
            let mut h = (*base).clone();
            for (_, params) in h.iter_mut() {
                if let Value::Hash(p) = params {
                    Arc::make_mut(p).insert(hkey("Enabled"), Value::Bool(enabled));
                }
            }
            Arc::new(h)
        }
    };
    let mut g = ctx.globals.write().unwrap();
    if let Some(found) = find(&g.default_variants) {
        return found;
    }
    g.default_variants.push(super::context::DefaultVariant {
        defaults: defaults.clone(),
        preview,
        all_enabled,
        base: base.clone(),
        variant: variant.clone(),
    });
    (base, variant)
}

/// `ConfigLoaderResolver#handle_disabled_by_default`.
fn handle_disabled_by_default(
    config: &Hash,
    new_defaults: &mut Hash,
    base_defaults: &Hash,
) -> Result<Hash, ConfigError> {
    for (dept, params) in config {
        let Some(d) = dept.as_str() else { continue };
        if d.contains('/') {
            continue;
        }
        if !params.get("Enabled").is_some_and(Value::truthy) {
            continue;
        }
        let prefix = format!("{d}/");
        for (cop, p) in new_defaults.iter_mut() {
            if !cop.as_str().is_some_and(|c| c.starts_with(&prefix)) {
                continue;
            }
            let original = base_defaults
                .get(cop)
                .and_then(|b| b.get("Enabled"))
                .cloned()
                .unwrap_or(Value::Nil);
            if let Value::Hash(p) = p {
                Arc::make_mut(p).insert(hkey("Enabled"), original);
            }
        }
    }
    let mut out = Hash::new();
    for (k, v) in config {
        let Value::Hash(params) = v else {
            return Err(ConfigError::other(
                "TypeError",
                format!("no implicit conversion of {} into Hash", ruby_class(v)),
            ));
        };
        let mut h = Hash::new();
        h.insert(hkey("Enabled"), Value::Bool(true));
        for (pk, pv) in params.iter() {
            h.insert(pk.clone(), pv.clone());
        }
        out.insert(k.clone(), Value::hash(h));
    }
    Ok(out)
}

fn ruby_class(v: &Value) -> &'static str {
    match v {
        Value::Nil => "nil",
        Value::Bool(true) => "true",
        Value::Bool(false) => "false",
        Value::Int(_) | Value::BigInt(_) => "Integer",
        Value::Float(_) => "Float",
        Value::Str(_) => "String",
        Value::Sym(_) => "Symbol",
        Value::Regexp(_) => "Regexp",
        Value::Array(_) => "Array",
        Value::Hash(_) => "Hash",
    }
}

fn ruby_class_name(v: &Value) -> &'static str {
    match v {
        Value::Nil => "NilClass",
        Value::Bool(true) => "TrueClass",
        Value::Bool(false) => "FalseClass",
        other => ruby_class(other),
    }
}

/// Plain JSON for values handed to the helper (plugin specs).
fn to_plain_json(v: &Value) -> serde_json::Value {
    match v {
        Value::Nil => serde_json::Value::Null,
        Value::Bool(b) => json!(b),
        Value::Int(i) => json!(i),
        Value::BigInt(s) => {
            serde_json::from_str(s).unwrap_or_else(|_| serde_json::Value::String(s.clone()))
        }
        Value::Float(f) => json!(f),
        Value::Str(s) | Value::Sym(s) => json!(s),
        Value::Regexp(r) => json!(r.source),
        Value::Array(a) => serde_json::Value::Array(a.iter().map(to_plain_json).collect()),
        Value::Hash(h) => {
            let mut m = serde_json::Map::new();
            for (k, v) in h.iter() {
                m.insert(k.to_s(), to_plain_json(v));
            }
            serde_json::Value::Object(m)
        }
    }
}

struct Loader<'a> {
    ctx: &'a Arc<Ctx>,
}

impl Loader<'_> {
    /// `ConfigLoader.configuration_from_file`.
    fn configuration_from_file(
        &mut self,
        config_file: &str,
        check: bool,
    ) -> Result<Config, ConfigError> {
        let ctx = self.ctx;
        if config_file == ctx.default_file() {
            let defaults = default_configuration(ctx)?;
            return Ok(apply_default_overrides(ctx, &defaults));
        }
        let (mut hash, path) = self.load_file(config_file, check)?;
        if check {
            let base = base_dir_for(ctx, Some(&path));
            let all_cops = hget(&hash, "AllCops")
                .and_then(Value::as_hash)
                .cloned()
                .unwrap_or_default();
            let tr = target_ruby::find(ctx, &all_cops, Some(&path), &base)?;
            if let Some(msg) = tr.unsupported_message() {
                return Err(ConfigError::validation(msg));
            }
        }
        if ctx.opts.ignore_parent_exclusion {
            if ctx.opts.debug {
                ctx.out(
                    Stream::Stdout,
                    Color::None,
                    "Ignoring AllCops/Exclude from parent folders",
                );
            }
        } else {
            self.add_excludes_from_files(&mut hash, config_file)?;
        }
        merge_with_default(ctx, hash, config_file, true)
    }

    /// `ConfigLoader.add_excludes_from_files` and
    /// `Config#add_excludes_from_higher_level`.
    fn add_excludes_from_files(
        &mut self,
        hash: &mut Hash,
        config_file: &str,
    ) -> Result<(), ConfigError> {
        let ctx = self.ctx;
        let root = ctx.project_root().map(str::to_string);
        let Some(exclusion_file) =
            ctx.find_last_file_upwards(DOTFILE, config_file, root.as_deref())
        else {
            return Ok(());
        };
        if ctx.env.relative_to_pwd(&exclusion_file) == ctx.env.relative_to_pwd(config_file) {
            return Ok(());
        }
        if ctx.opts.debug {
            ctx.out(Stream::Stdout, Color::None, "AllCops/Exclude ");
        }
        let (highest, highest_path) = self.load_file(&exclusion_file, true)?;
        let Some(hi_excludes) = hget(&highest, "AllCops")
            .and_then(|a| a.get("Exclude"))
            .filter(|v| v.truthy())
        else {
            return Ok(());
        };
        let hi_excludes = hi_excludes.to_array();
        // Upstream quirk: without an `AllCops` section the excludes land in
        // a temporary hash and are lost.
        let Some(Value::Hash(all_cops)) = hash.get_mut(&hkey("AllCops")) else {
            return Ok(());
        };
        let excludes = Arc::make_mut(all_cops)
            .entry(hkey("Exclude"))
            .or_insert(Value::Nil);
        if !excludes.truthy() {
            *excludes = Value::array(vec![]);
        }
        let Value::Array(excludes) = excludes else {
            return Ok(());
        };
        for path in hi_excludes {
            let path = match &path {
                Value::Str(s) if !is_absolute(s) => {
                    Value::Str(pathutil::join(&pathutil::dirname(&highest_path), s))
                }
                other => other.clone(),
            };
            if !excludes.iter().any(|e| e.ruby_eq(&path)) {
                Arc::make_mut(excludes).push(path);
            }
        }
        Ok(())
    }

    /// `ConfigLoader.load_file`: the file's hash with plugins, requires and
    /// inheritance resolved, validated when `check`. Returns the hash and
    /// the expanded path.
    fn load_file(&mut self, file: &str, check: bool) -> Result<(Hash, String), ConfigError> {
        let ctx = self.ctx;
        let path = ctx.env.expand(file);
        let mut hash = self.load_yaml_configuration(&path)?;
        let plugins = hash.shift_remove(&hkey("plugins"));
        self.resolve_plugins(&hash, &path, plugins)?;
        let features = self.resolve_requires(&path, &mut hash)?;
        {
            let mut g = ctx.globals.write().unwrap();
            let config_dir = pathutil::dirname(&path);
            for f in features {
                let s = f.to_s();
                let target = if s.starts_with('.') {
                    pathutil::join(&config_dir, &s)
                } else {
                    s.clone()
                };
                if !g.feature_targets.contains(&target) {
                    g.feature_targets.push(target);
                }
                if !g.loaded_features.contains(&s) {
                    g.loaded_features.push(s);
                }
            }
        }
        self.resolve_inheritance_from_gems(&mut hash)?;
        self.resolve_inheritance(&path, &mut hash, file)?;
        hash.shift_remove(&hkey("inherit_from"));
        self.add_missing_namespaces(&path, &mut hash)?;
        if check {
            self.check(&mut hash, &path)?;
        }
        Ok((hash, path))
    }

    fn target_ruby_version_of(&self, hash: &Hash, path: &str) -> f64 {
        let all_cops = hget(hash, "AllCops")
            .and_then(Value::as_hash)
            .cloned()
            .unwrap_or_default();
        let base = base_dir_for(self.ctx, Some(path));
        target_ruby::find(self.ctx, &all_cops, Some(path), &base)
            .map(|t| t.version)
            .unwrap_or(target_ruby::DEFAULT_VERSION)
    }

    /// `Config.create(hash, path, check: true)`: deprecation check,
    /// validation, absolute excludes.
    fn check(&mut self, hash: &mut Hash, path: &str) -> Result<(), ConfigError> {
        let ctx = self.ctx;
        if let Some(Value::Hash(all_cops)) = hash.get_mut(&hkey("AllCops")) {
            let all_cops = Arc::make_mut(all_cops);
            for key in ["Exclude", "Include"] {
                let plural = format!("{key}s");
                if let Some(v) = all_cops.get(&hkey(&plural)).cloned()
                    && v.truthy()
                {
                    all_cops.insert(hkey(key), v);
                    all_cops.shift_remove(&hkey(&plural));
                    ctx.warn(
                        Color::None,
                        &format!("{path} - AllCops/{plural} was renamed to AllCops/{key}"),
                    );
                }
            }
        }
        {
            let snapshot = hash.clone();
            let trv = std::cell::OnceCell::new();
            let tr = || *trv.get_or_init(|| self.target_ruby_version_of(&snapshot, path));
            let v = Validation {
                ctx,
                hash: &snapshot,
                loaded_path: path,
                target_ruby_version: &tr,
            };
            v.validate()?;
        }
        make_excludes_absolute(ctx, hash, path)
    }

    /// `ConfigLoader.load_yaml_configuration`.
    fn load_yaml_configuration(&mut self, path: &str) -> Result<Hash, ConfigError> {
        let ctx = self.ctx;
        let contents = if path == ctx.default_file() {
            include_str!("../../vendor/rubocop/default.yml").to_string()
        } else {
            match std::fs::read(fs_path(path)) {
                Ok(b) => String::from_utf8_lossy(&b).into_owned(),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    return Err(ConfigError::not_found(format!(
                        "Configuration file not found: {path}"
                    )));
                }
                Err(e) => {
                    return Err(ConfigError::other(
                        "SystemCallError",
                        format!("{e} @ rb_sysopen - {path}"),
                    ));
                }
            }
        };
        let yaml_code = if contents.contains("<%") {
            let mut req = json!({"op": "erb", "path": path, "text": contents});
            // A spelled path (raw bytes) goes as the bytes of the file found too,
            // for `Dir.chdir`.
            let bytes = crate::rstring::fs_bytes(path);
            if bytes != path.as_bytes() {
                req["path_bytes"] = json!(bytes);
            }
            let resp = helper::call(ctx, req)?;
            resp.get("text")
                .and_then(|t| t.as_str())
                .unwrap_or("")
                .to_string()
        } else {
            contents
        };
        let (value, dups) = super::yaml::load(&yaml_code).map_err(|e| ConfigError {
            kind: ConfigErrorKind::Yaml,
            message: e.message(path),
        })?;
        let smart = ctx.env.smart_path(path);
        for (value, line1, line2) in dups {
            ctx.warn(
                Color::Yellow,
                &format!("{smart}:{line1}: `{value}` is concealed by line {line2}"),
            );
        }
        if ctx.opts.debug {
            ctx.puts(&format!("configuration from {path}"));
        }
        match value {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(Hash::new()),
            Some(Value::Hash(h)) => Ok(Arc::unwrap_or_clone(h)),
            Some(_) => Err(ConfigError::validation(format!(
                "Malformed configuration in {path}"
            ))),
        }
    }

    /// `ConfigLoaderResolver#resolve_plugins`.
    fn resolve_plugins(
        &mut self,
        hash: &Hash,
        path: &str,
        plugins: Option<Value>,
    ) -> Result<(), ConfigError> {
        let ctx = self.ctx;
        let loaded = ctx.globals().loaded_plugins;
        let plugins: Vec<Value> = plugins
            .map(|p| p.to_array())
            .unwrap_or_default()
            .into_iter()
            .filter(|p| !p.as_str().is_some_and(|s| loaded.iter().any(|l| l == s)))
            .collect();
        if plugins.is_empty() {
            return Ok(());
        }
        default_configuration(ctx)?;
        let trv = self.target_ruby_version_of(hash, path);
        let resp = helper::call(
            ctx,
            json!({
                "op": "plugins",
                "plugins": plugins.iter().map(to_plain_json).collect::<Vec<_>>(),
                "target_ruby_version": trv,
            }),
        )?;
        helper::apply_state(ctx, &resp)
    }

    /// `ConfigLoaderResolver#resolve_requires`.
    fn resolve_requires(&mut self, path: &str, hash: &mut Hash) -> Result<Vec<Value>, ConfigError> {
        let ctx = self.ctx;
        let features = hash
            .shift_remove(&hkey("require"))
            .map(|v| v.to_array())
            .unwrap_or_default();
        let config_dir = pathutil::dirname(path);
        for feature in &features {
            default_configuration(ctx)?;
            let trv = self.target_ruby_version_of(hash, path);
            let resp = helper::call(
                ctx,
                json!({
                    "op": "require",
                    "feature": feature.to_s(),
                    "config_dir": config_dir,
                    "path": path,
                    "target_ruby_version": trv,
                }),
            )?;
            helper::apply_state(ctx, &resp)?;
        }
        Ok(features)
    }

    /// `ConfigLoaderResolver#resolve_inheritance_from_gems`.
    fn resolve_inheritance_from_gems(&mut self, hash: &mut Hash) -> Result<(), ConfigError> {
        let Some(gems) = hash.shift_remove(&hkey("inherit_gem")) else {
            return Ok(());
        };
        let gems = match gems {
            Value::Nil => return Ok(()),
            Value::Hash(h) => h,
            other => {
                return Err(ConfigError::other(
                    "NoMethodError",
                    format!("undefined method `each_pair' for {}", other.inspect()),
                ));
            }
        };
        for (gem, config_path) in gems.iter() {
            let gem = gem.to_s();
            if gem == "rubocop" {
                return Err(ConfigError::other(
                    "ArgumentError",
                    "can't inherit configuration from the rubocop gem",
                ));
            }
            let mut inherit = hash
                .get(&hkey("inherit_from"))
                .map(Value::to_array)
                .unwrap_or_default();
            // Upstream locates the gem once per path (`gem_config_path`), and
            // Bundler may print each time, so no caching here.
            for p in config_path.to_array().iter().rev() {
                let gem_dir = self.gem_path(&gem)?;
                inherit.insert(0, Value::Str(pathutil::join(&gem_dir, &p.to_s())));
            }
            hash.insert(hkey("inherit_from"), Value::array(inherit));
        }
        Ok(())
    }

    fn gem_path(&mut self, gem: &str) -> Result<String, ConfigError> {
        let resp = helper::call(self.ctx, json!({"op": "gem_path", "gem": gem}))?;
        Ok(resp
            .get("path")
            .and_then(|p| p.as_str())
            .unwrap_or("")
            .to_string())
    }

    /// `ConfigLoaderResolver#resolve_inheritance`.
    fn resolve_inheritance(
        &mut self,
        path: &str,
        hash: &mut Hash,
        file: &str,
    ) -> Result<(), ConfigError> {
        let ctx = self.ctx;
        let inherited_files: Vec<Value> = hash
            .get(&hkey("inherit_from"))
            .map(Value::to_array)
            .unwrap_or_default();
        // base_configs
        let mut froms: Vec<String> = vec![];
        for f in inherited_files.iter().filter(|f| !f.is_nil()) {
            let f = f.to_s();
            if is_glob(&f) {
                froms.extend(super::fnmatch::glob_from(&ctx.env.cwd, &f, 0));
            } else {
                froms.push(f);
            }
        }
        let mut base_configs: Vec<(Hash, String)> = vec![];
        for f in &froms {
            let target = if is_remote(f) {
                return Err(ConfigError {
                    kind: ConfigErrorKind::Unsupported,
                    message: format!("remote inherit_from is not supported yet: {f}"),
                });
            } else if is_absolute(f) {
                if ctx.opts.debug {
                    ctx.out(Stream::Stdout, Color::None, "Inheriting ");
                }
                f.clone()
            } else {
                if ctx.opts.debug {
                    ctx.out(Stream::Stdout, Color::None, "Inheriting ");
                }
                ctx.env.expand_from(f, Some(&pathutil::dirname(path)))
            };
            base_configs.push(self.load_file(&target, true)?);
        }
        let preview = {
            let mut all_cops = None;
            for h in std::iter::once(&*hash).chain(base_configs.iter().rev().map(|(h, _)| h)) {
                if let Some(Value::Hash(ac)) = hget(h, "AllCops")
                    && ac.contains_key(&hkey("Preview"))
                {
                    all_cops = Some(ac.clone());
                    break;
                }
            }
            match ctx.opts.preview {
                Some(p) => p,
                None => {
                    all_cops.and_then(|a| hget(&a, "Preview").cloned()) == Some(Value::Bool(true))
                }
            }
        };
        for (index, (base_config, base_path)) in base_configs.iter().enumerate().rev() {
            let mut base_config = base_config.clone();
            override_department_setting_for_cops(&base_config, hash);
            override_enabled_for_disabled_departments(ctx, &base_config, hash);
            let _ = &mut base_config;
            for (k, v) in &base_config {
                let Value::Hash(vh) = v else { continue };
                let only_base_has_include = vh.contains_key(&hkey("Include"))
                    && !hash
                        .get(k)
                        .and_then(|d| d.get("Include"))
                        .is_some_and(Value::truthy);
                let mut v = v.clone();
                if let Some(Value::Hash(dh)) = hash.get(k) {
                    let opts = MergeOpts {
                        inherit_mode: self.determine_inherit_mode(hash, k, preview),
                        unset_nil: false,
                        debug: ctx.opts.debug.then(|| DebugInfo {
                            cop_name: k.to_s(),
                            file: file.to_string(),
                            inherited_file: inherited_files.get(index).map(Value::to_s),
                        }),
                    };
                    v = Value::hash(merge(ctx, vh, dh, &opts));
                } else if let Some(other) = hash.get(k) {
                    // `Hash#merge` with a non-hash argument.
                    return Err(ConfigError::other(
                        "TypeError",
                        format!("no implicit conversion of {} into Hash", ruby_class(other)),
                    ));
                }
                hash.insert(k.clone(), v.clone());
                if only_base_has_include {
                    fix_include_paths(ctx, base_path, hash, path, k, &v)?;
                }
            }
        }
        Ok(())
    }

    fn determine_inherit_mode(&self, hash: &Hash, key: &Value, preview: bool) -> Value {
        let local = match hash.get(key) {
            Some(Value::Hash(c)) => hget(c, "inherit_mode").filter(|v| v.truthy()).cloned(),
            _ => None,
        };
        let mode = local
            .or_else(|| hget(hash, "inherit_mode").filter(|v| v.truthy()).cloned())
            .unwrap_or_else(|| Value::hash(Hash::new()));
        with_preview_exclude_merge(mode, preview)
    }

    /// `ConfigLoader.add_missing_namespaces`.
    fn add_missing_namespaces(&mut self, path: &str, hash: &mut Hash) -> Result<(), ConfigError> {
        let ctx = self.ctx;
        let g = ctx.globals();
        let keys: Vec<Value> = hash.keys().cloned().collect();
        for key in keys {
            let k = key.to_s();
            if g.obsoletion.deprecated_cop_name(&k) {
                continue;
            }
            let mut warnings: Vec<(String, String)> = vec![];
            let mut w = |p: &str, m: String| warnings.push((p.to_string(), m));
            let q = g
                .registry
                .qualified_cop_name(&k, path, Some(&mut w), true)
                .map_err(|e| ConfigError {
                    kind: ConfigErrorKind::AmbiguousCopName,
                    message: e.0,
                })?;
            for (p, m) in warnings {
                ctx.warn(
                    Color::None,
                    &format!("{}: Warning: {m}", ctx.env.smart_path(&p)),
                );
            }
            if q == k {
                continue;
            }
            if let Some(v) = hash.shift_remove(&key) {
                hash.shift_remove(&hkey(&q));
                hash.insert(hkey(&q), v);
            }
        }
        Ok(())
    }
}

/// `ConfigLoaderResolver#fix_include_paths`.
fn fix_include_paths(
    ctx: &Ctx,
    base_path: &str,
    hash: &mut Hash,
    path: &str,
    key: &Value,
    value: &Value,
) -> Result<(), ConfigError> {
    if !pathutil::basename(base_path).starts_with(".rubocop") {
        return Ok(());
    }
    let base_dir = pathutil::dirname(base_path);
    let derived_dir = pathutil::dirname(path);
    let mut fixed = vec![];
    for include in value
        .get("Include")
        .map(Value::to_array)
        .unwrap_or_default()
    {
        let Value::Str(s) = &include else {
            return Err(ConfigError::other(
                "TypeError",
                format!(
                    "no implicit conversion of {} into String",
                    ruby_class(&include)
                ),
            ));
        };
        fixed.push(Value::Str(
            ctx.env
                .relative_path(&pathutil::join(&base_dir, s), &derived_dir),
        ));
    }
    if let Some(Value::Hash(h)) = hash.get_mut(key) {
        Arc::make_mut(h).insert(hkey("Include"), Value::array(fixed));
    }
    Ok(())
}

/// `Config#make_excludes_absolute`.
fn make_excludes_absolute(ctx: &Ctx, hash: &mut Hash, path: &str) -> Result<(), ConfigError> {
    let base = base_dir_for(ctx, Some(path));
    for (_, v) in hash.iter_mut() {
        let section = match v {
            Value::Nil => continue,
            Value::Hash(h) => Arc::make_mut(h),
            Value::Array(_) => {
                return Err(ConfigError::other(
                    "TypeError",
                    "no implicit conversion of String into Integer",
                ));
            }
            other => {
                return Err(ConfigError::other(
                    "TypeError",
                    format!("{} does not have #dig method", ruby_class_name(other)),
                ));
            }
        };
        match section.get_mut(&hkey("Exclude")) {
            None | Some(Value::Nil) => {}
            Some(Value::Array(items)) => {
                for item in Arc::make_mut(items).iter_mut() {
                    if let Value::Str(s) = item
                        && !is_absolute(s)
                    {
                        *s = ctx.env.expand(&pathutil::join(&base, s));
                    }
                }
            }
            Some(other) => {
                return Err(ConfigError::other(
                    "NoMethodError",
                    format!("undefined method `map!' for {}", other.inspect()),
                ));
            }
        }
    }
    Ok(())
}
