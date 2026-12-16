//! State shared by a `ConfigStore` and every `Config` it resolves: options,
//! the process environment, and RuboCop's global state (the default
//! configuration, the cop registry, obsoletion rules, loaded plugins and
//! features), which plugins and required features can change mid-run.

use super::helper::Helper;
use super::obsoletion::Obsoletion;
use super::pathutil::Env;
use super::registry::Registry;
use super::value::Hash;
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

/// Where text upstream would print goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stream {
    Stdout,
    Stderr,
}

/// The color upstream gives the text with Rainbow (shown only when color is
/// enabled).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Color {
    None,
    Yellow,
    Red,
}

/// Receives everything configuration loading prints (warnings, debug
/// output), in order. Text includes the trailing newline Ruby's `warn` or
/// `puts` would add.
pub type OutputSink = Arc<dyn Fn(Stream, Color, &str) + Send + Sync>;

/// How to run `ruby/config_helper.rb`.
#[derive(Clone, Debug)]
pub struct RubyCommand {
    pub ruby: String,
    pub script: PathBuf,
}

impl Default for RubyCommand {
    fn default() -> RubyCommand {
        let script = std::env::var_os("RUBOCOP_NATIVE_CONFIG_HELPER")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                PathBuf::from(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/ruby/config_helper.rb"
                ))
            });
        RubyCommand {
            ruby: std::env::var("RUBOCOP_NATIVE_RUBY").unwrap_or_else(|_| "ruby".into()),
            script,
        }
    }
}

/// The options that affect configuration loading (`ConfigLoader`'s
/// accessors, `ConfigStore#apply_options!`) and the environment.
#[derive(Clone)]
pub struct ConfigOptions {
    /// `Dir.pwd`, which upstream caches for the run (`PathUtil.pwd`).
    pub cwd: PathBuf,
    /// `$HOME` (`None` when unset).
    pub home: Option<PathBuf>,
    /// `$XDG_CONFIG_HOME`.
    pub xdg_config_home: Option<String>,
    /// `$RUBOCOP_TARGET_RUBY_VERSION`.
    pub target_ruby_version_env: Option<String>,
    /// `-c FILE`, as given.
    pub config_file: Option<String>,
    pub force_default_config: bool,
    pub debug: bool,
    pub ignore_parent_exclusion: bool,
    pub ignore_unrecognized_cops: bool,
    pub disable_pending_cops: bool,
    pub enable_pending_cops: bool,
    /// `--enable-all-cops`.
    pub enable_all_cops: bool,
    /// `--disable-all-cops`.
    pub disable_all_cops: bool,
    /// `--preview` / `--no-preview`.
    pub preview: Option<bool>,
    /// `ConfigStore#unvalidated`.
    pub validate: bool,
    /// `FileFinder.root_level`: upward searches stop here (tests only).
    pub root_level: Option<String>,
    /// The directory standing in for RuboCop's gem root (`RUBOCOP_HOME`):
    /// `config/default.yml` under it is the default configuration's path.
    pub rubocop_home: String,
    pub ruby: RubyCommand,
    pub output: Option<OutputSink>,
}

impl ConfigOptions {
    /// Options for a plain run in `cwd`, reading `HOME`, `XDG_CONFIG_HOME`
    /// and `RUBOCOP_TARGET_RUBY_VERSION` from the process environment.
    pub fn new(cwd: PathBuf) -> ConfigOptions {
        ConfigOptions {
            cwd,
            home: std::env::var_os("HOME").map(PathBuf::from),
            xdg_config_home: std::env::var("XDG_CONFIG_HOME").ok(),
            target_ruby_version_env: std::env::var("RUBOCOP_TARGET_RUBY_VERSION").ok(),
            config_file: None,
            force_default_config: false,
            debug: false,
            ignore_parent_exclusion: false,
            ignore_unrecognized_cops: false,
            disable_pending_cops: false,
            enable_pending_cops: false,
            enable_all_cops: false,
            disable_all_cops: false,
            preview: None,
            validate: true,
            root_level: None,
            rubocop_home: std::env::var("RUBOCOP_NATIVE_RUBOCOP_HOME").unwrap_or_else(|_| {
                concat!(env!("CARGO_MANIFEST_DIR"), "/vendor/rubocop").to_string()
            }),
            ruby: RubyCommand::default(),
            output: None,
        }
    }
}

/// RuboCop's process-wide state that configuration loading reads and
/// plugins change.
#[derive(Clone)]
pub struct Globals {
    pub registry: Arc<Registry>,
    pub obsoletion: Arc<Obsoletion>,
    /// `ConfigLoader.default_configuration`, once loaded.
    pub default_config: Option<Arc<Hash>>,
    /// The defaults each configuration merges onto, per default
    /// configuration (a plugin extends it), `Preview` and
    /// `DisabledByDefault`/`EnabledByDefault`: computed once, so that every
    /// configuration shares their unchanged cop hashes.
    pub default_variants: Vec<DefaultVariant>,
    /// `ConfigLoader.loaded_plugins` (their `about.name`).
    pub loaded_plugins: Vec<String>,
    /// `ConfigLoader.loaded_features`.
    pub loaded_features: Vec<String>,
    /// What `FeatureLoader` required for each of them: a relative feature
    /// (`./x`, `../x`) joined to its config file's directory. The bridge
    /// worker requires these.
    pub feature_targets: Vec<String>,
}

/// One entry of [`Globals::default_variants`].
#[derive(Clone)]
pub struct DefaultVariant {
    pub defaults: Arc<Hash>,
    pub preview: bool,
    /// `Some(enabled)` when `DisabledByDefault` or `EnabledByDefault` set
    /// every cop's `Enabled`.
    pub all_enabled: Option<bool>,
    /// The defaults with `Preview` applied (`base_defaults`).
    pub base: Arc<Hash>,
    /// `base` with every cop's `Enabled` set as `all_enabled` says.
    pub variant: Arc<Hash>,
}

pub struct Ctx {
    pub opts: ConfigOptions,
    pub env: Env,
    pub globals: RwLock<Globals>,
    pub project_root: OnceLock<Option<String>>,
    pub helper: Mutex<Option<Helper>>,
    pub lockfiles: Mutex<HashMap<String, Option<Vec<super::lockfile::Spec>>>>,
    /// Metadata of lazily registered plugin cops, fetched from the helper
    /// when first needed.
    pub lazy_meta: Mutex<HashMap<String, Option<super::registry::CopMeta>>>,
}

impl Ctx {
    pub fn new(opts: ConfigOptions) -> Ctx {
        let env = Env {
            cwd: crate::rstring::os_text(opts.cwd.as_os_str()),
            home: opts
                .home
                .as_ref()
                .map(|h| crate::rstring::os_text(h.as_os_str())),
        };
        Ctx {
            opts,
            env,
            globals: RwLock::new(Globals {
                registry: Arc::new(Registry::core()),
                obsoletion: Arc::new(Obsoletion::core()),
                default_config: None,
                default_variants: Vec::new(),
                loaded_plugins: vec![],
                loaded_features: vec![],
                feature_targets: vec![],
            }),
            project_root: OnceLock::new(),
            helper: Mutex::new(None),
            lockfiles: Mutex::new(HashMap::new()),
            lazy_meta: Mutex::new(HashMap::new()),
        }
    }

    pub fn globals(&self) -> Globals {
        self.globals.read().unwrap().clone()
    }

    pub fn default_file(&self) -> String {
        format!("{}/config/default.yml", self.opts.rubocop_home)
    }

    pub fn out(&self, stream: Stream, color: Color, text: &str) {
        match &self.opts.output {
            Some(sink) => sink(stream, color, text),
            None => match stream {
                Stream::Stdout => print!("{text}"),
                Stream::Stderr => eprint!("{text}"),
            },
        }
    }

    /// Ruby's `warn`: adds a newline unless the text ends with one.
    pub fn warn(&self, color: Color, text: &str) {
        if text.ends_with('\n') {
            self.out(Stream::Stderr, color, text);
        } else {
            self.out(Stream::Stderr, color, &format!("{text}\n"));
        }
    }

    /// Ruby's `puts`.
    pub fn puts(&self, text: &str) {
        if text.ends_with('\n') {
            self.out(Stream::Stdout, Color::None, text);
        } else {
            self.out(Stream::Stdout, Color::None, &format!("{text}\n"));
        }
    }

    /// `Dir.home`.
    pub fn home(&self) -> Option<&str> {
        self.env.home.as_deref()
    }

    /// `FileFinder#traverse_directories_upwards`: `start_dir` expanded,
    /// then each parent, stopping after `stop_dir` or the root level.
    pub fn ascend(&self, start_dir: &str, stop_dir: Option<&str>) -> Vec<String> {
        let mut dir = self.env.expand(start_dir);
        let mut out = vec![];
        loop {
            out.push(dir.clone());
            if Some(dir.as_str()) == stop_dir || Some(&dir) == self.opts.root_level.as_ref() {
                break;
            }
            if dir == "/" {
                break;
            }
            dir = super::pathutil::dirname(&dir);
        }
        out
    }

    /// `FileFinder#find_file_upwards`.
    pub fn find_file_upwards(&self, name: &str, start: &str, stop: Option<&str>) -> Option<String> {
        self.ascend(start, stop)
            .into_iter()
            .map(|d| super::pathutil::join(&d, name))
            .find(|f| crate::rstring::fs_path(f).exists())
    }

    /// `FileFinder#find_last_file_upwards`.
    pub fn find_last_file_upwards(
        &self,
        name: &str,
        start: &str,
        stop: Option<&str>,
    ) -> Option<String> {
        self.ascend(start, stop)
            .into_iter()
            .map(|d| super::pathutil::join(&d, name))
            .rfind(|f| crate::rstring::fs_path(f).exists())
    }

    /// `ConfigFinder.project_root`: the directory of the topmost `Gemfile`
    /// (or `gems.rb`) above the working directory.
    pub fn project_root(&self) -> Option<&str> {
        self.project_root
            .get_or_init(|| {
                let pwd = self.env.cwd.clone();
                self.find_last_file_upwards("Gemfile", &pwd, None)
                    .or_else(|| self.find_last_file_upwards("gems.rb", &pwd, None))
                    .map(|f| super::pathutil::dirname(&f))
            })
            .as_deref()
    }

    pub fn lockfile_specs(&self, path: &str) -> Option<Vec<super::lockfile::Spec>> {
        let mut cache = self.lockfiles.lock().unwrap();
        cache
            .entry(path.to_string())
            .or_insert_with(|| {
                let text = std::fs::read(crate::rstring::fs_path(path)).ok()?;
                let text = String::from_utf8_lossy(&text);
                Some(super::lockfile::parse(&text).unwrap_or_default())
            })
            .clone()
    }
}
