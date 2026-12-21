//! The CLI's commands besides inspection: exiting options (`-v`, `-V`,
//! `--list-enabled-cops-for`), `--init`, the pending-cops notice and the
//! extension suggestions printed after a run.

use crate::cli::Options;
use crate::cli::version::{self, RubyRuntime, VersionContext};
use crate::config::{Config, ConfigStore, Value};
use std::collections::BTreeMap;
use std::path::Path;

/// The Ruby side upstream runs on, as pinned in `DECISIONS.md`. `-V` would
/// otherwise need a Ruby process.
pub fn pinned_runtime() -> RubyRuntime {
    RubyRuntime {
        parser_version: "3.3.14.0".into(),
        prism_version: "2.1.0".into(),
        rubocop_ast_version: "1.53.0".into(),
        ruby_engine: "ruby".into(),
        ruby_version: "3.3.6".into(),
        ruby_platform: "x86_64-linux".into(),
    }
}

/// `RuboCop::Version.verbose` for the working directory's config.
pub fn verbose_version(store: &ConfigStore, pwd_config: &Config) -> String {
    let project_engine = {
        let path = store.config_path_for(Path::new(&store.options().cwd));
        std::fs::read_to_string(&path).ok().and_then(|text| {
            let line = text
                .lines()
                .skip_while(|l| !l.starts_with("AllCops:"))
                .skip(1)
                .take_while(|l| l.starts_with(' ') || l.is_empty())
                .find(|l| l.trim_start().starts_with("ParserEngine:"))?;
            Some(
                line.trim_start()
                    .trim_start_matches("ParserEngine:")
                    .trim()
                    .to_string(),
            )
        })
    };
    let ctx = VersionContext {
        target_ruby_version: pwd_config.target_ruby_version(),
        parser_engine: project_engine,
        ..Default::default()
    };
    version::verbose(&pinned_runtime(), &ctx)
}

/// `CLI::Command::ListEnabledCopsFor`.
pub fn list_enabled_cops_for(config: &Config) -> String {
    let mut by_dept: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for name in config.registry_names() {
        let dept = match name.rfind('/') {
            Some(i) => name[..i].to_string(),
            None => continue,
        };
        let entry = by_dept.entry(dept).or_default();
        if config.cop_enabled_in_config(&name) {
            entry.push(name);
        }
    }
    let mut out = String::new();
    for (_, mut cops) in by_dept {
        cops.sort();
        if cops.is_empty() {
            // `puts []` prints an empty line.
            out.push('\n');
        }
        for c in cops {
            out.push_str(&c);
            out.push('\n');
        }
    }
    out
}

const DOTFILE: &str = ".rubocop.yml";

/// `CLI::Command::InitDotfile`: (stdout, stderr, status).
pub fn init_dotfile(cwd: &Path, color: bool) -> (String, String, i32) {
    let path = cwd.join(DOTFILE);
    if path.exists() {
        let msg = format!("{DOTFILE} already exists at {}", path.display());
        return (String::new(), format!("{}\n", red(color, &msg)), 2);
    }
    let description = "# The behavior of RuboCop can be controlled via the .rubocop.yml
# configuration file. It makes it possible to enable/disable
# certain cops (checks) and to alter their behavior if they accept
# any parameters. The file can be placed either in your home
# directory or in some project directory.
#
# RuboCop will start looking for the configuration file in the directory
# where the inspected file is and continue its way up to the root directory.
#
# See https://docs.rubocop.org/rubocop/configuration
";
    match std::fs::write(&path, description) {
        Ok(()) => (
            format!("Writing new {DOTFILE} to {}\n", path.display()),
            String::new(),
            0,
        ),
        Err(e) => (String::new(), format!("{e}\n"), 2),
    }
}

pub fn red(color: bool, s: &str) -> String {
    crate::cli::paint_red(color, s)
}

pub fn yellow(color: bool, s: &str) -> String {
    crate::cli::paint_yellow(color, s)
}

const PENDING_BANNER: &str = "The following cops were added to RuboCop, but are not configured. Please set Enabled to either `true` or `false` in your `.rubocop.yml` file.

Please also note that you can opt-in to new cops by default by adding this to your config:
  AllCops:
    NewCops: enable
";

/// `PendingCopsReporter.warn_if_needed`: the text for stderr.
pub fn pending_cops_notice(opts: &Options, config: &Config, color: bool) -> String {
    if opts.disable_pending_cops || opts.enable_pending_cops {
        return String::new();
    }
    let names = config.registry_names();
    let qualified = QualifiedCops::new(&names);
    let pending: Vec<String> = config
        .pending_cops()
        .into_iter()
        .filter(|c| qualified.qualified(c))
        .collect();
    if pending.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    warn(&mut out, &yellow(color, PENDING_BANNER));
    for cop in pending {
        let version = match config.get(&cop) {
            Some(Value::Hash(h)) => crate::config::value::hget(h, "VersionAdded")
                .filter(|v| v.truthy())
                .map(Value::to_s),
            _ => None,
        }
        .unwrap_or_else(|| "N/A".into());
        warn(
            &mut out,
            &yellow(color, &format!("{cop}: # new in {version}")),
        );
        warn(&mut out, &yellow(color, "  Enabled: true"));
    }
    warn(
        &mut out,
        &yellow(
            color,
            "For more information: https://docs.rubocop.org/rubocop/versioning.html",
        ),
    );
    out
}

/// `Registry.qualified_cop?` over the registry's names: a registered name
/// that qualifies to itself. `qualify_badge(badge).first == badge`: the
/// first department (in registry order) that has a cop of this base name
/// is the cop's own.
struct QualifiedCops<'a> {
    names: std::collections::HashSet<&'a str>,
    /// Each base name's first department, in registry order of departments.
    first_dept: std::collections::HashMap<&'a str, &'a str>,
}

impl<'a> QualifiedCops<'a> {
    fn new(names: &'a [String]) -> Self {
        let mut depts: Vec<&str> = vec![];
        for n in names {
            if let Some(j) = n.rfind('/') {
                let d = &n[..j];
                if !depts.contains(&d) {
                    depts.push(d);
                }
            }
        }
        let rank = |d: &str| depts.iter().position(|x| *x == d).unwrap_or(usize::MAX);
        let mut first_dept: std::collections::HashMap<&str, &str> = Default::default();
        for n in names {
            if let Some(j) = n.rfind('/') {
                let (d, base) = (&n[..j], &n[j + 1..]);
                first_dept
                    .entry(base)
                    .and_modify(|f| {
                        if rank(d) < rank(f) {
                            *f = d;
                        }
                    })
                    .or_insert(d);
            }
        }
        QualifiedCops {
            names: names.iter().map(String::as_str).collect(),
            first_dept,
        }
    }

    fn qualified(&self, name: &str) -> bool {
        let Some(i) = name.rfind('/') else {
            return false;
        };
        self.names.contains(name) && self.first_dept.get(&name[i + 1..]) == Some(&&name[..i])
    }
}

/// Ruby's `warn`: adds a newline unless the text ends with one.
fn warn(out: &mut String, s: &str) {
    out.push_str(s);
    if !s.ends_with('\n') {
        out.push('\n');
    }
}

/// `CLI::Command::SuggestExtensions`: the text for stdout.
pub fn suggest_extensions(opts: &Options, store: &ConfigStore, pwd_config: &Config) -> String {
    const INCLUDED_FORMATTERS: [&str; 6] = ["p", "progress", "fu", "fuubar", "pa", "pacman"];
    if std::env::var_os("CI").is_some()
        || opts.only.is_some()
        || opts.debug
        || opts.list_target_files
        || opts.out.is_some()
        || opts.stdin.is_some()
    {
        return String::new();
    }
    let current = opts
        .format
        .clone()
        .or_else(|| {
            pwd_config
                .all_cops("DefaultFormatter")
                .filter(|v| v.truthy())
                .map(Value::to_s)
        })
        .unwrap_or_else(|| "p".into());
    if !INCLUDED_FORMATTERS.contains(&current.as_str()) {
        return String::new();
    }
    let Some(lock) = default_lockfile(&store.options().cwd) else {
        return String::new();
    };
    let Ok(text) = std::fs::read_to_string(&lock) else {
        return String::new();
    };
    let (deps, gems) = lockfile_dependencies(&text);
    if deps.is_empty() {
        return String::new();
    }
    let setting = match pwd_config.all_cops("SuggestExtensions") {
        Some(Value::Bool(true)) => store
            .default_config()
            .ok()
            .and_then(|d| d.all_cops("SuggestExtensions").cloned()),
        Some(Value::Bool(false)) | None | Some(Value::Nil) => None,
        Some(v) => Some(v.clone()),
    };
    let all: Vec<String> = match setting {
        Some(Value::Hash(h)) => h
            .iter()
            .filter(|(_, v)| {
                v.to_array()
                    .iter()
                    .any(|g| deps.iter().any(|d| *d == g.to_s()))
            })
            .map(|(k, _)| k.to_s())
            .collect(),
        _ => vec![],
    };
    let installed: Vec<&String> = all.iter().filter(|e| gems.contains(e)).collect();
    let mut not_installed: Vec<&String> = all.iter().filter(|e| !gems.contains(e)).collect();
    // Upstream: loaded plugins' names plus loaded features.
    let mut loaded = pwd_config.plugins();
    loaded.extend(pwd_config.requires());
    let mut not_loaded: Vec<&String> = installed
        .into_iter()
        .filter(|e| !loaded.contains(e))
        .collect();
    if not_installed.is_empty() && not_loaded.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    if !not_installed.is_empty() {
        not_installed.sort();
        out.push_str(
            "\nTip: Based on detected gems, the following RuboCop extension libraries might be helpful:\n",
        );
        for e in not_installed {
            out.push_str(&format!("  * {e} (https://rubygems.org/gems/{e})\n"));
        }
    }
    if !not_loaded.is_empty() {
        not_loaded.sort();
        out.push_str(
            "\nThe following RuboCop extension libraries are installed but not loaded in config:\n",
        );
        for e in not_loaded {
            out.push_str(&format!("  * {e}\n"));
        }
    }
    out.push_str("\nYou can opt out of this message by adding the following to your config (see https://docs.rubocop.org/rubocop/plugins.html#plugin-suggestions for more options):\n  AllCops:\n    SuggestExtensions: false\n");
    if opts.display_time {
        out.push('\n');
    }
    out
}

/// `Bundler.default_lockfile`: the lockfile of the Gemfile Bundler finds
/// (`$BUNDLE_GEMFILE`, else `Gemfile` or `gems.rb` upwards from `cwd`).
fn default_lockfile(cwd: &Path) -> Option<std::path::PathBuf> {
    let gemfile = match std::env::var_os("BUNDLE_GEMFILE").filter(|v| !v.is_empty()) {
        Some(g) => cwd.join(g),
        None => {
            let mut dir = Some(cwd);
            let mut found = None;
            while let Some(d) = dir {
                for name in ["Gemfile", "gems.rb"] {
                    let p = d.join(name);
                    if p.is_file() {
                        found = Some(p);
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
                dir = d.parent();
            }
            found?
        }
    };
    let name = gemfile.file_name()?.to_string_lossy().into_owned();
    let lock = if name == "gems.rb" {
        gemfile.with_file_name("gems.locked")
    } else {
        gemfile.with_file_name(format!("{name}.lock"))
    };
    lock.exists().then_some(lock)
}

/// `Lockfile#dependencies` (the `DEPENDENCIES` section) and `Lockfile#gems`
/// (those plus every locked spec's dependencies), by name.
fn lockfile_dependencies(text: &str) -> (Vec<String>, Vec<String>) {
    let mut deps = vec![];
    let mut gems = vec![];
    let mut section = "";
    for raw in text.lines() {
        if !raw.starts_with(' ') {
            section = raw.trim();
            continue;
        }
        let indent = raw.len() - raw.trim_start().len();
        let name = raw
            .trim()
            .split([' ', '!'])
            .next()
            .unwrap_or("")
            .to_string();
        if name.is_empty() {
            continue;
        }
        match section {
            "DEPENDENCIES" if indent == 2 => {
                deps.push(name.clone());
                gems.push(name);
            }
            "GEM" | "GIT" | "PATH" | "PLUGIN SOURCE" if indent == 6 => gems.push(name),
            _ => {}
        }
    }
    (deps, gems)
}
