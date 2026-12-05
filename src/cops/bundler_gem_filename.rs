//! `Bundler/GemFilename`, decided on the file name alone.
//!
//! Upstream (rubocop 1.92.3) looks only at `processed_source.file_path`
//! (absolute: `TargetFinder#find` expands every target) in
//! `on_new_investigation`. Its basename is compared with `Gemfile` /
//! `Gemfile.lock` and `gems.rb` / `gems.locked`: under `EnforcedStyle:
//! Gemfile` a `gems.rb` or `gems.locked` file gets a global offense
//! (`add_global_offense`, reported at 1:1 with no range), under `gems.rb` a
//! `Gemfile` or `Gemfile.lock` does; the message names the whole path. Any
//! other basename (a file the cop's `Include` reaches some other way) gets
//! nothing. The AST is not used, so Prism versus Parser does not matter;
//! files neither parser accepts (most real lock files) never reach a native
//! cop and run in the bridge whole.
//!
//! `ConfigurableEnforcedStyle#style` raises unless `EnforcedStyle` is a
//! string listed in `SupportedStyles`; `configure` returns `Err` for those
//! configurations, so the bridge reproduces the error.

use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};

pub const COP_NAME: &str = "Bundler/GemFilename";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&GemFilename),
    notes: "0 diffs: 10 corpus variants (default and EnforcedStyle gems.rb), difftest; no spec corpus (specs stub file paths); fixture trees with Gemfile/gems.rb/Gemfile.lock/gems.locked at root, nested, vendor, space/non-ASCII dirs, symlinks, look-alike names, dirs named gems.rb, under both styles, Include (**/*, extra globs, root-relative), Exclude, nested .rubocop.yml style overrides, --parallel; explicit relative/absolute/../ args incl. real lock files and --force-exclusion; --stdin paths; CRLF, BOM, magic encoding, invalid bytes, syntax errors, empty files; disable/todo directives on and off line 1; invalid EnforcedStyle/SupportedStyles/symbol configs error alike",
};

const MSG_GEMFILE_REQUIRED: &str =
    "`gems.rb` file was found but `Gemfile` is required (file path: %s).";
const MSG_GEMS_RB_REQUIRED: &str =
    "`Gemfile` was found but `gems.rb` file is required (file path: %s).";
const MSG_GEMFILE_MISMATCHED: &str =
    "Expected a `Gemfile.lock` with `Gemfile` but found `gems.locked` file (file path: %s).";
const MSG_GEMS_RB_MISMATCHED: &str =
    "Expected a `gems.locked` file with `gems.rb` but found `Gemfile.lock` (file path: %s).";

pub struct GemFilename;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Gemfile,
    GemsRb,
}

struct Cfg {
    style: Style,
}

impl super::NativeCop for GemFilename {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) => s.as_str(),
            v => return Err(format!("unsupported EnforcedStyle {v:?}")),
        };
        // `supported_styles` maps `SupportedStyles` with `to_sym`.
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(items)) => items,
            v => return Err(format!("unsupported SupportedStyles {v:?}")),
        };
        if !supported.iter().all(|i| matches!(i, Value::Str(_)))
            || !supported.iter().any(|i| i.as_str() == Some(style))
        {
            return Err(format!("Unknown style {style} selected!"));
        }
        let style = match style {
            "Gemfile" => Style::Gemfile,
            "gems.rb" => Style::GemsRb,
            _ => return Err(format!("unsupported EnforcedStyle {style}")),
        };
        Ok(Box::new(Cfg { style }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let Some(basename) = file.path.file_name() else {
            return vec![];
        };
        let msg = match (self.style, basename.as_encoded_bytes()) {
            (Style::Gemfile, b"gems.rb") => MSG_GEMFILE_REQUIRED,
            (Style::Gemfile, b"gems.locked") => MSG_GEMFILE_MISMATCHED,
            (Style::GemsRb, b"Gemfile") => MSG_GEMS_RB_REQUIRED,
            (Style::GemsRb, b"Gemfile.lock") => MSG_GEMS_RB_MISMATCHED,
            _ => return vec![],
        };
        let path = file.path.to_string_lossy();
        let mut o = offense(
            COP_NAME,
            Severity::Convention,
            msg.replace("%s", &path),
            0,
            0,
            None,
        );
        o.global = true;
        vec![o]
    }
}
