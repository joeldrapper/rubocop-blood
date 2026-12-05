//! `Lint/MissingCopEnableDirective`: a `# rubocop:disable` (or `push -Cop`)
//! that is never closed, or stays open for more than `MaxRangeSize` lines.
//!
//! There is no AST work: upstream reads `processed_source.disabled_line_ranges`
//! (`CommentConfig#cop_disabled_line_ranges`), so this builds the file's
//! `CommentConfig` with `src/directives`, as the runner does, and walks its
//! ranges in the same (hash) order. Each range remembers the directive that
//! opened it, which gives the offense's comment and the `push`/`pop` wording.
//!
//! The ranges come from the runner's `comment_config` when there is one, so
//! the synthetic ranges of config-disabled cops follow the run's mobilized
//! registry (`--only` leaves none). `expected_open_range?` asks
//! `processed_source.registry.enabled?(cop, config)`, which depends on the
//! run's options (`--only`, `--safe`, `--enable-pending-cops`,
//! `--disable-pending-cops`, `--preview`): that is `Config::cop_enabled` with
//! the runner's `file.registry`. Without a runner (no `comment_config` or
//! `registry`), both that and `registry.disabled_names(config)` are computed
//! here for default options: the whole registry, filtered as
//! `mobilized_cop_classes` filters it without `--only`/`--except`. A range
//! opened by a config-disabled cop's synthetic directive that has to be
//! reported (finite size only, after a `pop` or `enable-next` reopened it)
//! makes upstream's cop raise (that directive has no source range): the
//! offenses found before it are reported, as upstream keeps them, but not
//! the error.

use crate::config::value::hget;
use crate::config::{Config, CopConfig, RegistryOptions, Value};
use crate::cops::{ConfiguredCop, FileContext, NativeCop, util};
use crate::directives::{
    self, CommentConfig, CopIndex, CopRegistry, DirRef, DirectiveConfig, NEG_INF, POS_INF,
};
use crate::offense::{Offense, Severity};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/MissingCopEnableDirective";
const STYLE_DIRECTIVE_COP: &str = "Style/DisableCopsWithinSourceCodeDirective";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MissingCopEnableDirective),
    notes: "Verified 0 diffs: spec corpus, corpus own config, MaxRangeSize 0/1/2/2.0/3.0/5 \
            stress, Prism 3.4, adversarial (CRLF, binary, push/pop, enable-next, departments), \
            multi-cop --only lists x --safe/--enable-pending-cops/--disable-pending-cops/\
            --preview. `registry.enabled?` uses the run's options (file.registry). No autocorrect. \
            Non-numeric MaxRangeSize -> bridge",
};

pub struct MissingCopEnableDirective;

/// `MaxRangeSize`
#[derive(Clone, Copy)]
enum MaxRange {
    Inf,
    Int(i64),
    /// An integral `Float` (`2.0`), printed as Ruby does.
    Float(f64),
}

impl MaxRange {
    fn limit(self) -> f64 {
        match self {
            MaxRange::Inf => f64::INFINITY,
            MaxRange::Int(i) => i as f64,
            MaxRange::Float(f) => f,
        }
    }

    fn to_ruby_s(self) -> String {
        match self {
            MaxRange::Inf => "Infinity".to_string(),
            MaxRange::Int(i) => i.to_string(),
            MaxRange::Float(f) => format!("{f:.1}"),
        }
    }
}

pub struct Cfg {
    max_range: MaxRange,
    index: CopIndex,
    /// `registry.disabled_names(config)`, default options.
    disabled_names: Vec<String>,
    /// Registered cops not enabled (`!registry.enabled?`), default options.
    not_enabled: HashSet<String>,
    /// `config.dig('Style/DisableCopsWithinSourceCodeDirective', 'Enabled') == true`.
    style_directive_cop_true: bool,
}

impl NativeCop for MissingCopEnableDirective {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn ConfiguredCop>, String> {
        let max_range = match cop_config.get("MaxRangeSize") {
            Some(Value::Int(i)) => MaxRange::Int(*i),
            Some(Value::Float(f)) if *f == f64::INFINITY => MaxRange::Inf,
            Some(Value::Float(f)) if f.is_finite() && f.fract() == 0.0 && f.abs() < 1e15 => {
                MaxRange::Float(*f)
            }
            other => return Err(format!("unsupported MaxRangeSize {other:?}")),
        };
        let names = config.registry_names();
        let opts = RegistryOptions::default();
        let style_guide_only = config
            .all_cops("StyleGuideCopsOnly")
            .is_some_and(Value::truthy);
        let mut disabled_names = vec![];
        let mut not_enabled = HashSet::new();
        for n in &names {
            if config.cop_enabled(n, &opts) {
                continue;
            }
            not_enabled.insert(n.clone());
            let mobilized = !n.starts_with("Test/")
                && !config.missing_default_config_for(n)
                && (!style_guide_only
                    || config
                        .for_cop(n)
                        .and_then(|c| c.get("StyleGuide"))
                        .is_some_and(Value::truthy));
            if mobilized {
                disabled_names.push(n.clone());
            }
        }
        let style_directive_cop_true = match config.get(STYLE_DIRECTIVE_COP) {
            Some(Value::Hash(h)) => hget(h, "Enabled") == Some(&Value::Bool(true)),
            _ => false,
        };
        Ok(Box::new(Cfg {
            max_range,
            index: CopIndex::new(names),
            disabled_names,
            not_enabled,
            style_directive_cop_true,
        }))
    }
}

/// The parts of `DirectiveConfig` that `CommentConfig::new` asks about.
struct DirCfg<'a>(&'a Cfg);

impl DirectiveConfig for DirCfg<'_> {
    fn config_disabled_cops(&self) -> Vec<String> {
        self.0.disabled_names.clone()
    }

    fn enabled_set_to_true(&self, cop: &str) -> bool {
        cop == STYLE_DIRECTIVE_COP && self.0.style_directive_cop_true
    }

    fn cop_enabled(&self, cop: &str) -> bool {
        !self.0.not_enabled.contains(cop)
    }

    // Not used to build the disabled ranges.
    fn pending_not_enabled(&self, _cop: &str) -> bool {
        false
    }

    fn disabled_by_preview(&self, _cop: &str) -> bool {
        false
    }

    fn cop_excluded_for_file(&self, _cop: &str) -> bool {
        false
    }
}

impl ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw;
        // `CommentConfig#analyze` returns `{}` for such a file.
        if !src.windows(7).any(|w| w == b"rubocop") {
            return vec![];
        }
        // The runner's `processed_source.comment_config`, built with the
        // run's mobilized registry (`--only` changes its config-disabled
        // cops); a fresh one with default options otherwise.
        let own;
        let cc = match file.comment_config {
            Some(cc) => cc,
            None => {
                let comments = directives::comments(file.parse);
                let path = file.path.to_string_lossy();
                let Ok(cc) = CommentConfig::new(
                    src,
                    file.parse,
                    &comments,
                    &path,
                    &self.index,
                    &DirCfg(self),
                ) else {
                    return vec![];
                };
                own = cc;
                &own
            }
        };
        let mut seen = HashSet::new();
        let mut out = vec![];
        'ranges: for (cop, ranges) in cc.cop_disabled_line_ranges() {
            for r in ranges {
                let d = cc.directive(r.directive);
                // A `disable-next` or `next` scope closes itself.
                if d.disable_next() || d.next() {
                    continue;
                }
                if self.acceptable(file, cop, r.begin, r.end) {
                    continue;
                }
                let (DirRef::Comment(_), Some(comment)) = (r.directive, d.comment) else {
                    // A config-disabled cop's synthetic directive: upstream's
                    // `add_offense` raises on its location; the offenses
                    // added so far stay.
                    break 'ranges;
                };
                if !seen.insert((comment.begin, comment.end)) {
                    continue;
                }
                let (cop, kind) = if d.in_directive_department(&self.index, cop) {
                    (cop.split('/').next().unwrap_or(cop), "department")
                } else {
                    (cop.as_str(), "cop")
                };
                let message = match self.max_range {
                    MaxRange::Inf => {
                        let enabling = if d.push() {
                            "# rubocop:pop"
                        } else {
                            "# rubocop:enable"
                        };
                        format!("Re-enable {cop} {kind} with `{enabling}` after disabling it.")
                    }
                    m => format!(
                        "Re-enable {cop} {kind} within {} lines after disabling it.",
                        m.to_ruby_s()
                    ),
                };
                out.push(util::offense(
                    COP_NAME,
                    Severity::Warning,
                    message,
                    comment.begin,
                    comment.end,
                    None,
                ));
            }
        }
        out
    }
}

impl Cfg {
    /// `acceptable_range?`
    fn acceptable(&self, file: &FileContext<'_>, cop: &str, min: i64, max: i64) -> bool {
        let size = if min == NEG_INF || max == POS_INF {
            f64::INFINITY
        } else {
            (max - min) as f64
        };
        if size < self.max_range.limit() + 2.0 {
            return true;
        }
        if !self.index.cop_exists(cop) {
            return true;
        }
        // `expected_open_range?`
        min == NEG_INF || (max == POS_INF && !self.registry_enabled(file, cop))
    }

    /// `processed_source.registry.enabled?(cop_class, config)`: the run's
    /// options when the runner gives them, default options otherwise.
    fn registry_enabled(&self, file: &FileContext<'_>, cop: &str) -> bool {
        match file.registry {
            Some(opts) => file.config.cop_enabled(cop, opts),
            None => !self.not_enabled.contains(cop),
        }
    }
}
