//! Which cops run, per configuration and per file, as upstream's
//! `Runner#mobilized_cop_classes`, `Registry#enabled` and
//! `Team#roundup_relevant_cops` decide; and the adapters the directive
//! machinery needs (`CopRegistry`, `DirectiveConfig`).

use crate::bridge::pool::{ConfigDoc, CopSet};
use crate::config::bridge::BridgeRegistry;
use crate::config::value::hget;
use crate::config::{Config, CopConfig, CopFilter, RegistryOptions, Value};
use crate::cops::ConfiguredCop;
use crate::cops::mixins::variable_force::JOINING_COPS;
use crate::directives::{CopIndex, DirectiveConfig};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

pub const REDUNDANT_DIRECTIVE_COP: &str = "Lint/RedundantCopDisableDirective";
pub const SYNTAX_COP: &str = "Lint/Syntax";

/// The run options that select cops (qualified `--only`/`--except`).
#[derive(Clone, Debug, Default)]
pub struct Selection {
    pub registry: RegistryOptions,
    pub except: Option<Vec<String>>,
    pub only_guide_cops: bool,
    /// `RUBOCOP_NATIVE_BRIDGE_ONLY=1`.
    pub bridge_only: bool,
    /// `-a`/`-A`/`-x` (and `--disable-uncorrectable`): the run corrects.
    pub autocorrect: Option<AutocorrectMode>,
    /// `--stdin`: the cops get `options[:stdin]`.
    pub stdin: bool,
}

/// How an autocorrecting run corrects (`options[:safe_autocorrect]`,
/// `options[:disable_uncorrectable]`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AutocorrectMode {
    /// `-a`: only cops whose correction is safe correct.
    pub safe: bool,
    /// `--disable-uncorrectable`: offenses that can't be corrected get a
    /// `# rubocop:todo` comment. Native cops don't do this yet, so every
    /// cop runs in the bridge under it.
    pub disable_uncorrectable: bool,
}

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

fn next_id() -> u64 {
    NEXT_ID.fetch_add(1, Ordering::Relaxed)
}

/// `Badge#match_name?`.
fn match_name(cop: &str, names: &[String]) -> bool {
    let dept = cop.rfind('/').map(|i| &cop[..i]);
    names.iter().any(|n| n == cop || Some(n.as_str()) == dept)
}

/// Everything about one resolved configuration that is the same for every
/// file it applies to.
pub struct ConfigPlan {
    pub config: Arc<Config>,
    /// `mobilized_cop_classes(config)`: registry order.
    pub mobilized: Vec<String>,
    /// The team: mobilized cops that are enabled.
    pub enabled: Vec<String>,
    enabled_set: HashSet<String>,
    /// `Registry#disabled_names` of the mobilized registry.
    pub disabled_names: Vec<String>,
    /// Native cops (mobilized, configured for this config).
    native: HashMap<String, Arc<dyn ConfiguredCop>>,
    /// The `for_badge` configuration of every cop Rust reports for.
    badge_configs: Mutex<HashMap<String, Arc<CopConfig>>>,
    doc: OnceLock<ConfigDoc>,
    /// The run's registry options, for the worker's registry.
    registry_options: RegistryOptions,
    sets: Mutex<HashMap<Vec<String>, CopSet>>,
    pub index: Arc<CopIndex>,
    pub autocorrect: Option<AutocorrectMode>,
    stdin: bool,
    /// The Prism syntax version upstream parses with, when its parser is
    /// Prism (`ParserEngine` resolving to `parser_prism` or `prism`, Ruby
    /// 3.3 and later). `Lint/Syntax` then reports exactly Prism's errors.
    pub prism_version: Option<ruby_prism::Version>,
    /// Why each cop without a native implementation for this configuration
    /// runs in the bridge (`RUBOCOP_NATIVE_STATS` names them).
    pub bridge_reasons: HashMap<String, String>,
    /// Every mobilized cop, in registry order, with what the runner asks
    /// of it on every file (looking these up by name for each cop on each
    /// file was a measurable share of a run).
    cops: Vec<PlanCop>,
    cop_ix: HashMap<String, usize>,
    /// The team (`enabled` without `Lint/RedundantCopDisableDirective`,
    /// which runs after the others), as indexes into `cops`.
    team: Vec<usize>,
}

/// One mobilized cop of a [`ConfigPlan`].
pub struct PlanCop {
    pub name: String,
    /// Its index in the plan's cops (see [`ConfigPlan::team_order`]).
    pub ix: usize,
    pub native: Option<Arc<dyn ConfiguredCop>>,
    /// One of the cops sharing upstream's `VariableForce`.
    pub joining: bool,
    /// When `RUBOCOP_NATIVE_EXPECT_NATIVE` lists it and this configuration
    /// bridges it, why. The run stops at the first file it would inspect
    /// (`expected_native_failed`), so a cop excluded from every file under
    /// this configuration doesn't stop it.
    pub expected_bridged: Option<String>,
    filter: OnceLock<Arc<CopFilter>>,
    badge: OnceLock<Arc<CopConfig>>,
}

impl PlanCop {
    /// [`Config::cop_filter`], cached.
    pub fn filter(&self, config: &Config) -> &CopFilter {
        self.filter.get_or_init(|| config.cop_filter(&self.name))
    }
}

/// The Prism version `ProcessedSource#parser_class` picks for
/// `parser_prism` (and `PrismParser` for `prism`).
fn prism_version(config: &Config) -> Option<ruby_prism::Version> {
    if !matches!(config.parser_engine().as_str(), "parser_prism" | "prism") {
        return None;
    }
    let v = config.target_ruby_version();
    Some(if v == 3.3 {
        ruby_prism::Version::CRuby3_3
    } else if v == 3.4 {
        ruby_prism::Version::CRuby3_4
    } else if v == 3.5 || v == 4.0 {
        ruby_prism::Version::CRuby4_0
    } else if v == 4.1 {
        ruby_prism::Version::CRuby4_1
    } else {
        return None;
    })
}

/// `RUBOCOP_NATIVE_EXPECT_NATIVE=Dept/A,Dept/B`: the cops a test harness
/// (bench/copdiff.rb, bench/difftest.rb) is checking. A native cop that
/// quietly falls back to the bridge (its `configure` failing, say) would make
/// the harness compare upstream with upstream and report no diffs, so the run
/// stops instead.
pub(crate) fn expect_native() -> Option<&'static std::collections::HashSet<String>> {
    static SET: std::sync::OnceLock<Option<std::collections::HashSet<String>>> =
        std::sync::OnceLock::new();
    SET.get_or_init(|| {
        let v = std::env::var("RUBOCOP_NATIVE_EXPECT_NATIVE").ok()?;
        let set: std::collections::HashSet<String> = v
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .collect();
        (!set.is_empty()).then_some(set)
    })
    .as_ref()
}

/// `name` (qualified) is listed: by itself, by its department, or
/// unqualified (`--only InclusiveLanguage` selects `Naming/InclusiveLanguage`).
pub(crate) fn expects(list: &std::collections::HashSet<String>, name: &str) -> bool {
    list.contains(name)
        || name
            .split_once('/')
            .is_some_and(|(d, c)| list.contains(d) || list.contains(c))
}

pub(crate) fn expected_native_failed(cop: &str, why: &str, config: &Config) -> ! {
    let at = config.loaded_path().map_or_else(
        || "the default configuration".to_string(),
        |p| p.to_string(),
    );
    eprintln!(
        "rubocop-native: RUBOCOP_NATIVE_EXPECT_NATIVE: {cop} would run in the Ruby bridge \
         (configuration {at}): {why}"
    );
    std::process::exit(2);
}

impl ConfigPlan {
    pub fn new(config: Arc<Config>, sel: &Selection, index: Arc<CopIndex>) -> ConfigPlan {
        let style_guide_only = sel.only_guide_cops
            || config
                .all_cops("StyleGuideCopsOnly")
                .is_some_and(Value::truthy);
        let names: Vec<String> = config
            .registry_names()
            .into_iter()
            .filter(|n| {
                if n.starts_with("Test/") {
                    return false;
                }
                if sel.except.as_ref().is_some_and(|e| match_name(n, e)) {
                    return false;
                }
                if config.missing_default_config_for(n) {
                    return false;
                }
                match &sel.registry.only {
                    Some(only) => match_name(n, only),
                    None => {
                        !style_guide_only
                            || config
                                .for_cop(n)
                                .and_then(|c| c.get("StyleGuide"))
                                .is_some_and(Value::truthy)
                    }
                }
            })
            .collect();
        let mut enabled = vec![];
        let mut disabled_names = vec![];
        for n in &names {
            if config.cop_enabled(n, &sel.registry) {
                enabled.push(n.clone());
            } else {
                disabled_names.push(n.clone());
            }
        }
        let mut native = HashMap::new();
        let mut expected_bridged = HashMap::new();
        let mut bridge_reasons = HashMap::new();
        let disable_uncorrectable = sel.autocorrect.is_some_and(|a| a.disable_uncorrectable);
        let expect = expect_native();
        let prism = prism_version(&config);
        if !sel.bridge_only && !disable_uncorrectable {
            for n in &names {
                // At Prism targets the runner checks syntax itself and only
                // a file Prism rejects goes to the bridge (`pass`).
                if n == SYNTAX_COP && prism.is_some() {
                    continue;
                }
                let why = if let Some(cop) = crate::cops::find(n) {
                    // Corrections stay in the bridge until the port's are
                    // verified (`NativeCop::native_autocorrect`).
                    if sel.autocorrect.is_some()
                        && super::correct::supports_autocorrect(n)
                        && !crate::cops::native_autocorrect(cop)
                    {
                        "its native_autocorrect is false, so -a/-A runs it in the bridge".into()
                    } else {
                        let cop_config = config.for_badge_arc(n);
                        match cop.configure(&cop_config, &config) {
                            Ok(c) => {
                                native.insert(n.clone(), Arc::from(c));
                                continue;
                            }
                            Err(e) => format!("configure failed: {e}"),
                        }
                    }
                } else if n == SYNTAX_COP {
                    "the target Ruby is below 3.3, where upstream checks syntax with the Parser gem"
                        .to_string()
                } else {
                    "it has no native implementation".to_string()
                };
                if expect.is_some_and(|x| expects(x, n)) && enabled.contains(n) {
                    expected_bridged.insert(n.clone(), why.clone());
                }
                bridge_reasons.insert(n.clone(), why);
            }
            // Upstream's VariableForce cops share one force, whose hook
            // errors stop all of them: keep them on one side, all in the
            // bridge when one of them can't be native.
            if JOINING_COPS
                .iter()
                .any(|j| names.iter().any(|n| n == j) && !native.contains_key(*j))
            {
                for j in JOINING_COPS {
                    if native.remove(j).is_some()
                        && expect.is_some_and(|x| expects(x, j))
                        && enabled.iter().any(|n| n == j)
                    {
                        expected_native_failed(
                            j,
                            "another VariableForce cop runs in the bridge, and the cops sharing upstream's force go there together",
                            &config,
                        );
                    }
                    bridge_reasons.entry(j.to_string()).or_insert_with(|| {
                        "another VariableForce cop runs in the bridge, and the cops sharing upstream's force go there together".to_string()
                    });
                }
            }
        } else if let Some(x) = expect
            && let Some(n) = enabled.iter().find(|n| expects(x, n))
        {
            let why = if sel.bridge_only {
                "RUBOCOP_NATIVE_BRIDGE_ONLY=1 runs every cop in the bridge"
            } else {
                "--disable-uncorrectable runs every cop in the bridge"
            };
            expected_native_failed(n, why, &config);
        }
        if sel.bridge_only || disable_uncorrectable {
            let why = if sel.bridge_only {
                "RUBOCOP_NATIVE_BRIDGE_ONLY=1 runs every cop in the bridge"
            } else {
                "--disable-uncorrectable runs every cop in the bridge"
            };
            for n in &names {
                bridge_reasons.insert(n.clone(), why.to_string());
            }
        }
        let cops: Vec<PlanCop> = names
            .iter()
            .enumerate()
            .map(|(ix, n)| PlanCop {
                name: n.clone(),
                ix,
                native: native.get(n).cloned(),
                joining: JOINING_COPS.contains(&n.as_str()),
                expected_bridged: expected_bridged.get(n).cloned(),
                filter: OnceLock::new(),
                badge: OnceLock::new(),
            })
            .collect();
        let cop_ix: HashMap<String, usize> = names
            .iter()
            .enumerate()
            .map(|(i, n)| (n.clone(), i))
            .collect();
        let team = enabled
            .iter()
            .filter(|n| *n != REDUNDANT_DIRECTIVE_COP)
            .filter_map(|n| cop_ix.get(n).copied())
            .collect();
        ConfigPlan {
            cops,
            cop_ix,
            team,
            prism_version: prism,
            bridge_reasons,
            enabled_set: enabled.iter().cloned().collect(),
            mobilized: names,
            enabled,
            disabled_names,
            native,
            config,
            badge_configs: Mutex::new(HashMap::new()),
            doc: OnceLock::new(),
            registry_options: sel.registry.clone(),
            sets: Mutex::new(HashMap::new()),
            index,
            autocorrect: sel.autocorrect,
            stdin: sel.stdin,
        }
    }

    /// A mobilized cop.
    pub fn cop(&self, cop: &str) -> Option<&PlanCop> {
        self.cop_ix.get(cop).map(|&i| &self.cops[i])
    }

    /// The team for a file with these opted-in standby cops, in order.
    pub fn team(&self, standby: &[String]) -> Vec<&PlanCop> {
        self.team
            .iter()
            .map(|&i| &self.cops[i])
            .chain(
                standby
                    .iter()
                    .filter(|n| *n != REDUNDANT_DIRECTIVE_COP)
                    .filter_map(|n| self.cop(n)),
            )
            .collect()
    }

    /// Each cop's position in `team`, by [`PlanCop::ix`] (`usize::MAX`
    /// for cops not in it).
    pub fn team_order(&self, team: &[&PlanCop]) -> Vec<usize> {
        let mut order = vec![usize::MAX; self.cops.len()];
        for (i, c) in team.iter().enumerate() {
            order[c.ix] = i;
        }
        order
    }

    /// [`Self::badge_config`], cached in the cop.
    pub fn cop_badge_config<'a>(&self, cop: &'a PlanCop) -> &'a Arc<CopConfig> {
        cop.badge.get_or_init(|| self.badge_config(&cop.name))
    }

    pub fn native(&self, cop: &str) -> Option<&Arc<dyn ConfiguredCop>> {
        self.native.get(cop)
    }

    /// Opted-in cops (`# rubocop:enable` of a cop the config disables) that
    /// the team picks up from its standby registry, in registry order.
    pub fn standby_opt_ins(&self, opt_in: &HashSet<String>) -> Vec<String> {
        if opt_in.is_empty() {
            return vec![];
        }
        self.mobilized
            .iter()
            .filter(|n| opt_in.contains(*n) && !self.enabled_set.contains(*n))
            .cloned()
            .collect()
    }

    pub fn badge_config(&self, cop: &str) -> Arc<CopConfig> {
        if let Some(c) = self.config.cached_badge(cop) {
            return c;
        }
        let mut m = self.badge_configs.lock().unwrap();
        m.entry(cop.to_string())
            .or_insert_with(|| self.config.for_badge_arc(cop))
            .clone()
    }

    pub fn doc(&self) -> &ConfigDoc {
        self.doc.get_or_init(|| ConfigDoc {
            id: next_id(),
            bytes: Arc::new(self.config.bridge_document(Some(&BridgeRegistry {
                names: &self.mobilized,
                options: &self.registry_options,
            }))),
        })
    }

    pub fn cop_set(&self, names: Vec<String>) -> CopSet {
        let mut m = self.sets.lock().unwrap();
        m.entry(names.clone())
            .or_insert_with(|| CopSet {
                id: next_id(),
                names: Arc::new(names),
                autocorrect: self.autocorrect.map(|a| {
                    serde_json::json!({"safe": a.safe, "disable_uncorrectable": a.disable_uncorrectable})
                }),
                stdin: self.stdin,
            })
            .clone()
    }
}

/// Per-config plans, keyed by the config's identity (upstream's
/// `compare_by_identity` caches).
#[derive(Default)]
pub struct Plans {
    plans: Mutex<Vec<(Arc<Config>, Arc<ConfigPlan>)>>,
    indexes: Mutex<Vec<(usize, Arc<CopIndex>)>>,
}

impl Plans {
    pub fn get(&self, config: &Arc<Config>, sel: &Selection) -> Arc<ConfigPlan> {
        if let Some((_, p)) = self
            .plans
            .lock()
            .unwrap()
            .iter()
            .find(|(c, _)| Arc::ptr_eq(c, config))
        {
            return p.clone();
        }
        let index = self.index(config);
        let plan = Arc::new(ConfigPlan::new(config.clone(), sel, index));
        let mut plans = self.plans.lock().unwrap();
        if let Some((_, p)) = plans.iter().find(|(c, _)| Arc::ptr_eq(c, config)) {
            return p.clone();
        }
        plans.push((config.clone(), plan.clone()));
        plan
    }

    /// The global registry as a `CopRegistry` (it grows when a nested
    /// configuration loads a plugin).
    pub fn index(&self, config: &Config) -> Arc<CopIndex> {
        let names = config.registry_names();
        let mut ix = self.indexes.lock().unwrap();
        if let Some((_, i)) = ix.iter().find(|(n, _)| *n == names.len()) {
            return i.clone();
        }
        let i = Arc::new(CopIndex::new(names.iter().cloned()));
        ix.push((names.len(), i.clone()));
        i
    }
}

/// The run's view of one file's configuration, for directives.
pub struct FileDirectiveConfig<'a> {
    pub plan: &'a ConfigPlan,
    pub sel: &'a Selection,
    pub path: &'a Path,
}

impl FileDirectiveConfig<'_> {
    fn config(&self) -> &Config {
        &self.plan.config
    }

    fn enabled_pending_cop(&self, cop: &str) -> bool {
        let o = &self.sel.registry;
        if o.disable_pending_cops {
            return false;
        }
        if *self.config().for_cop_owned(cop).enabled() != Value::str("pending") {
            return false;
        }
        o.enable_pending_cops || self.config().enabled_new_cop(cop)
    }
}

impl DirectiveConfig for FileDirectiveConfig<'_> {
    fn config_disabled_cops(&self) -> Vec<String> {
        self.plan.disabled_names.clone()
    }

    fn enabled_set_to_true(&self, cop: &str) -> bool {
        match self.config().get(cop) {
            Some(Value::Hash(h)) => hget(h, "Enabled") == Some(&Value::Bool(true)),
            _ => false,
        }
    }

    fn cop_enabled(&self, cop: &str) -> bool {
        self.config().cop_enabled(cop, &self.sel.registry)
    }

    fn pending_not_enabled(&self, cop: &str) -> bool {
        *self.config().for_cop_owned(cop).enabled() == Value::str("pending")
            && !self.enabled_pending_cop(cop)
    }

    fn disabled_by_preview(&self, cop: &str) -> bool {
        let config = self.config();
        if !config.preview(self.sel.registry.preview) {
            return false;
        }
        let preview_disabled = config.default_preview_disabled(cop);
        preview_disabled && !config.cop_enabled_in_config(cop)
    }

    fn cop_excluded_for_file(&self, cop: &str) -> bool {
        !self.config().cop_relevant_file(cop, self.path)
    }
}
