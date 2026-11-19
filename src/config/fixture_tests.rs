//! Spot checks on the hand-made fixtures in `tests/fixtures/config/`, whose
//! full resolution was compared with upstream by the differential harness
//! (`difftest.rs`). These pin a few facts per fixture so a regression shows
//! up in a plain `cargo test`, without Ruby. Only fixtures that need no Ruby
//! are resolved here.

use super::{Config, ConfigOptions, ConfigStore, RegistryOptions, Value};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/config")
        .join(name)
}

struct Resolved {
    store: ConfigStore,
    stderr: Arc<Mutex<String>>,
}

fn store(name: &str) -> Resolved {
    let mut opts = ConfigOptions::new(fixture(name));
    opts.home = None;
    opts.xdg_config_home = None;
    let stderr = Arc::new(Mutex::new(String::new()));
    let sink = stderr.clone();
    opts.output = Some(Arc::new(move |_s, _c, t: &str| {
        sink.lock().unwrap().push_str(t)
    }));
    Resolved {
        store: ConfigStore::new(opts).unwrap(),
        stderr,
    }
}

fn config(name: &str, dir: &str) -> Arc<Config> {
    let r = store(name);
    let c = r.store.for_dir(&fixture(name).join(dir)).unwrap();
    assert!(!r.store.started_ruby(), "{name} must not start Ruby");
    c
}

fn error(name: &str) -> String {
    let r = store(name);
    r.store
        .for_dir(&fixture(name))
        .map(|_| ())
        .expect_err("an error")
        .message
}

fn int(c: &Config, cop: &str, key: &str) -> Option<i64> {
    c.for_cop(cop).and_then(|cc| cc.int(key))
}

fn strings(c: &Config, cop: &str, key: &str) -> Vec<String> {
    c.for_cop(cop).map(|cc| cc.strings(key)).unwrap_or_default()
}

#[test]
fn inherit_chain() {
    let root = config("inherit_chain", ".");
    // Later inherit_from entries win; the file's own settings win over both.
    assert_eq!(int(&root, "Layout/LineLength", "Max"), Some(120));
    assert_eq!(int(&root, "Metrics/MethodLength", "Max"), Some(20));
    let base = fixture("inherit_chain");
    // Paths in an inherited file not named `.rubocop*` are relative to the
    // working directory (here the fixture root), not to that file.
    let exclude = strings(&root, "Layout/LineLength", "Exclude");
    let parent = base.parent().unwrap();
    assert_eq!(exclude, [format!("{}/legacy/**/*", parent.display())]);
    assert!(root.file_to_exclude(&base.join("tmp/e.rb")));
    assert!(root.cop_relevant_file("Metrics/MethodLength", &base.join("lib/a.rb")));
    assert!(!root.cop_relevant_file("Metrics/MethodLength", &base.join("lib/long/b.rb")));

    let spec = config("inherit_chain", "spec");
    assert_eq!(
        spec.for_cop("Style/StringLiterals")
            .and_then(|c| c.str("EnforcedStyle")),
        Some("single_quotes")
    );
    assert!(!spec.cop_relevant_file("Metrics/BlockLength", &base.join("spec/support/helper.rb")));

    let standalone = config("inherit_chain", "standalone/nested");
    assert_eq!(standalone.target_ruby_version(), 3.1);
    assert!(!standalone.cop_enabled_in_config("Style/Documentation"));
}

#[test]
fn inherit_mode() {
    let root = config("inherit_mode", ".");
    let base = fixture("inherit_mode");
    assert_eq!(
        strings(&root, "Metrics/BlockLength", "AllowedMethods"),
        ["refine", "context", "describe"]
    );
    // Per-cop override drops the inherited Exclude.
    assert_eq!(
        strings(&root, "Style/SymbolArray", "Exclude"),
        [format!("{}/only_this.rb", base.display())]
    );
    // Not listed in inherit_mode: the file's own value replaces the inherited one.
    assert_eq!(
        strings(&root, "Naming/MethodName", "AllowedPatterns"),
        ["\\Atest_"]
    );

    let sub = config("inherit_mode", "sub");
    // The parent's `merge: AllowedMethods` still applies: the file-level
    // inherit_mode is the merge of both files' settings, and for it upstream
    // (`should_union?`) checks only `merge`, never `override`.
    assert_eq!(
        strings(&sub, "Metrics/BlockLength", "AllowedMethods"),
        ["refine", "context", "describe", "it"]
    );
}

#[test]
fn departments() {
    let root = config("departments", ".");
    let opts = RegistryOptions::default();
    assert!(!root.cop_enabled("Style/Documentation", &opts));
    assert!(root.cop_enabled("Style/StringLiterals", &opts));
    assert!(!root.cop_enabled("Layout/LineLength", &opts));
    assert!(!root.cop_enabled("Metrics/AbcSize", &opts));
    assert!(root.cop_enabled("Metrics/MethodLength", &opts));

    let nested = config("departments", "nested");
    assert!(nested.cop_enabled("Layout/LineLength", &opts));
    assert!(!nested.cop_enabled("Layout/IndentationWidth", &opts));
}

#[test]
fn new_cops() {
    let opts = RegistryOptions::default();
    let on = config("new_cops_enable", ".");
    assert!(on.cop_enabled("Style/RedundantLineContinuation", &opts));
    assert!(!on.cop_enabled("Style/ArrayIntersect", &opts));
    let off = config("new_cops_enable", "off");
    assert!(!off.cop_enabled("Style/RedundantLineContinuation", &opts));

    let pending = config("new_cops_pending", ".");
    assert!(pending.cop_enabled("Lint/AmbiguousRange", &opts));
    assert!(!pending.cop_enabled("Style/RedundantLineContinuation", &opts));
    let enable_pending = RegistryOptions {
        enable_pending_cops: true,
        ..RegistryOptions::default()
    };
    assert!(pending.cop_enabled("Style/RedundantLineContinuation", &enable_pending));
}

#[test]
fn disabled_and_enabled_by_default() {
    let opts = RegistryOptions::default();
    let d = config("disabled_by_default", ".");
    assert!(d.cop_enabled("Style/StringLiterals", &opts));
    assert!(d.cop_enabled("Lint/UselessAssignment", &opts));
    assert!(!d.cop_enabled("Style/Documentation", &opts));
    assert!(d.cop_enabled("Layout/IndentationWidth", &opts));

    let e = config("enabled_by_default", ".");
    assert!(e.cop_enabled("Style/Send", &opts));
    assert!(!e.cop_enabled("Style/Copyright", &opts));
    assert!(!e.cop_enabled("Layout/LineLength", &opts));
}

#[test]
fn yaml_plain_erb_does_not_start_ruby() {
    let c = config("yaml_plain_erb", ".");
    assert_eq!(int(&c, "Layout/LineLength", "Max"), Some(99));
}

#[test]
fn target_versions() {
    assert_eq!(
        config("target_ruby_version_file", ".").target_ruby_version(),
        3.2
    );
    assert_eq!(
        config("target_ruby_gemspec", ".").target_ruby_version(),
        3.0
    );
    assert_eq!(
        config("target_ruby_tool_versions", ".").target_ruby_version(),
        3.3
    );
    let c = config("target_ruby_config", ".");
    assert_eq!(c.target_ruby_version(), 3.4);
    assert_eq!(c.target_rails_version(), 7.2);
    assert_eq!(c.parser_engine(), "parser_prism");
    let lock = config("target_ruby_version_file", ".");
    assert_eq!(lock.target_rails_version(), 7.1);
}

#[test]
fn warnings() {
    let r = store("warnings");
    let c = r.store.for_dir(&fixture("warnings")).unwrap();
    let err = r.stderr.lock().unwrap().clone();
    assert!(
        err.contains(".rubocop.yml:6: `Max` is concealed by line 8"),
        "{err}"
    );
    assert!(
        err.contains("Warning: no department given for LineLength."),
        "{err}"
    );
    assert!(
        err.contains("AllCops/Excludes was renamed to AllCops/Exclude"),
        "{err}"
    );
    assert!(
        err.contains("Style/StringLiterals does not support Bogus parameter."),
        "{err}"
    );
    assert_eq!(int(&c, "Layout/LineLength", "Max"), Some(120));
}

#[test]
fn errors() {
    assert!(
        error("error_unknown_cop")
            .starts_with("unrecognized cop or department Style/NoSuchCop found in .rubocop.yml")
    );
    assert!(error("error_renamed_cop").starts_with("The `Style/MethodMissing` cop has been split"));
    assert!(error("error_bad_style").contains("backticks"));
    assert!(
        error("error_bad_target_ruby").starts_with("RuboCop found unsupported Ruby version 1.9")
    );
    assert_eq!(
        error("error_yaml_class"),
        "Tried to load unspecified class: Object"
    );
    assert!(error("error_empty_section").starts_with("empty section"));
    assert!(error("error_not_hash").starts_with("Malformed configuration in "));
    assert!(error("error_missing_inherit").contains("nope.yml"));
}

#[test]
fn globs_and_enabled_nil() {
    let c = config("globs", ".");
    let base = fixture("globs");
    assert!(c.file_to_include(&base.join("tasks/t.rake")));
    assert!(c.file_to_include(&base.join("config.ru")));
    assert!(c.file_to_exclude(&base.join("vendor/v.rb")));
    // Ruby's FNM_EXTGLOB is brace expansion only: `!(keep)` is literal.
    assert!(!c.file_to_exclude(&base.join("other/skip/s.rb")));
    assert!(c.cop_relevant_file("Style/Documentation", &base.join("app/models/m.rb")));
    assert!(!c.cop_relevant_file("Style/Documentation", &base.join("tasks/t.rake")));

    let n = config("enabled_nil", ".");
    // `Enabled: ~` merged over the default leaves the default's `true`.
    assert_eq!(
        n.for_cop("Style/StringLiterals")
            .map(|c| c.enabled().clone()),
        Some(Value::Bool(true))
    );
}

#[test]
fn store_and_config_are_shareable_across_threads() {
    fn check<T: Send + Sync>() {}
    check::<ConfigStore>();
    check::<Config>();
}
