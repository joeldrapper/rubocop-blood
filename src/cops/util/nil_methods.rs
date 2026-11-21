//! `NilMethods#nil_methods` (with its `AllowedMethods`) and rubocop-ast's
//! `operator_method?`, shared by the `Lint/SafeNavigation*` cops.

use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use std::collections::HashSet;

/// `nil.methods` in an upstream run (Ruby 3.3.6, json and psych loaded),
/// and `other_stdlib_methods` (`to_d`).
const NIL_METHODS: &str = "\
    ! != !~ & <=> == === =~ ^ __id__ __send__ class clone define_singleton_method display \
    dup enum_for eql? equal? extend freeze frozen? hash inspect instance_eval instance_exec \
    instance_of? instance_variable_defined? instance_variable_get instance_variable_set \
    instance_variables is_a? itself kind_of? method methods nil? object_id private_methods \
    protected_methods public_method public_methods public_send rationalize \
    remove_instance_variable respond_to? send singleton_class singleton_method \
    singleton_methods tap then to_a to_c to_enum to_f to_h to_i to_json to_r to_s to_yaml \
    yield_self | to_d";

/// Added to `NilClass` by `active_support/core_ext/object/blank` (which
/// `rubocop-discourse` requires).
const ACTIVE_SUPPORT_BLANK: &[&str] = &["blank?", "duplicable?", "presence", "present?"];

/// Plugin gems that leave `nil.methods` as it is.
const PLAIN_PLUGINS: &[&str] = &[
    "rubocop-capybara",
    "rubocop-factory_bot",
    "rubocop-i18n",
    "rubocop-internal_affairs",
    "rubocop-md",
    "rubocop-minitest",
    "rubocop-packaging",
    "rubocop-performance",
    "rubocop-rails",
    "rubocop-rake",
    "rubocop-rspec",
    "rubocop-rspec_rails",
];

/// rubocop-ast's `OPERATOR_METHODS`.
const OPERATOR_METHODS: &str = "\
    | ^ & <=> == === =~ > >= < <= << >> + - * / % ** ~ +@ -@ !@ ~@ [] []= ! != !~ `";

/// rubocop-ast's `operator_method?` for a method name.
pub fn operator_method(name: &[u8]) -> bool {
    OPERATOR_METHODS
        .split_whitespace()
        .any(|m| m.as_bytes() == name)
}

/// `allowed_methods` (`AllowedMethods`, plus `IgnoredMethods` and
/// `ExcludedMethods` unless one of those holds a regexp), as symbols.
fn allowed_methods(cop_config: &CopConfig) -> Result<Vec<String>, String> {
    let list = |key: &str| cop_config.get(key).map(Value::to_array).unwrap_or_default();
    let mut values = list("AllowedMethods");
    let deprecated: Vec<Value> = [list("IgnoredMethods"), list("ExcludedMethods")].concat();
    if !deprecated.iter().any(|v| matches!(v, Value::Regexp(_))) {
        values.extend(deprecated);
    }
    values
        .iter()
        .map(|v| match v {
            Value::Str(s) | Value::Sym(s) => Ok(s.clone()),
            // `to_sym` raises upstream.
            other => Err(format!("AllowedMethods: {}", other.inspect())),
        })
        .collect()
}

/// `NilMethods#nil_methods`: `nil.methods` of the upstream process, `to_d`
/// and `AllowedMethods` (+ the deprecated keys). `rubocop-discourse` loads
/// ActiveSupport's `object/blank`; a `require` of anything but the known
/// plugin gems could change `nil.methods`, so it is an `Err` (the bridge).
pub fn nil_methods(cop_config: &CopConfig, config: &Config) -> Result<HashSet<Vec<u8>>, String> {
    let mut nil_methods: HashSet<Vec<u8>> = NIL_METHODS
        .split_whitespace()
        .map(|m| m.as_bytes().to_vec())
        .collect();
    let mut loaded = config.plugins();
    loaded.extend(config.requires());
    for gem in &loaded {
        if gem == "rubocop-discourse" {
            nil_methods.extend(ACTIVE_SUPPORT_BLANK.iter().map(|m| m.as_bytes().to_vec()));
        } else if !PLAIN_PLUGINS.contains(&gem.as_str()) {
            return Err(format!("{gem} may change nil.methods"));
        }
    }
    nil_methods.extend(
        allowed_methods(cop_config)?
            .into_iter()
            .map(String::into_bytes),
    );
    Ok(nil_methods)
}
