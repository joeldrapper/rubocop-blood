//! `Style/StringMethods`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags the selector of every `send`/`csend`
//! whose method name is a key of `PreferredMethods` (after
//! `MethodPreference#preferred_methods` drops the keys that an override
//! maps to), and replaces it with the preferred name.
//!
//! Parser node shapes this relies on:
//!
//! * `send`/`csend` are Prism `CallNode`s, index syntax included (RuboCop
//!   does not emit `index`: `a[1]` is a `send` of `[]` whose selector is
//!   `[1]`; `a[1] += 1` and `a[1], b = ...` hold such sends of `[]`/`[]=`),
//!   except `=~` with a static regexp literal receiver (Parser
//!   `match_with_lvasgn`, named captures or not; see [`static_regexp`]).
//! * `a.b += 1`, `a.b ||= 1`, `a.b &&= 1` hold a `send` of the reader `b`
//!   (Prism `Call*WriteNode`, `read_name`, `message_loc`); `a.b, c = ...`
//!   holds a `send` of `b=` (`CallTargetNode`).
//! * A parameterless block's `it` (Prism `ItLocalVariableReadNode`) is
//!   `(send nil :it)` unless `Prism::Translation::Parser` parses for target
//!   Ruby 3.4+ (then `(lvar :it)`).
//! * A numbered parameter `_1` (Prism `LocalVariableReadNode`) is
//!   `(send nil :_1)` for target Ruby below 2.7.
//! * `a.()` is a `send` of `call` without a selector: `add_offense(nil)`
//!   raises `RuntimeError`, reported as the same cop error.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::Visit;
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/StringMethods";

pub const COP: super::Cop = super::Cop {
    native: Some(&StringMethods),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest --only, -a/-A difftests (corpus + spec mini corpus), fixtures with -a/-A for PreferredMethods default/override (to_sym: intern)/many keys (operators, unary, index []/[]=, setters, lambda, it, _1/_2/_9, non-ASCII names)/nil and false values/empty/integer value (cop error)/symbol key/non-hash, Safe and SafeAutoCorrect false, `call` with `a.()` (cop error), TargetRubyVersion 2.6/2.7/3.2/3.3/3.4 under parser_whitequark and parser_prism, csend, op-asgn/masgn/rescue/for targets, static-regexp `=~`, heredocs, dstr/xstr/dsym, CRLF, magic encoding and invalid UTF-8, disable directives; pre-2.7 `_1` as send fixed",
};

/// `ConfigLoader.default_configuration['Style/StringMethods']['PreferredMethods']`.
const DEFAULT_PREFERRED: &[(&str, &str)] = &[("intern", "to_sym")];

/// The native-cop hook ([`super::NativeCop`]).
pub struct StringMethods;

struct Configured {
    /// `preferred_methods`: method name to preferred name.
    preferred: HashMap<Vec<u8>, String>,
    safe: bool,
    /// The Parser version is below 33 (target Ruby < 3.3).
    pre33: bool,
    /// A parameterless block's `it` is `(send nil :it)`: anything but
    /// `Prism::Translation::Parser` for target Ruby 3.4+ (Prism parses it
    /// as an `ItLocalVariableReadNode` regardless).
    it_send: bool,
    /// A numbered parameter (`_1`..`_9`, Prism `LocalVariableReadNode`) is
    /// `(send nil :_1)`: Parser before Ruby 2.7 has no numbered parameters.
    numparam_send: bool,
    /// `parser_whitequark` lexes `- 1` as one numeric literal, not a send.
    fold_signed_numeric: bool,
}

pub mod method_preference {
    //! `MethodPreference#preferred_methods`, shared by cops that map
    //! undesired methods to preferred ones.
    use crate::config::value::Value;
    use std::collections::HashMap;

    /// Computes `preferred_methods` from the cop's merged `PreferredMethods`
    /// and the default configuration's. `Err` for anything upstream would
    /// not handle as plain strings (left to the bridge).
    pub fn preferred_methods(
        merged: Option<&Value>,
        default: &[(&str, &str)],
    ) -> Result<HashMap<Vec<u8>, String>, String> {
        let Some(Value::Hash(h)) = merged else {
            return Err("PreferredMethods is not a hash".into());
        };
        let mut pairs = vec![];
        for (k, v) in h.iter() {
            let Value::Str(k) = k else {
                return Err(format!("unsupported PreferredMethods key {}", k.inspect()));
            };
            let v = match v {
                Value::Str(s) => Some(s.clone()),
                Value::Nil => None,
                Value::Bool(false) => None,
                v => {
                    return Err(format!(
                        "unsupported PreferredMethods value {}",
                        v.inspect()
                    ));
                }
            };
            pairs.push((k.clone(), v));
        }
        // overrides = merged.values - default.values
        let overrides: Vec<&String> = pairs
            .iter()
            .filter_map(|(_, v)| v.as_ref())
            .filter(|v| !default.iter().any(|(_, d)| d == v))
            .collect();
        let mut out = HashMap::new();
        for (k, v) in &pairs {
            if overrides.contains(&k) {
                continue;
            }
            // `transform_keys(&:to_sym)`: a later duplicate key cannot occur
            // in a hash; a falsy value means no preference.
            if let Some(v) = v {
                out.insert(k.as_bytes().to_vec(), v.clone());
            }
        }
        Ok(out)
    }
}

impl super::NativeCop for StringMethods {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let preferred = method_preference::preferred_methods(
            cop_config.get("PreferredMethods"),
            DEFAULT_PREFERRED,
        )?;
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            preferred,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            pre33: config.target_ruby_version() < 3.3,
            it_send: config.parser_engine() == "parser_whitequark"
                || config.target_ruby_version() < 3.4,
            numparam_send: config.target_ruby_version() < 2.7,
            fold_signed_numeric: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.preferred.is_empty() {
            return vec![];
        }
        let mut finder = Finder {
            cfg: self,
            offenses: vec![],
            errors: vec![],
        };
        finder.visit(&file.parse.node());
        if !finder.errors.is_empty() {
            let index = file.source.line_index();
            for at in finder.errors {
                let (line, column) = index.line_col(at);
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "RuntimeError".into(),
                    message: "Expected a Source::Range, got nil (call `add_global_offense`)".into(),
                });
            }
        }
        finder.offenses
    }
}

/// Parser's `static_regexp_node`: a regexp literal without interpolation;
/// before Ruby 3.3 (`@parser.version < 33`) also one whose interpolations
/// hold only string literals (`static_string`). `Regexp.new` raising on the
/// static source is not reproduced.
pub fn static_regexp(node: &ruby_prism::Node<'_>, pre33: bool) -> bool {
    if node.as_regular_expression_node().is_some() {
        return true;
    }
    let Some(re) = node.as_interpolated_regular_expression_node() else {
        return false;
    };
    pre33 && re.parts().iter().all(|p| static_string(&p))
}

/// Parser's `static_string` for one part: `str`, or a `begin` of them.
fn static_string(node: &ruby_prism::Node<'_>) -> bool {
    if node.as_string_node().is_some() || node.as_source_file_node().is_some() {
        return true;
    }
    if let Some(e) = node.as_embedded_statements_node() {
        return e
            .statements()
            .is_none_or(|s| s.body().iter().all(|n| static_string(&n)));
    }
    if let Some(p) = node.as_parentheses_node() {
        return p.body().is_none_or(|b| match b.as_statements_node() {
            Some(s) => s.body().iter().all(|n| static_string(&n)),
            None => static_string(&b),
        });
    }
    false
}

struct Finder<'a> {
    cfg: &'a Configured,
    offenses: Vec<Offense>,
    /// Byte starts of the sends whose `on_send` raises upstream.
    errors: Vec<usize>,
}

impl Finder<'_> {
    /// `on_send` for a send named `name` whose node starts at `start`, with
    /// selector `selector`.
    fn on_send(&mut self, name: &[u8], start: usize, selector: Option<ruby_prism::Location<'_>>) {
        if !self.cfg.preferred.contains_key(name) {
            return;
        }
        let Some(sel) = selector else {
            self.errors.push(start);
            return;
        };
        self.on_send_range(name, (sel.start() as usize, sel.end() as usize));
    }

    /// [`Self::on_send`] with the selector as a byte range.
    fn on_send_range(&mut self, name: &[u8], (b, e): (usize, usize)) {
        let Some(prefer) = self.cfg.preferred.get(name) else {
            return;
        };
        if self.offenses.iter().any(|o| o.begin == b && o.end == e) {
            return;
        }
        let current = String::from_utf8_lossy(name);
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            format!("Prefer `{prefer}` over `{current}`."),
            b,
            e,
            Some(vec![Edit {
                begin: b,
                end: e,
                replacement: prefer.as_bytes().to_vec(),
                replacement_json: None,
            }]),
        );
        o.correction_safe = self.cfg.safe;
        self.offenses.push(o);
    }
}

impl<'pr> Visit<'pr> for Finder<'_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        // `match_with_lvasgn` (Parser's `match_op` with a static regexp
        // receiver, Prism `MatchWriteNode` or not) is not a send.
        let match_op = node.name().as_slice() == b"=~"
            && node.call_operator_loc().is_none()
            && node
                .receiver()
                .is_some_and(|r| static_regexp(&r, self.cfg.pre33));
        // Under `parser_whitequark`, `- 1` is a numeric literal.
        let folded = self.cfg.fold_signed_numeric && super::util::signed_numeric(node).is_some();
        if !match_op && !folded {
            self.on_send(
                node.name().as_slice(),
                node.location().start() as usize,
                node.message_loc(),
            );
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.on_send(
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.on_send(
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.on_send(
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        let sel = (
            node.opening_loc().start() as usize,
            node.closing_loc().end() as usize,
        );
        self.on_send_range(b"[]", sel);
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        let sel = (
            node.opening_loc().start() as usize,
            node.closing_loc().end() as usize,
        );
        self.on_send_range(b"[]", sel);
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        let sel = (
            node.opening_loc().start() as usize,
            node.closing_loc().end() as usize,
        );
        self.on_send_range(b"[]", sel);
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        let sel = (
            node.opening_loc().start() as usize,
            node.closing_loc().end() as usize,
        );
        self.on_send_range(b"[]=", sel);
        ruby_prism::visit_index_target_node(self, node);
    }

    fn visit_it_local_variable_read_node(
        &mut self,
        node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        if self.cfg.it_send {
            let loc = node.location();
            self.on_send(b"it", loc.start() as usize, Some(loc));
        }
    }

    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        // Prism reads `_1` only as a numbered parameter (a local of that
        // name is a syntax error at its version).
        let name = node.name();
        let name = name.as_slice();
        if self.cfg.numparam_send
            && name.len() == 2
            && name[0] == b'_'
            && matches!(name[1], b'1'..=b'9')
        {
            let loc = node.location();
            self.on_send(name, loc.start() as usize, Some(loc));
        }
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.on_send(
            node.name().as_slice(),
            node.location().start() as usize,
            Some(node.message_loc()),
        );
        ruby_prism::visit_call_target_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::method_preference::preferred_methods;
    use crate::config::value::Value;

    fn hash(pairs: &[(&str, &str)]) -> Value {
        let mut h = crate::config::value::Hash::new();
        for (k, v) in pairs {
            h.insert(Value::Str((*k).into()), Value::Str((*v).into()));
        }
        Value::Hash(std::sync::Arc::new(h))
    }

    #[test]
    fn override_drops_default() {
        let m = preferred_methods(
            Some(&hash(&[("intern", "to_sym"), ("to_sym", "intern")])),
            super::DEFAULT_PREFERRED,
        )
        .unwrap();
        assert_eq!(m.len(), 1);
        assert_eq!(m.get(&b"to_sym"[..]).map(String::as_str), Some("intern"));
    }
}
