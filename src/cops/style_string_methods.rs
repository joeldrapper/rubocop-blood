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

use super::nodes::Kind;
use super::util::static_regexp;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::Node;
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
    legacy_static_regexp: bool,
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
            legacy_static_regexp: config.parser_engine() == "parser_whitequark"
                && config.target_ruby_version() < 3.3,
            it_send: !config.it_block(),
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
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
            Kind::ItLocalVariableReadNode,
            Kind::LocalVariableReadNode,
            Kind::CallTargetNode,
        ]) {
            match nodes.node(id) {
                Node::CallNode { .. } => {
                    finder.on_call_node(&nodes.node(id).as_call_node().unwrap())
                }
                n @ Node::CallOperatorWriteNode { .. } => {
                    finder.on_call_operator_write_node(&n.as_call_operator_write_node().unwrap())
                }
                n @ Node::CallOrWriteNode { .. } => {
                    finder.on_call_or_write_node(&n.as_call_or_write_node().unwrap())
                }
                n @ Node::CallAndWriteNode { .. } => {
                    finder.on_call_and_write_node(&n.as_call_and_write_node().unwrap())
                }
                n @ Node::IndexOperatorWriteNode { .. } => {
                    finder.on_index_operator_write_node(&n.as_index_operator_write_node().unwrap())
                }
                n @ Node::IndexOrWriteNode { .. } => {
                    finder.on_index_or_write_node(&n.as_index_or_write_node().unwrap())
                }
                n @ Node::IndexAndWriteNode { .. } => {
                    finder.on_index_and_write_node(&n.as_index_and_write_node().unwrap())
                }
                n @ Node::IndexTargetNode { .. } => {
                    finder.on_index_target_node(&n.as_index_target_node().unwrap())
                }
                n @ Node::ItLocalVariableReadNode { .. } => finder
                    .on_it_local_variable_read_node(&n.as_it_local_variable_read_node().unwrap()),
                n @ Node::LocalVariableReadNode { .. } => {
                    finder.on_local_variable_read_node(&n.as_local_variable_read_node().unwrap())
                }
                n => finder.on_call_target_node(&n.as_call_target_node().unwrap()),
            }
        }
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

impl Finder<'_> {
    fn on_call_node(&mut self, node: &ruby_prism::CallNode<'_>) {
        // `match_with_lvasgn` (Parser's `match_op` with a static regexp
        // receiver, Prism `MatchWriteNode` or not) is not a send.
        let match_op = node.name().as_slice() == b"=~"
            && node.call_operator_loc().is_none()
            && node
                .receiver()
                .is_some_and(|r| static_regexp(&r, self.cfg.legacy_static_regexp));
        // Under `parser_whitequark`, `- 1` is a numeric literal.
        let folded = self.cfg.fold_signed_numeric && super::util::signed_numeric(node).is_some();
        if !match_op && !folded {
            self.on_send(
                node.name().as_slice(),
                node.location().start() as usize,
                node.message_loc(),
            );
        }
    }

    fn on_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'_>) {
        self.on_send(
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
    }

    fn on_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'_>) {
        self.on_send(
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
    }

    fn on_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'_>) {
        self.on_send(
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
    }

    fn on_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'_>) {
        let sel = (
            node.opening_loc().start() as usize,
            node.closing_loc().end() as usize,
        );
        self.on_send_range(b"[]", sel);
    }

    fn on_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'_>) {
        let sel = (
            node.opening_loc().start() as usize,
            node.closing_loc().end() as usize,
        );
        self.on_send_range(b"[]", sel);
    }

    fn on_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'_>) {
        let sel = (
            node.opening_loc().start() as usize,
            node.closing_loc().end() as usize,
        );
        self.on_send_range(b"[]", sel);
    }

    fn on_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'_>) {
        let sel = (
            node.opening_loc().start() as usize,
            node.closing_loc().end() as usize,
        );
        self.on_send_range(b"[]=", sel);
    }

    fn on_it_local_variable_read_node(&mut self, node: &ruby_prism::ItLocalVariableReadNode<'_>) {
        if self.cfg.it_send {
            let loc = node.location();
            self.on_send(b"it", loc.start() as usize, Some(loc));
        }
    }

    fn on_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'_>) {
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

    fn on_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'_>) {
        self.on_send(
            node.name().as_slice(),
            node.location().start() as usize,
            Some(node.message_loc()),
        );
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
