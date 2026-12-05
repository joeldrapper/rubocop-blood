//! `Style/CollectionMethods`, matched on Prism's AST.
//!
//! Upstream (with `MethodPreference`) flags, at `node.loc.selector`, a call
//! whose method name has a preferred replacement in `PreferredMethods`:
//! - `on_block`/`on_numblock`/`on_itblock`: the block's `send_node`;
//! - `on_send`/`on_csend` (no `RESTRICT_ON_SEND`): a call with an "implicit
//!   block", i.e. its last Parser argument is a `block_pass` (`&blk`, `&`)
//!   or a `sym` while the method is in `MethodsAcceptingSymbol`.
//!
//! The correction replaces the selector with the preferred method of the
//! selector's source. `preferred_methods` is the merged `PreferredMethods`
//! minus every key that is a value the user added (`merged.values -
//! default.values`), so `find: detect` drops the default `detect: find`.
//!
//! Parser to Prism:
//! - `block`/`numblock`/`itblock` around a `send`/`csend` is a `CallNode`
//!   whose `block()` is a `BlockNode` (numbered and `it` parameters
//!   included). The other block send nodes (`lambda` for `->`, `super`,
//!   `zsuper`) are only reachable with a `lambda` or `super` key, which
//!   `configure` sends to the bridge.
//! - `send`/`csend` is a `CallNode`. Parser's `arguments` is Prism's
//!   `arguments()` plus a block-pass, which Prism keeps in `block()` as a
//!   `BlockArgumentNode`, so it is always the last argument. `sym` is a
//!   `SymbolNode` (`:a`, `:"a"`, `%s(a)`; `dsym` is an
//!   `InterpolatedSymbolNode`).
//! - `node.loc.selector` is `message_loc()`. For the identifier method
//!   names this port accepts, its source is the method name; other keys
//!   (operators, setters, `[]`, `call` for `a.()`, non-string keys or
//!   values) go to the bridge, which reproduces upstream's behaviour.
//! - A literal block plus a symbol argument (`inject(:+) { }`) reports
//!   once: upstream's two callbacks add the same range and `add_offense`
//!   drops the second.

use super::util::offense;
use crate::config::value::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Visit};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/CollectionMethods";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CollectionMethods),
    notes: "0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture at Ruby 2.7 and 3.4; PreferredMethods and MethodsAcceptingSymbol variants (custom map, list, string, nil) on the default repos and spec corpus; operator/setter/lambda/super/call keys, non-string keys or values and a nil PreferredMethods use the bridge",
};

/// `ConfigLoader.default_configuration['Style/CollectionMethods']['PreferredMethods']`
/// values of the pinned RuboCop.
const DEFAULT_VALUES: &[&str] = &[
    "map", "map!", "flat_map", "reduce", "find", "select", "include?",
];

pub struct CollectionMethods;

struct Configured {
    /// `preferred_methods`, with only truthy values.
    preferred: HashMap<String, String>,
    /// `Array(cop_config['MethodsAcceptingSymbol'])`'s string elements.
    accepting_symbol: Vec<String>,
}

/// A plain method identifier (`foo`, `Foo`, `foo?`, `foo!`): its selector's
/// source is its name.
fn identifier(name: &str) -> bool {
    let body = name
        .strip_suffix('?')
        .or_else(|| name.strip_suffix('!'))
        .unwrap_or(name);
    let word = |c: char| crate::unicode::is_ascii_word(c) || !c.is_ascii();
    body.chars().next().is_some_and(|c| !c.is_ascii_digit()) && body.chars().all(word)
}

impl super::NativeCop for CollectionMethods {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let Some(merged) = cop_config.get("PreferredMethods").and_then(Value::as_hash) else {
            return Err("PreferredMethods is not a hash".to_string());
        };
        let overrides: Vec<&Value> = merged
            .values()
            .filter(|v| !DEFAULT_VALUES.iter().any(|d| v.as_str() == Some(d)))
            .collect();
        let mut preferred = HashMap::new();
        for (key, value) in merged.iter() {
            let Value::Str(key) = key else {
                return Err(format!(
                    "unsupported PreferredMethods key {}",
                    key.inspect()
                ));
            };
            if overrides.iter().any(|o| o.as_str() == Some(key)) {
                continue;
            }
            match value {
                Value::Nil | Value::Bool(false) => {}
                Value::Str(v) => {
                    if !identifier(key) || matches!(key.as_str(), "lambda" | "super" | "call") {
                        return Err(format!("unsupported PreferredMethods key {key}"));
                    }
                    // Under -A on a binary-encoded file, upstream's rewriter
                    // raises Encoding::CompatibilityError on a non-ASCII
                    // replacement; the bridge reproduces that.
                    if !v.is_ascii() {
                        return Err(format!("non-ASCII PreferredMethods value {v}"));
                    }
                    preferred.insert(key.clone(), v.clone());
                }
                v => {
                    return Err(format!(
                        "unsupported PreferredMethods value {}",
                        v.inspect()
                    ));
                }
            }
        }
        let accepting_symbol = cop_config
            .get("MethodsAcceptingSymbol")
            .map(|v| {
                v.to_array()
                    .iter()
                    .filter_map(|e| e.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default();
        Ok(Box::new(Configured {
            preferred,
            accepting_symbol,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cop: self,
            file,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'c, 'f, 'a> {
    cop: &'c Configured,
    file: &'f super::FileContext<'a>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_, '_> {
    /// `on_block` and `on_send` together: both check the same call.
    fn on_call(&mut self, node: &CallNode<'_>) {
        // `method_name` as Parser's buffer has it (transcoded from the
        // magic-comment encoding), for the `PreferredMethods` lookup and the
        // message. The correction is the configured name only.
        let name = self.file.source.decode_bytes(node.name().as_slice());
        let Some(prefer) = self.cop.preferred.get(name.as_ref()) else {
            return;
        };
        let literal_block = node.block().is_some_and(|b| b.as_block_node().is_some());
        if !literal_block && !self.implicit_block(node, &name) {
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        let (begin, end) = (selector.start() as usize, selector.end() as usize);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Prefer `{prefer}` over `{name}`."),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: prefer.clone().into_bytes(),
                replacement_json: None,
            }]),
        ));
    }

    fn implicit_block(&self, node: &CallNode<'_>, name: &str) -> bool {
        if node
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return true;
        }
        let Some(last) = node.arguments().and_then(|a| a.arguments().iter().last()) else {
            return false;
        };
        last.as_symbol_node().is_some() && self.cop.accepting_symbol.iter().any(|m| m == name)
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}
