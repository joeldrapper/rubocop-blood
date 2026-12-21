//! `Lint/DeprecatedConstants`, matched on Prism's AST.
//!
//! Upstream's `on_const` looks up every Parser `const` node's source, with
//! a leading `::` removed, in the `DeprecatedConstants` hash, skips entries
//! whose `DeprecatedVersion` (`to_f`) is above the target Ruby, and replaces
//! the node with the entry's `Alternative` (no correction without one).
//!
//! Parser `const` nodes in Prism terms: every `ConstantReadNode` and
//! `ConstantPathNode` (nested paths and class/module names included) except
//! the target of a constant-path write (a `casgn` there, whose scope is still
//! a `const`), and `__ENCODING__` (`SourceEncodingNode`), which rubocop-ast
//! builds as `(const (const nil :Encoding) :UTF_8)` with the outer node's
//! source `__ENCODING__` and an inner node without a location (skipped).
//!
//! Configurations whose values upstream would read in surprising ways
//! (non-hash `DeprecatedConstants`, non-hash entries, non-string
//! `Alternative`, versions that are not plain numbers) go to the bridge.

use super::nodes::{Kind, NodeIndex};
use crate::config::value::{Hash, Value, hget, ruby_float_to_s};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/DeprecatedConstants";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DeprecatedConstants),
    notes: "zero diffs: spec corpus, 5 repos src/default (default entries and a custom set), rubocop spec suite, -a/-A on the repos and the spec mini corpus; edge files (`::Const`, nested paths, casgn/op-assign/masgn/rescue/for targets, class/module names, pattern matching, `&.`, numblock/itblock, `{NIL:}`, `__ENCODING__`, heredocs, CRLF, BOM, Latin-1, Shift_JIS, binary) with default and custom entries (no Alternative, no DeprecatedVersion, neither, empty Alternative, Float/Integer/dotted versions, non-ASCII Alternative, overlapping A::B / A::B::C, inherit_mode override) at TargetRubyVersion 2.0, 2.3-2.6, 2.7, 3.0, 3.3, 3.4, 4.0, offenses and -a/-A; non-hash config, non-hash entries, non-string Alternative and non-numeric versions go to the bridge",
};

pub struct DeprecatedConstants;

/// One applicable entry: its alternative and its message.
struct Entry {
    alternative: Option<String>,
    /// `, deprecated since Ruby X` or empty.
    deprecated_message: String,
}

struct Configured {
    /// The entries that apply at the target Ruby, by constant path.
    entries: HashMap<String, Entry>,
}

impl super::NativeCop for DeprecatedConstants {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let entries = match cop_config.get("DeprecatedConstants") {
            None => HashMap::new(),
            Some(Value::Hash(h)) => read_entries(h, config.target_ruby_version())?,
            Some(v) => return Err(format!("unsupported DeprecatedConstants {}", v.inspect())),
        };
        Ok(Box::new(Configured { entries }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

fn read_entries(h: &Hash, target_ruby: f64) -> Result<HashMap<String, Entry>, String> {
    let mut entries = HashMap::new();
    for (key, value) in h.iter() {
        // A string lookup never finds a non-string key.
        let Value::Str(key) = key else { continue };
        let entry = match value {
            // A falsy entry is no entry.
            Value::Nil | Value::Bool(false) => continue,
            Value::Hash(e) => e,
            v => return Err(format!("unsupported entry {key}: {}", v.inspect())),
        };
        let alternative = match hget(entry, "Alternative") {
            None | Some(Value::Nil) => None,
            Some(Value::Str(s)) => Some(s.clone()),
            Some(v) => return Err(format!("unsupported Alternative {}", v.inspect())),
        };
        let (version, text) = match hget(entry, "DeprecatedVersion") {
            None | Some(Value::Nil) => (0.0, None),
            Some(Value::Str(s)) => (
                string_to_f(s).ok_or_else(|| format!("unsupported DeprecatedVersion {s:?}"))?,
                Some(s.clone()),
            ),
            Some(Value::Int(i)) => (*i as f64, Some(i.to_string())),
            Some(Value::Float(f)) => (*f, Some(ruby_float_to_s(*f))),
            Some(v) => return Err(format!("unsupported DeprecatedVersion {}", v.inspect())),
        };
        if target_ruby < version {
            continue;
        }
        let deprecated_message = text
            .map(|t| format!(", deprecated since Ruby {t}"))
            .unwrap_or_default();
        entries.insert(
            key.clone(),
            Entry {
                alternative,
                deprecated_message,
            },
        );
    }
    Ok(entries)
}

/// `String#to_f` for versions made of digits and dots (`2.4`, `3`, `3.0.1`);
/// `None` for anything else.
fn string_to_f(s: &str) -> Option<f64> {
    if !s
        .split('.')
        .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
    {
        return None;
    }
    let mut parts = s.split('.');
    let int = parts.next()?;
    let num = match parts.next() {
        Some(frac) => format!("{int}.{frac}"),
        None => int.to_string(),
    };
    num.parse().ok()
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.entries.is_empty() {
            return vec![];
        }
        let mut v = Checker {
            source: file.source,
            entries: &self.entries,
            offenses: vec![],
        };
        v.check(file.nodes());
        v.offenses
    }
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    entries: &'a HashMap<String, Entry>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_const(&mut self, loc: &Location<'_>) {
        self.on_const_range(loc.start() as usize, loc.end() as usize);
    }

    fn on_const_range(&mut self, begin: usize, end: usize) {
        let source = self.source.text(begin, end);
        let constant = source.strip_prefix("::").unwrap_or(&source);
        let Some(entry) = self.entries.get(constant) else {
            return;
        };
        let message = match &entry.alternative {
            Some(good) => format!(
                "Use `{good}` instead of `{source}`{}.",
                entry.deprecated_message
            ),
            None => format!("Do not use `{source}`{}.", entry.deprecated_message),
        };
        let edits = entry
            .alternative
            .as_ref()
            .map(|good| {
                vec![Edit {
                    begin,
                    end,
                    replacement: good.clone().into_bytes(),
                    replacement_json: None,
                }]
            })
            .unwrap_or_default();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message,
            begin,
            end,
            correctable: entry.alternative.is_some(),
            edits,
            ..Default::default()
        });
    }

    /// Every Parser `const`, in walk order.
    fn check(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[
            Kind::ConstantReadNode,
            Kind::ImplicitNode,
            Kind::ConstantPathNode,
            Kind::SourceEncodingNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::ConstantReadNode => {
                    // The value of a `{NIL:}` shorthand pair is checked at
                    // its `ImplicitNode`.
                    if nodes
                        .parent_node(id)
                        .and_then(|p| p.as_implicit_node())
                        .is_none()
                    {
                        self.on_const(&node.location());
                    }
                }
                Kind::ImplicitNode => {
                    // The value of a `{NIL:}` shorthand pair: Parser's `const` is
                    // the label without its colon, where Prism's
                    // `ConstantReadNode` includes it.
                    if let Some(c) = node
                        .as_implicit_node()
                        .unwrap()
                        .value()
                        .as_constant_read_node()
                    {
                        let loc = c.location();
                        self.on_const_range(loc.start() as usize, loc.end() as usize - 1);
                    }
                }
                Kind::ConstantPathNode => {
                    // A constant-path write target is a `casgn`; its scope is
                    // still a `const`.
                    if !nodes
                        .parent_node(id)
                        .is_some_and(|p| is_write_target(p, node))
                    {
                        self.on_const(&node.location());
                    }
                }
                _ => self.on_const(&node.location()),
            }
        }
    }
}

/// Whether `node` is the `target` of the constant-path write `parent`.
fn is_write_target(parent: &Node<'_>, node: &Node<'_>) -> bool {
    let target = if let Some(w) = parent.as_constant_path_write_node() {
        w.target()
    } else if let Some(w) = parent.as_constant_path_or_write_node() {
        w.target()
    } else if let Some(w) = parent.as_constant_path_and_write_node() {
        w.target()
    } else if let Some(w) = parent.as_constant_path_operator_write_node() {
        w.target()
    } else {
        return false;
    };
    let (a, b) = (target.location(), node.location());
    (a.start(), a.end()) == (b.start(), b.end())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entries(target: f64) -> HashMap<String, Entry> {
        let mut h = Hash::new();
        let entry = |alt: Option<&str>, ver: Option<Value>| {
            let mut e = Hash::new();
            if let Some(a) = alt {
                e.insert(Value::str("Alternative"), Value::str(a));
            }
            if let Some(v) = ver {
                e.insert(Value::str("DeprecatedVersion"), v);
            }
            Value::hash(e)
        };
        h.insert(
            Value::str("NIL"),
            entry(Some("nil"), Some(Value::str("2.4"))),
        );
        h.insert(
            Value::str("Random::DEFAULT"),
            entry(Some("Random.new"), Some(Value::str("3.0"))),
        );
        h.insert(Value::str("No::Alt"), entry(None, Some(Value::Float(2.4))));
        h.insert(Value::str("No::Ver"), entry(Some("V"), None));
        h.insert(Value::str("Int::Ver"), entry(None, Some(Value::Int(3))));
        h.insert(Value::str("__ENCODING__"), entry(Some("E"), None));
        h.insert(Value::str("Gone"), Value::Nil);
        read_entries(&h, target).unwrap()
    }

    fn run(src: &str, target: f64) -> Vec<(String, String, bool)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let source = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let entries = entries(target);
        let mut v = Checker {
            source: &source,
            entries: &entries,
            offenses: vec![],
        };
        v.check(&NodeIndex::build(&result.node()));
        let mut out: Vec<_> = v
            .offenses
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message, o.correctable))
            .collect();
        out.sort_by_key(|o| src.find(&o.0));
        out
    }

    #[test]
    fn messages_and_versions() {
        assert_eq!(
            run("NIL", 2.7),
            vec![(
                "NIL".into(),
                "Use `nil` instead of `NIL`, deprecated since Ruby 2.4.".into(),
                true
            )]
        );
        assert_eq!(
            run("::Random::DEFAULT", 3.0)[0].1,
            "Use `Random.new` instead of `::Random::DEFAULT`, deprecated since Ruby 3.0."
        );
        assert!(run("Random::DEFAULT", 2.7).is_empty());
        assert_eq!(
            run("No::Alt", 2.7)[0],
            (
                "No::Alt".into(),
                "Do not use `No::Alt`, deprecated since Ruby 2.4.".into(),
                false
            )
        );
        assert_eq!(run("No::Ver", 2.0)[0].1, "Use `V` instead of `No::Ver`.");
        assert_eq!(
            run("Int::Ver", 3.4)[0].1,
            "Do not use `Int::Ver`, deprecated since Ruby 3."
        );
        assert_eq!(run("x = __ENCODING__", 3.4)[0].0, "__ENCODING__");
        assert!(run("Gone", 3.4).is_empty());
    }

    #[test]
    fn const_shapes() {
        let ranges =
            |src: &str| -> Vec<String> { run(src, 3.4).into_iter().map(|o| o.0).collect() };
        assert_eq!(ranges("NIL::Foo"), vec!["NIL"]);
        assert!(ranges("Foo::NIL").is_empty());
        assert_eq!(ranges("NIL.foo"), vec!["NIL"]);
        assert_eq!(ranges("NIL::Foo = 1"), vec!["NIL"]);
        assert_eq!(ranges("NIL::Foo ||= 1"), vec!["NIL"]);
        assert!(ranges("NIL = 1").is_empty());
        assert!(ranges("No::Ver = 1").is_empty());
        assert_eq!(ranges("No::Ver::X = 1"), vec!["No::Ver"]);
        assert_eq!(ranges("No::Ver::X, a = 1"), vec!["No::Ver"]);
        assert_eq!(ranges("class No::Ver; end"), vec!["No::Ver"]);
        assert!(ranges("No:: Ver").is_empty());
        assert_eq!(ranges("x = {NIL:}"), vec!["NIL"]);
        assert_eq!(ranges("foo(NIL:)"), vec!["NIL"]);
    }

    #[test]
    fn to_f() {
        assert_eq!(string_to_f("2.4"), Some(2.4));
        assert_eq!(string_to_f("3"), Some(3.0));
        assert_eq!(string_to_f("3.0.1"), Some(3.0));
        assert_eq!(string_to_f("abc"), None);
        assert_eq!(string_to_f(""), None);
    }
}
