//! `Lint/RaiseException`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) handles every Parser `send` (not `csend`) of
//! `raise`/`fail` without a receiver, with one of two patterns:
//!
//! * `(send nil? {:raise :fail} $(const ${cbase nil?} :Exception) ...)`: the
//!   first argument is `Exception` or `::Exception`;
//! * `(send nil? {:raise :fail} (send $(const ${cbase nil?} :Exception) :new
//!   ...))`: the only argument is `Exception.new(...)`/`::Exception.new(...)`.
//!
//! It flags the const, unless it has no cbase and some ancestor `module`'s
//! identifier source is in `AllowedImplicitNamespaces`, and corrects it to
//! `StandardError` (`::StandardError` with a cbase). Parser-vs-Prism mapping:
//!
//! * `send nil? :raise` = a Prism CallNode named `raise`/`fail` without a
//!   receiver (a receiverless call cannot be a `csend`).
//! * `(const nil :Exception)` = ConstantReadNode `Exception`;
//!   `(const (cbase) :Exception)` = ConstantPathNode without a parent.
//!   `(begin (const ...))` (`raise (Exception)`) is a ParenthesesNode: no
//!   match, as upstream.
//! * Parser's arguments include a block-pass, which Prism keeps in `block`
//!   as a BlockArgumentNode: `raise Exception.new, &b` has two Parser
//!   arguments (no match), while `raise Exception, &b` still has the const
//!   first. A literal block (`raise(Exception.new) { }`) wraps the send in
//!   Parser and is not an argument.
//! * The inner `(send (const ..) :new ...)` is a CallNode named `new` whose
//!   receiver is that const, with a `.` or `::` operator (not `&.`, a
//!   `csend`) and no literal block (`Exception.new { }` is a Parser `block`
//!   node, not a `send`; a block-pass is just an argument).
//! * `node.parent` ancestors = the visitor's stack of enclosing ModuleNodes,
//!   pushed before the module's constant path is visited (Parser's module
//!   is the parent of its identifier too); `identifier.source` = the
//!   constant path's source. Only `module` counts, not `class`/`sclass`.
//! * `cop_config['AllowedImplicitNamespaces'] || []`: an Array matches
//!   string elements by equality, a String by substring (`String#include?`);
//!   any other value goes to the bridge.

use super::util::offense;
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Lint/RaiseException";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RaiseException),
    notes: "Verified: spec corpus, 5 repos own + default config, \
            AllowedImplicitNamespaces (default, custom lists, [], String substring), autocorrect a/A",
};

const MSG: &str = "Use `StandardError` over `Exception`.";

pub struct RaiseException;

enum Namespaces {
    /// An Array (or nil/false, as `[]`): string elements, matched exactly.
    List(Vec<Vec<u8>>),
    /// A String: `String#include?`, a substring match.
    Substring(Vec<u8>),
}

impl Namespaces {
    fn include(&self, namespace: &[u8]) -> bool {
        match self {
            Namespaces::List(l) => l.iter().any(|n| n == namespace),
            Namespaces::Substring(s) => {
                namespace.is_empty() || s.windows(namespace.len()).any(|w| w == namespace)
            }
        }
    }
}

pub struct Cfg {
    namespaces: Namespaces,
}

impl super::NativeCop for RaiseException {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let namespaces = match cop_config.get("AllowedImplicitNamespaces") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => Namespaces::List(vec![]),
            Some(Value::Array(a)) => Namespaces::List(
                a.iter()
                    .filter_map(|v| v.as_str().map(|s| s.as_bytes().to_vec()))
                    .collect(),
            ),
            Some(Value::Str(s)) => Namespaces::Substring(s.as_bytes().to_vec()),
            Some(_) => return Err("AllowedImplicitNamespaces is not an Array".to_string()),
        };
        Ok(Box::new(Cfg { namespaces }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        let mut w = Walker {
            cfg: self,
            modules: vec![],
            offenses: vec![],
        };
        for (id, call) in nodes.calls() {
            let name = call.name();
            if call.receiver().is_some() || !matches!(name.as_slice(), b"raise" | b"fail") {
                continue;
            }
            // The enclosing `module`s (the old walk's stack; only `any` reads it).
            w.modules.clear();
            w.modules.extend(nodes.ancestors(id).filter_map(|a| {
                nodes
                    .node(a)
                    .as_module_node()
                    .map(|m| m.constant_path().location().as_slice())
            }));
            w.on_send(&call);
        }
        w.offenses
    }
}

struct Walker<'c, 'pr> {
    cfg: &'c Cfg,
    /// Identifier sources of the enclosing `module`s.
    modules: Vec<&'pr [u8]>,
    offenses: Vec<Offense>,
}

/// `(const ${cbase nil?} :Exception)`: `Some(has_cbase)` when it matches.
fn exception_const(node: &Node<'_>) -> Option<bool> {
    if let Some(c) = node.as_constant_read_node() {
        return (c.name().as_slice() == b"Exception").then_some(false);
    }
    let p = node.as_constant_path_node()?;
    (p.parent().is_none() && p.name().is_some_and(|n| n.as_slice() == b"Exception")).then_some(true)
}

impl<'c, 'pr> Walker<'c, 'pr> {
    fn on_send(&mut self, call: &CallNode<'pr>) {
        let name = call.name();
        let name = name.as_slice();
        if call.receiver().is_some() || (name != b"raise" && name != b"fail") {
            return;
        }
        let args: Vec<Node<'pr>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        let block_pass = call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some());
        let Some(first) = args.first() else {
            return;
        };
        if let Some(cbase) = exception_const(first) {
            self.check(first, cbase);
            return;
        }
        if args.len() != 1 || block_pass {
            return;
        }
        let Some(inner) = first.as_call_node() else {
            return;
        };
        if inner.name().as_slice() != b"new"
            || inner.is_safe_navigation()
            || inner.block().is_some_and(|b| b.as_block_node().is_some())
        {
            return;
        }
        let Some(recv) = inner.receiver() else {
            return;
        };
        if let Some(cbase) = exception_const(&recv) {
            self.check(&recv, cbase);
        }
    }

    fn check(&mut self, exception_class: &Node<'pr>, cbase: bool) {
        if !cbase && self.modules.iter().any(|m| self.cfg.namespaces.include(m)) {
            return;
        }
        let loc = exception_class.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let prefer = if cbase {
            "::StandardError"
        } else {
            "StandardError"
        };
        let edit = Edit {
            begin,
            end,
            replacement: prefer.as_bytes().to_vec(),
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }
}
