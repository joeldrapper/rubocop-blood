//! `Style/OptionHash`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_args`, on the Parser
//! gem's AST. An `args` node is a child of a `def`/`defs` (Prism's
//! `DefNode`) or of a `block` (Prism's `BlockNode` under a `CallNode`, and
//! `LambdaNode` for `->`); `numblock`/`itblock` have no `args` node, and
//! neither do Prism's `NumberedParametersNode`/`ItParametersNode`.
//!
//! * `option_hash`: `(args ... $(optarg [#suspicious_name? _] (hash)))`,
//!   so the *last* child of `args` must be an `optarg` whose default is an
//!   empty hash literal (Prism `HashNode` without elements; `({})` is a
//!   Parser `begin`, Prism `ParenthesesNode`). Parser orders the children as
//!   Prism's `ParametersNode` fields (requireds, optionals, rest, posts,
//!   keywords, keyword rest incl. `...`, block), then a block's
//!   `BlockParametersNode#locals` (`shadowarg`s), so the last optional is
//!   last only when every later field is empty.
//! * `node.parent.method_name`: the `def`'s name, the block's call's
//!   name, or `lambda` for `->` (`LambdaNode#method_name`).
//! * `super_used?`: `node.parent.each_node(:zsuper, :super)` walks the
//!   whole `def`/`block` (for a block that includes its call's receiver and
//!   arguments, i.e. Prism's whole `CallNode`). Prism's `SuperNode` and
//!   `ForwardingSuperNode` are `super`/`zsuper`. A block attached to
//!   `super` therefore never registers.
//! * The offense covers the `optarg` (name through default), Prism's
//!   `OptionalParameterNode` location. No corrector.
//!
//! The checks are pure, so they run cheapest first (shape, allowlist,
//! `super`), which gives the same offenses as upstream's order.

use super::nodes::Kind;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockParametersNode, ForwardingSuperNode, Node, OptionalParameterNode, ParametersNode,
    SuperNode, Visit,
};

pub const COP_NAME: &str = "Style/OptionHash";
pub const COP: super::Cop = super::Cop {
    native: Some(&OptionHash),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 repos default config, SuspiciousParamNames/Allowlist variants (lists, strings, nil, non-string items, Ruby 2.7/3.3/3.4), edge files; no autocorrect",
};

const MSG: &str = "Prefer keyword arguments to options hashes.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct OptionHash;

impl super::NativeCop for OptionHash {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `suspicious_name?`: `cop_config.key?('SuspiciousParamNames') &&
        // cop_config['SuspiciousParamNames'].include?(arg_name.to_s)`.
        let suspicious = match cop_config.get("SuspiciousParamNames") {
            None => Names::None,
            Some(v) => Names::from_value(v)?,
        };
        // `allowlist`: `cop_config['Allowlist'] || []`, then `include?`.
        let allowlist = match cop_config.get("Allowlist") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => Names::None,
            Some(v) => Names::from_value(v)?,
        };
        Ok(Box::new(Configured {
            suspicious,
            allowlist,
        }))
    }
}

/// A configured name list and how `include?(name)` behaves on it.
enum Names {
    /// Absent (or `[]`): nothing matches.
    None,
    /// `Array#include?`: `==`, which only a string element satisfies.
    List(Vec<String>),
    /// `String#include?`: a substring test.
    Substring(String),
}

impl Names {
    /// Anything else (`nil`, a hash, a number) raises or behaves oddly
    /// upstream; the bridge reproduces that.
    fn from_value(v: &Value) -> Result<Names, String> {
        match v {
            Value::Array(items) => Ok(Names::List(
                items
                    .iter()
                    .filter_map(|v| v.as_str().map(str::to_string))
                    .collect(),
            )),
            Value::Str(s) => Ok(Names::Substring(s.clone())),
            _ => Err("unsupported name list".into()),
        }
    }

    fn include(&self, name: &str) -> bool {
        match self {
            Names::None => false,
            Names::List(list) => list.iter().any(|s| s == name),
            Names::Substring(s) => s.contains(name),
        }
    }
}

struct Configured {
    suspicious: Names,
    allowlist: Names,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::DefNode, Kind::CallNode, Kind::LambdaNode]) {
            v.on_node(nodes.node(id));
        }
        v.offenses
    }
}

struct Checker<'a> {
    cfg: &'a Configured,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `on_args`: `params` belongs to a def/block whose `method_name` is
    /// `method_name` and whose whole node is `parent`.
    fn on_args(
        &mut self,
        params: Option<ParametersNode<'_>>,
        locals_empty: bool,
        method_name: &[u8],
        parent: &Node<'_>,
    ) {
        // `option_hash`.
        let Some(options) = params.and_then(|p| last_optarg(&p, locals_empty)) else {
            return;
        };
        if !self
            .cfg
            .suspicious
            .include(&String::from_utf8_lossy(options.name().as_slice()))
        {
            return;
        }
        if !options
            .value()
            .as_hash_node()
            .is_some_and(|h| h.elements().iter().next().is_none())
        {
            return;
        }
        // `allowlist.include?(node.parent.method_name.to_s)`.
        if self
            .cfg
            .allowlist
            .include(&String::from_utf8_lossy(method_name))
        {
            return;
        }
        // `super_used?`.
        let mut finder = SuperFinder { found: false };
        finder.visit(parent);
        if finder.found {
            return;
        }
        let loc = options.location();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            ..Default::default()
        });
    }

    /// `on_args` for a block's or lambda's parameters (`|...|`/`(...)`).
    fn on_block_params(&mut self, params: Option<Node<'_>>, method_name: &[u8], parent: &Node<'_>) {
        let Some(bp) = params.as_ref().and_then(Node::as_block_parameters_node) else {
            return;
        };
        let locals_empty = locals_empty(&bp);
        self.on_args(bp.parameters(), locals_empty, method_name, parent);
    }
}

fn locals_empty(bp: &BlockParametersNode<'_>) -> bool {
    bp.locals().iter().next().is_none()
}

/// The `optarg` that is the last child of Parser's `args`, if it is one.
fn last_optarg<'pr>(
    p: &ParametersNode<'pr>,
    locals_empty: bool,
) -> Option<OptionalParameterNode<'pr>> {
    if !locals_empty
        || p.block().is_some()
        || p.keyword_rest().is_some()
        || p.keywords().iter().next().is_some()
        || p.posts().iter().next().is_some()
        || p.rest().is_some()
    {
        return None;
    }
    p.optionals().iter().last()?.as_optional_parameter_node()
}

/// `node.parent.each_node(:zsuper, :super).any?`.
struct SuperFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for SuperFinder {
    fn visit_super_node(&mut self, _node: &SuperNode<'pr>) {
        self.found = true;
    }

    fn visit_forwarding_super_node(&mut self, _node: &ForwardingSuperNode<'pr>) {
        self.found = true;
    }
}

impl Checker<'_> {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'_>) {
        if let Some(node) = n.as_def_node() {
            self.on_args(
                node.parameters(),
                true,
                node.name().as_slice(),
                &node.as_node(),
            );
        } else if let Some(node) = n.as_call_node() {
            if let Some(block) = node.block().and_then(|b| b.as_block_node()) {
                self.on_block_params(block.parameters(), node.name().as_slice(), &node.as_node());
            }
        } else if let Some(node) = n.as_lambda_node() {
            self.on_block_params(node.parameters(), b"lambda", &node.as_node());
        }
    }

    // A block on `super`/`zsuper` always contains a `super`: no offense.
}
