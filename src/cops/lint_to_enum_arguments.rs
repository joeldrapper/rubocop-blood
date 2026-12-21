//! `Lint/ToEnumArguments`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send` (not `csend`) of
//! `to_enum`/`enum_for` with a `nil` or `self` receiver and at least one
//! argument, inside a `def`/`defs`. When the first argument names the
//! nearest enclosing method (`__method__`, `__callee__` or `:name`) and the
//! remaining arguments do not pass the method's parameters back, it flags
//! the whole send. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode without safe navigation; its receiver is
//!   absent or a SelfNode. The offense covers the Parser `send` (no literal
//!   block): `util::send_range`.
//! * `each_ancestor(:any_def).first` = the innermost DefNode being visited
//!   (receiver, parameters and body all lie inside it in both ASTs).
//! * Parser's send arguments = Prism's `arguments()` followed by a
//!   BlockArgumentNode in `block()` (`block_pass`, last).
//! * `(send nil? {:__method__ :__callee__})` = a receiverless CallNode with
//!   no arguments and no block; `(sym %1)` = a SymbolNode whose unescaped
//!   value is the def's name.
//! * Parser's `def.arguments` in source order = Prism's ParametersNode
//!   `requireds` (RequiredParameterNode = `arg`, MultiTargetNode = `mlhs`),
//!   `optionals` (`optarg`), `rest` (RestParameterNode = `restarg`),
//!   `posts`, `keywords` (RequiredKeywordParameterNode = `kwarg`,
//!   OptionalKeywordParameterNode = `kwoptarg`), `keyword_rest`
//!   (KeywordRestParameterNode = `kwrestarg`, NoKeywordsParameterNode =
//!   `kwnilarg`, ForwardingParameterNode = `forward_arg`), `block`
//!   (`blockarg`, skipped). `mlhs` and `kwnilarg` match nothing, as in
//!   upstream's `case`.
//! * `hash` = HashNode (braces) or KeywordHashNode (no braces: the only
//!   `keyword_hash_argument?`); `pair` = AssocNode, `kwsplat` /
//!   `forwarded_kwrestarg` = AssocSplatNode. An omitted pair value (`x:`)
//!   is an ImplicitNode around the local variable read Parser reports.
//! * `splat` / `forwarded_restarg` = SplatNode; `forwarded_args` =
//!   ForwardingArgumentsNode.
//! * `source` comparisons use the Prism node's location, which equals
//!   Parser's expression for every node that can equal a parameter's source.

use super::nodes::Kind;
use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, DefNode, Node};

pub const COP_NAME: &str = "Lint/ToEnumArguments";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ToEnumArguments),
    notes: "Spec corpus and rails/mastodon/discourse/sinatra/rubocop-rspec (own and default config) with 0 diffs; no options.",
};

const MSG: &str = "Ensure you correctly provided all the arguments.";

pub struct ToEnumArguments;

pub struct Cfg;

impl super::NativeCop for ToEnumArguments {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            defs: vec![],
            offenses: vec![],
        };
        // The old walk's def stack: only its innermost entry was read, and
        // `on_send` returns early unless the call is `to_enum`/`enum_for`.
        let nodes = file.nodes();
        let mut cached: Option<u32> = None;
        for (id, call) in nodes.calls() {
            if !matches!(call.name().as_slice(), b"to_enum" | b"enum_for") {
                continue;
            }
            let def = nodes
                .ancestors(id)
                .find(|&a| nodes.kind(a) == Kind::DefNode);
            if def != cached {
                cached = def;
                w.defs.clear();
                if let Some(d) = def {
                    let d = nodes.node(d).as_def_node().unwrap();
                    w.defs.push((d.name().as_slice().to_vec(), def_params(&d)));
                }
            }
            w.on_send(&call);
        }
        w.offenses
    }
}

struct Walker<'a, 'pr> {
    src: &'a [u8],
    defs: Vec<(Vec<u8>, Vec<Param<'pr>>)>,
    offenses: Vec<Offense>,
}

/// One Parser def argument.
enum Param<'pr> {
    Arg(Node<'pr>),
    Optarg(Vec<u8>),
    Restarg(Node<'pr>),
    Kwarg(Vec<u8>),
    Kwrestarg(Node<'pr>),
    ForwardArg,
    /// `mlhs`, `kwnilarg`: no `when` branch matches.
    Other,
}

fn def_params<'pr>(def: &DefNode<'pr>) -> Vec<Param<'pr>> {
    let mut out = vec![];
    let Some(p) = def.parameters() else {
        return out;
    };
    let positional = |n: Node<'pr>| {
        if n.as_required_parameter_node().is_some() {
            Param::Arg(n)
        } else {
            Param::Other
        }
    };
    for n in p.requireds().iter() {
        out.push(positional(n));
    }
    for n in p.optionals().iter() {
        let name = n
            .as_optional_parameter_node()
            .map(|o| o.name().as_slice().to_vec())
            .unwrap_or_default();
        out.push(Param::Optarg(name));
    }
    if let Some(r) = p.rest() {
        if r.as_rest_parameter_node().is_some() {
            out.push(Param::Restarg(r));
        } else {
            out.push(Param::Other);
        }
    }
    for n in p.posts().iter() {
        out.push(positional(n));
    }
    for n in p.keywords().iter() {
        if let Some(k) = n.as_required_keyword_parameter_node() {
            out.push(Param::Kwarg(k.name().as_slice().to_vec()));
        } else if let Some(k) = n.as_optional_keyword_parameter_node() {
            out.push(Param::Kwarg(k.name().as_slice().to_vec()));
        } else {
            out.push(Param::Other);
        }
    }
    if let Some(k) = p.keyword_rest() {
        if k.as_keyword_rest_parameter_node().is_some() {
            out.push(Param::Kwrestarg(k));
        } else if k.as_forwarding_parameter_node().is_some() {
            out.push(Param::ForwardArg);
        } else {
            out.push(Param::Other);
        }
    }
    out
}

fn hash_elements<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    if let Some(h) = node.as_hash_node() {
        Some(h.elements().iter().collect())
    } else {
        node.as_keyword_hash_node()
            .map(|h| h.elements().iter().collect())
    }
}

fn sym_value(node: &Node<'_>) -> Option<Vec<u8>> {
    node.as_symbol_node().map(|s| s.unescaped().to_vec())
}

impl<'a, 'pr> Walker<'a, 'pr> {
    fn source(&self, node: &Node<'_>) -> &'a [u8] {
        let l = node.location();
        &self.src[l.start() as usize..l.end() as usize]
    }

    fn on_send(&mut self, call: &CallNode<'pr>) {
        let Some((def_name, params)) = self.defs.last() else {
            return;
        };
        let name = call.name();
        let name = name.as_slice();
        if name != b"to_enum" && name != b"enum_for" {
            return;
        }
        if call.is_safe_navigation() || call.receiver().is_some_and(|r| r.as_self_node().is_none())
        {
            return;
        }
        let mut args: Vec<Node<'pr>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            args.push(b);
        }
        if args.is_empty() {
            return;
        }
        let method_node = args.remove(0);
        if !method_name(&method_node, def_name) || self.arguments_match(&args, params) {
            return;
        }
        let (b, e) = send_range(call);
        if !self.offenses.iter().any(|o| o.begin == b && o.end == e) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                b,
                e,
                None,
            ));
        }
    }

    fn arguments_match(&self, args: &[Node<'pr>], params: &[Param<'pr>]) -> bool {
        let mut index = 0;
        let all_present = params.iter().all(|p| {
            let send_arg = args.get(index);
            if matches!(p, Param::Arg(_) | Param::Restarg(_) | Param::Optarg(_)) {
                index += 1;
            }
            send_arg.is_some_and(|a| self.argument_match(a, p))
        });
        all_present
            && !extra_positional_arguments(args, params)
            && !extra_keyword_arguments(args, params)
    }

    fn argument_match(&self, send_arg: &Node<'pr>, param: &Param<'pr>) -> bool {
        match param {
            Param::Arg(d) | Param::Restarg(d) => self.source(send_arg) == self.source(d),
            Param::Optarg(name) => self.source(send_arg) == name.as_slice(),
            Param::Kwarg(name) => send_arg
                .as_keyword_hash_node()
                .is_some_and(|h| h.elements().iter().any(|e| passing_keyword_arg(&e, name))),
            Param::Kwrestarg(d) => send_arg.as_keyword_hash_node().is_some_and(|h| {
                h.elements()
                    .iter()
                    .any(|e| e.as_assoc_splat_node().is_some() && self.source(&e) == self.source(d))
            }),
            Param::ForwardArg => send_arg.as_forwarding_arguments_node().is_some(),
            Param::Other => false,
        }
    }
}

/// `{(send nil? {:__method__ :__callee__}) (sym %1)}`
fn method_name(node: &Node<'_>, def_name: &[u8]) -> bool {
    if let Some(c) = node.as_call_node() {
        let n = c.name();
        return c.receiver().is_none()
            && c.arguments().is_none()
            && c.block().is_none()
            && matches!(n.as_slice(), b"__method__" | b"__callee__");
    }
    sym_value(node).is_some_and(|v| v == def_name)
}

/// `(pair (sym %1) (lvar %1))`
fn passing_keyword_arg(node: &Node<'_>, name: &[u8]) -> bool {
    let Some(pair) = node.as_assoc_node() else {
        return false;
    };
    if sym_value(&pair.key()).is_none_or(|k| k != name) {
        return false;
    }
    let mut value = pair.value();
    if let Some(i) = value.as_implicit_node() {
        value = i.value();
    }
    value
        .as_local_variable_read_node()
        .is_some_and(|l| l.name().as_slice() == name)
}

fn extra_positional_arguments(args: &[Node<'_>], params: &[Param<'_>]) -> bool {
    let variadic = params
        .iter()
        .any(|p| matches!(p, Param::Restarg(_) | Param::ForwardArg));
    let expandable = args
        .iter()
        .any(|a| a.as_splat_node().is_some() || a.as_forwarding_arguments_node().is_some());
    if variadic || expandable {
        return false;
    }
    let passed = args
        .iter()
        .filter(|a| hash_elements(a).is_none() && a.as_block_argument_node().is_none())
        .count();
    let accepted = params
        .iter()
        .filter(|p| matches!(p, Param::Arg(_) | Param::Optarg(_)))
        .count();
    passed > accepted
}

fn extra_keyword_arguments(args: &[Node<'_>], params: &[Param<'_>]) -> bool {
    if params
        .iter()
        .any(|p| matches!(p, Param::Kwrestarg(_) | Param::ForwardArg))
    {
        return false;
    }
    let expandable = args.iter().any(|a| {
        a.as_forwarding_arguments_node().is_some()
            || hash_elements(a)
                .is_some_and(|els| els.iter().any(|e| e.as_assoc_splat_node().is_some()))
    });
    if expandable {
        return false;
    }
    let keywords: Vec<&[u8]> = params
        .iter()
        .filter_map(|p| match p {
            Param::Kwarg(n) => Some(n.as_slice()),
            _ => None,
        })
        .collect();
    args.iter()
        .filter_map(hash_elements)
        .flatten()
        .filter_map(|e| e.as_assoc_node().and_then(|p| sym_value(&p.key())))
        .any(|k| !keywords.contains(&k.as_slice()))
}
