//! `Lint/UnexpectedBlockArity`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `block`/`numblock`/`itblock`
//! whose method name is a key of `Methods` and whose send has a receiver,
//! counts the block's positional parameters, and flags the whole block when
//! the count is below the configured arity. Parser-vs-Prism mapping:
//!
//! * The block = a Prism CallNode whose `block` is a BlockNode; the
//!   CallNode's location spans the call and its block, as Parser's `block`
//!   expression does. Prism's SuperNode/ForwardingSuperNode/LambdaNode
//!   blocks are Parser blocks whose send has no receiver: never an offense.
//!   `node.receiver` is the call's receiver (`&.` included).
//! * `numblock` = a BlockNode with NumberedParametersNode; Parser's
//!   `children[1]` is its `maximum`. Below target Ruby 2.7 Parser reads
//!   `_1` as a plain name, so the block is `(args)` and counts 0.
//! * `itblock` = ItParametersNode, counting 1; below target Ruby 3.4 `it`
//!   is a plain name and the block is `(args)`, counting 0.
//! * `node.arguments.count` over `arg`/`optarg`/`mlhs` (RuboCop's builder
//!   emits no `procarg0`) = Prism's `requireds` (RequiredParameterNode or
//!   MultiTargetNode), `optionals` and `posts`. A `restarg` (`*a`, `*`) =
//!   a RestParameterNode in `rest`, which makes the count infinite; Prism's
//!   ImplicitRestNode (`|a,|`) has no Parser node. Keywords, `**kw`, `&b`
//!   and block-locals (`shadowarg`) are not counted.
//! * `Methods` is read as upstream reads it: `key?(name.to_s)`, so only
//!   string keys match. A non-hash `Methods`, or a string key whose value
//!   is not an integer (upstream then raises or formats differently), is
//!   left to the bridge.

use super::util::{BlockKind, block_kind, literal_block, offense};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Visit};

pub const COP_NAME: &str = "Lint/UnexpectedBlockArity";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnexpectedBlockArity),
    notes: "0 diffs: spec corpus (11), 10 real-repo dirs own/default config (18), \
            two Methods variants (13034 and 307 offenses; added keys, arity 0/1/3, \
            a symbol key), edge files at TargetRubyVersion 2.6/2.7/3.3/3.4 \
            (_1/_2/it, |a,|, |*|, mlhs, optarg, shadowarg, kwargs, &., no \
            receiver, nested); no autocorrect",
};

pub struct UnexpectedBlockArity;

pub struct Cfg {
    /// String keys of `Methods` with their arity.
    methods: Vec<(Vec<u8>, i64)>,
    /// Target Ruby >= 2.7: `_1` blocks are `numblock`s.
    numblock: bool,
    /// Target Ruby >= 3.4: `it` blocks are `itblock`s.
    itblock: bool,
}

impl super::NativeCop for UnexpectedBlockArity {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let Some(hash) = cop_config.get("Methods").and_then(Value::as_hash) else {
            return Err("Methods is not a hash".to_string());
        };
        let mut methods = vec![];
        for (k, v) in hash.iter() {
            let Value::Str(name) = k else { continue };
            let Value::Int(arity) = v else {
                return Err(format!("Methods[{name}] is not an integer"));
            };
            methods.push((name.as_bytes().to_vec(), *arity));
        }
        let version = config.target_ruby_version();
        Ok(Box::new(Cfg {
            methods,
            numblock: version >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'c> {
    cfg: &'c Cfg,
    offenses: Vec<Offense>,
}

/// Parser's positional-argument count (`None` = `Float::INFINITY`).
fn arg_count(cfg: &Cfg, block: &BlockNode<'_>) -> Option<i64> {
    let Some(params) = block.parameters() else {
        return Some(0);
    };
    match block_kind(block) {
        BlockKind::Numblock => {
            return Some(if cfg.numblock {
                params
                    .as_numbered_parameters_node()
                    .map_or(0, |n| i64::from(n.maximum()))
            } else {
                0
            });
        }
        BlockKind::Itblock => return Some(i64::from(cfg.itblock)),
        BlockKind::Block => {}
    }
    let Some(inner) = params
        .as_block_parameters_node()
        .and_then(|b| b.parameters())
    else {
        return Some(0);
    };
    if inner
        .rest()
        .is_some_and(|r| r.as_rest_parameter_node().is_some())
    {
        return None;
    }
    Some((inner.requireds().len() + inner.optionals().len() + inner.posts().len()) as i64)
}

impl Walker<'_> {
    fn on_block(&mut self, call: &CallNode<'_>, block: &BlockNode<'_>) {
        if call.receiver().is_none() {
            return;
        }
        let name = call.name();
        let name = name.as_slice();
        let Some(&(_, expected)) = self.cfg.methods.iter().find(|(m, _)| m == name) else {
            return;
        };
        let Some(actual) = arg_count(self.cfg, block) else {
            return;
        };
        if actual >= expected {
            return;
        }
        let loc = call.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!(
                "`{}` expects at least {expected} positional arguments, got {actual}.",
                String::from_utf8_lossy(name)
            ),
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(block) = literal_block(node) {
            self.on_block(node, &block);
        }
        ruby_prism::visit_call_node(self, node);
    }
}
