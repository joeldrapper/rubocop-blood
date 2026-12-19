//! `Security/JSONLoad`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (no `csend` alias):
//!
//! ```text
//! (send (const {nil? cbase} :JSON) ${:load :restore}
//!   { _ hash
//!   | ... !`(pair (sym :create_additions) _) })
//! ```
//!
//! and reports the selector with ``Prefer `JSON.parse` over `JSON.<method>`.``,
//! correcting it by `corrector.replace(node.loc.selector, 'parse')` (unsafe).
//! There is no configuration.
//!
//! Parser shapes over Prism:
//!
//! * The only Parser `send` named `load`/`restore` with a `JSON` receiver is
//!   a non-safe-navigation `CallNode` (`.` or `::`); a literal block does not
//!   matter (Parser's `block` wraps the `send`, whose children leave the
//!   block out). Op-assigns and multiple-assignment targets give
//!   argument-less or `=`-suffixed sends, which never match.
//! * The receiver is a `ConstantReadNode` or a parentless `ConstantPathNode`.
//! * Arguments are Parser's: Prism's arguments plus a `&blk` block argument.
//! * `_ hash`: exactly two arguments, the second a Parser `hash`, i.e. a
//!   `HashNode` or a `KeywordHashNode` (keyword arguments, `**opts`).
//! * `... !`(...)`: at least one argument, and the last one (a `&blk` too)
//!   holds no `pair` with a `sym` key `:create_additions` anywhere in its
//!   subtree (the descend operator includes the node itself). A Parser
//!   `pair` is a Prism `AssocNode` (in hashes, keyword arguments and hash
//!   patterns), except a hash pattern's `key:` shorthand (an `ImplicitNode`
//!   around a `LocalVariableTargetNode`), which Parser gives as `match_var`.
//!   The key is a `SymbolNode` whose unescaped value is `create_additions`
//!   (`create_additions:`, `"create_additions":`, `:create_additions =>`);
//!   an interpolated symbol is a `dsym` and a string key a `str`.
//! * No arguments at all never match.

use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{AssocNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Security/JSONLoad";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&JsonLoad),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), -a/-A difftests \
            (corpus + spec mini corpus), fixtures at TargetRubyVersion 2.6/3.4 with -a/-A and \
            SafeAutoCorrect true/Enabled false: ::JSON/JSON::load/Foo::JSON, csend, &blk, splats, \
            **opts, forwarding, shorthand/string/quoted/%s/dsym keys, nested pairs, hash patterns \
            (key:, \"key\":), lambdas/blocks, dstr/xstr/heredoc args, directives, CRLF, ISO-8859-1",
};

pub struct JsonLoad;

struct Cfg;

impl super::NativeCop for JsonLoad {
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        w.walk(file.nodes());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// Parser's arguments of the `send`: Prism's plus a `&blk`.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut out: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    out.extend(
        call.block()
            .filter(|b| b.as_block_argument_node().is_some()),
    );
    out
}

/// A Parser `hash` node.
fn is_hash(node: &Node<'_>) -> bool {
    node.as_hash_node().is_some() || node.as_keyword_hash_node().is_some()
}

/// Searches a subtree for `(pair (sym :create_additions) _)`.
struct PairSearch {
    found: bool,
}

impl<'pr> Visit<'pr> for PairSearch {
    fn visit_assoc_node(&mut self, node: &AssocNode<'pr>) {
        // A hash pattern's `key:` is Parser's `match_var`, not a `pair`.
        let match_var = node
            .value()
            .as_implicit_node()
            .is_some_and(|i| i.value().as_local_variable_target_node().is_some());
        if !match_var
            && node
                .key()
                .as_symbol_node()
                .is_some_and(|s| s.unescaped() == b"create_additions")
        {
            self.found = true;
            return;
        }
        ruby_prism::visit_assoc_node(self, node);
    }
}

fn has_create_additions(node: &Node<'_>) -> bool {
    let mut s = PairSearch { found: false };
    s.visit(node);
    s.found
}

fn insecure(call: &CallNode<'_>) -> bool {
    if call.is_safe_navigation()
        || !matches!(call.name().as_slice(), b"load" | b"restore")
        || !call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"JSON"]))
    {
        return false;
    }
    let args = parser_args(call);
    let Some(last) = args.last() else {
        return false;
    };
    (args.len() == 2 && is_hash(last)) || !has_create_additions(last)
}

impl Walker {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        for (_, node) in nodes.of(super::nodes::Kind::CallNode) {
            self.at_call(&node.as_call_node().unwrap());
        }
    }

    fn at_call(&mut self, node: &CallNode<'_>) {
        if insecure(node)
            && let Some(sel) = node.message_loc()
        {
            let msg = format!(
                "Prefer `JSON.parse` over `JSON.{}`.",
                String::from_utf8_lossy(node.name().as_slice())
            );
            let (b, e) = (sel.start() as usize, sel.end() as usize);
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                msg,
                b,
                e,
                Some(vec![Edit {
                    begin: b,
                    end: e,
                    replacement: b"parse".to_vec(),
                    replacement_json: None,
                }]),
            ));
        }
    }
}
