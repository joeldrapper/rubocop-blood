//! `Lint/UselessRescue`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `rescue` node and flags its
//! last `resbody` when that body only reraises: a single receiverless `raise`
//! `send` with no arguments, or with one argument whose source is the
//! exception variable's source, `$!` or `$ERROR_INFO`. It skips a `resbody`
//! whose exception variable is read (by source) in the nearest enclosing
//! `ensure`'s branch. Parser-vs-Prism mapping:
//!
//! * `rescue` = a Prism BeginNode with a `rescue_clause` (explicit `begin`,
//!   or the implicit one of a `def`/block/class/lambda body), or a
//!   RescueModifierNode (`x rescue raise`, whose body is
//!   `rescue_expression`).
//! * `resbody_branches.last` = the last RescueNode of the `subsequent` chain.
//!   Its Parser range runs from the `rescue` keyword to the end of its body
//!   (the body is always present when the cop offends).
//! * The body is a single `send` only when the RescueNode has exactly one
//!   statement (several are a Parser `begin`; `(raise)` is a `begin` =
//!   ParenthesesNode) and it is a CallNode named `raise` without receiver.
//!   A literal block makes it a Parser `block`; a block-pass (`&blk`, Prism's
//!   BlockArgumentNode in `block`) is one more Parser argument whose source
//!   never matches, so any block means no offense.
//! * `exception_variable` = RescueNode `reference` (its source); the first
//!   argument's source is its Prism location's slice.
//! * `ensure` ancestor = a Prism BeginNode with an `ensure_clause`: Parser's
//!   `ensure` node wraps the body, the rescue and the ensure branch, so every
//!   rescue anywhere inside that BeginNode has it as an ancestor (nested
//!   scopes do not stop `each_ancestor`). Its `branch` is the ensure
//!   clause's statements: one statement is the node itself (and
//!   `each_descendant` excludes it, so an ensure body that is just `e` does
//!   not count, as upstream), several are a `begin` whose descendants are
//!   all of them.
//! * Parser `lvar` = LocalVariableReadNode (also inside ImplicitNode of
//!   `{e:}`, PinnedVariableNode, receivers of operator writes), and
//!   ItLocalVariableReadNode (`lvar :it`). Its source is the variable name
//!   (Prism's location for the `{e:}` shorthand includes the colon, so the
//!   name is compared). Operator/or/and writes (`e += 1`) are `lvasgn`
//!   targets in Parser, not `lvar`s.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BeginNode, ItLocalVariableReadNode, LocalVariableReadNode, Node, StatementsNode, Visit,
};

pub const COP_NAME: &str = "Lint/UselessRescue";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessRescue),
    notes: "0 diffs: spec corpus (5), 5 real repos own and default config (2), and \
            ensure/modifier/block-pass/`{e:}`/`it` edge cases on Ruby 2.7 and 3.4. \
            No config options; upstream does not autocorrect.",
};

const MSG: &str = "Useless `rescue` detected.";

pub struct UselessRescue;

pub struct Cfg;

impl super::NativeCop for UselessRescue {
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
            offenses: vec![],
            ensures: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::BeginNode, Kind::RescueModifierNode]) {
            let node = nodes.node(id);
            // The old walk's stack of ensure branches: the innermost `begin`
            // (this one included) with an `ensure` clause.
            w.ensures.clear();
            if let Some(e) = std::iter::once(id)
                .chain(nodes.ancestors(id))
                .find_map(|a| nodes.node(a).as_begin_node()?.ensure_clause())
            {
                w.ensures.push(e.statements());
            }
            match node.as_begin_node() {
                Some(b) => w.on_begin(&b),
                None => {
                    let m = node.as_rescue_modifier_node().unwrap();
                    w.on_rescue(
                        m.keyword_loc().start() as usize,
                        None,
                        &[m.rescue_expression()],
                    );
                }
            }
        }
        w.offenses
    }
}

struct Walker<'pr> {
    offenses: Vec<Offense>,
    /// The branches of the enclosing Parser `ensure` nodes, innermost last
    /// (`None`: an empty ensure branch).
    ensures: Vec<Option<StatementsNode<'pr>>>,
}

impl<'pr> Walker<'pr> {
    fn on_begin(&mut self, node: &BeginNode<'pr>) {
        if let Some(mut last) = node.rescue_clause() {
            while let Some(next) = last.subsequent() {
                last = next;
            }
            let body: Vec<Node<'pr>> = last
                .statements()
                .map(|s| s.body().iter().collect())
                .unwrap_or_default();
            self.on_rescue(last.keyword_loc().start() as usize, last.reference(), &body);
        }
    }

    fn on_rescue(
        &mut self,
        keyword_start: usize,
        reference: Option<Node<'pr>>,
        body: &[Node<'pr>],
    ) {
        if !self.only_reraising(reference.as_ref(), body) {
            return;
        }
        let begin = keyword_start;
        let end = body[0].location().end() as usize;
        if !self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    fn only_reraising(&self, reference: Option<&Node<'pr>>, body: &[Node<'pr>]) -> bool {
        if reference.is_some_and(|var| self.use_exception_variable_in_ensure(var)) {
            return false;
        }
        let [body] = body else { return false };
        let Some(call) = body.as_call_node() else {
            return false;
        };
        if call.name().as_slice() != b"raise" || call.receiver().is_some() || call.block().is_some()
        {
            return false;
        }
        let Some(args) = call.arguments() else {
            return true;
        };
        let args: Vec<Node<'pr>> = args.arguments().iter().collect();
        if args.len() > 1 {
            return false;
        }
        let Some(first) = args.first() else {
            return true;
        };
        let name = first.location().as_slice();
        reference.is_some_and(|v| v.location().as_slice() == name)
            || name == b"$!"
            || name == b"$ERROR_INFO"
    }

    fn use_exception_variable_in_ensure(&self, var: &Node<'pr>) -> bool {
        let Some(Some(branch)) = self.ensures.last() else {
            return false;
        };
        let name = var.location().as_slice();
        let stmts: Vec<Node<'pr>> = branch.body().iter().collect();
        // A lone statement is Parser's branch itself; `each_descendant`
        // excludes it.
        if let [only] = stmts.as_slice()
            && lvar_name(only).is_some()
        {
            return false;
        }
        let mut finder = LvarFinder { name, found: false };
        for s in &stmts {
            finder.visit(s);
            if finder.found {
                return true;
            }
        }
        false
    }
}

fn lvar_name<'a>(node: &'a Node<'_>) -> Option<&'a [u8]> {
    if let Some(l) = node.as_local_variable_read_node() {
        Some(l.name().as_slice())
    } else if node.as_it_local_variable_read_node().is_some() {
        Some(b"it")
    } else {
        None
    }
}

struct LvarFinder<'n> {
    name: &'n [u8],
    found: bool,
}

impl<'pr> Visit<'pr> for LvarFinder<'_> {
    fn visit_local_variable_read_node(&mut self, node: &LocalVariableReadNode<'pr>) {
        if node.name().as_slice() == self.name {
            self.found = true;
        }
    }

    fn visit_it_local_variable_read_node(&mut self, _node: &ItLocalVariableReadNode<'pr>) {
        if self.name == b"it" {
            self.found = true;
        }
    }
}
