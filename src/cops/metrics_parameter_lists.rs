//! `Metrics/ParameterLists`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks:
//!
//! * `on_def`/`on_defs` count the `optarg` children of the method's `args`
//!   (Prism: `ParametersNode#optionals`) and report the whole `def` node.
//! * `on_args` runs for every Parser `args` node: a `def`/`defs` parameter
//!   list (parentheses included), and a block's `|...|` (pipes included).
//!   Numbered-parameter and `it` blocks have no `args` node; a stabby lambda
//!   is `(block (send nil :lambda) (args ...))` in RuboCop's legacy AST, so
//!   it is exempt with every block whose call is named `lambda`
//!   (`BlockNode#lambda?` ignores receiver and arguments), `proc { }` and
//!   `Proc.new { }` (`Node#proc?`: without arguments, not `&.`).
//!   Every child but `blockarg` counts: `shadowarg` (block locals), `mlhs`,
//!   `restarg`, `kwrestarg`, `kwnilarg` and `forward_arg` (`...`) included;
//!   `kwarg`/`kwoptarg` only with `CountKeywordArgs`. Prism's implicit rest
//!   of `|a,|` is not a Parser argument.
//!   `initialize` (a `def`/`defs`, or a block whose call is named
//!   `initialize`) is exempt when its Parser parent is a `Struct.new`/
//!   `Data.define` `block` with empty `(args)`, i.e. when it is the block
//!   body's only statement (a body of two statements is a `begin`, so the
//!   method is checked; `rescue`/`ensure` bodies likewise).

use super::nodes::Kind;
use super::util::is_global_const;
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, BlockParametersNode, CallNode, DefNode, ParametersNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Metrics/ParameterLists";

pub const COP: super::Cop = super::Cop {
    native: Some(&ParameterLists),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (6), spec-suite difftest --only (14), 5 repos own+default (988), edge files at 2.7/3.3 parser_prism/3.4, Max/MaxOptionalParameters 0 x CountKeywordArgs true/false at 2.7/3.4/parser_prism, Max 2, default 3.4/parser_prism. Negative Max goes to the bridge; since #273 its whole-run abort (exit 2, same stdout) matches upstream on all 10 corpus variants (the stderr backtrace is shorter)",
};

pub struct ParameterLists;

impl super::NativeCop for ParameterLists {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // A negative `Max` reports empty parameter lists, which have no
        // source range in Parser; leave that to upstream.
        let max = match cop_config.int("Max") {
            Some(m) if m >= 0 => m,
            other => return Err(format!("unsupported Max {other:?}")),
        };
        let Some(max_optional) = cop_config.int("MaxOptionalParameters") else {
            return Err("unsupported MaxOptionalParameters".into());
        };
        let count_keyword_args = cop_config
            .get("CountKeywordArgs")
            .is_some_and(|v| v.truthy());
        Ok(Box::new(Configured {
            max,
            max_optional,
            count_keyword_args,
        }))
    }
}

struct Configured {
    max: i64,
    max_optional: i64,
    count_keyword_args: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut finder = Finder {
            cop: self,
            offenses: vec![],
            exempt_defs: HashSet::new(),
            exempt_blocks: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::DefNode, Kind::CallNode, Kind::BlockNode]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_def_node() {
                finder.on_def(&n);
            } else if let Some(n) = node.as_call_node() {
                finder.on_call(&n);
            } else if let Some(n) = node.as_block_node() {
                finder.on_block(&n);
            }
        }
        finder.offenses
    }
}

struct Finder<'a> {
    cop: &'a Configured,
    offenses: Vec<Offense>,
    /// Start offsets of `def`s whose `args` upstream skips (Struct/Data).
    exempt_defs: HashSet<usize>,
    /// Start offsets (`{`/`do`) of blocks whose `args` upstream skips.
    exempt_blocks: HashSet<usize>,
}

impl Finder<'_> {
    fn add(&mut self, message: String, begin: usize, end: usize) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Refactor,
            message,
            begin,
            end,
            ..Default::default()
        });
    }

    /// `args_count`: every Parser argument but the `blockarg`.
    fn params_count(&self, params: &ParametersNode<'_>) -> i64 {
        let mut n = params.requireds().iter().count()
            + params.optionals().iter().count()
            + params.posts().iter().count();
        if params
            .rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
        {
            n += 1;
        }
        if self.cop.count_keyword_args {
            n += params.keywords().iter().count();
        }
        if params.keyword_rest().is_some() {
            n += 1;
        }
        n as i64
    }

    fn check_args(&mut self, count: i64, begin: usize, end: usize) {
        if count > self.cop.max {
            let max = self.cop.max;
            self.add(
                format!("Avoid parameter lists longer than {max} parameters. [{count}/{max}]"),
                begin,
                end,
            );
        }
    }

    fn check_block_params(&mut self, bp: &BlockParametersNode<'_>) {
        let mut count = bp.locals().iter().count() as i64;
        if let Some(p) = bp.parameters() {
            count += self.params_count(&p);
        }
        let loc = bp.location();
        let (begin, end) = match (bp.opening_loc(), bp.closing_loc()) {
            (Some(o), Some(c)) => (o.start() as usize, c.end() as usize),
            _ => (loc.start() as usize, loc.end() as usize),
        };
        self.check_args(count, begin, end);
    }

    /// The Struct/Data exemption: the block body's only statement, when it
    /// is an `initialize` def or an `initialize` call with a block.
    fn mark_struct_initialize(&mut self, block: &BlockNode<'_>) {
        let Some(body) = block.body() else { return };
        let Some(stmts) = body.as_statements_node() else {
            return;
        };
        let list = stmts.body();
        let mut iter = list.iter();
        let (Some(only), None) = (iter.next(), iter.next()) else {
            return;
        };
        if let Some(def) = only.as_def_node() {
            if def.name().as_slice() == b"initialize" {
                self.exempt_defs.insert(def.location().start() as usize);
            }
            return;
        }
        let Some(call) = only.as_call_node() else {
            return;
        };
        if call.name().as_slice() != b"initialize" {
            return;
        }
        if let Some(b) = call.block().and_then(|b| b.as_block_node()) {
            self.exempt_blocks.insert(b.location().start() as usize);
        }
    }
}

/// `(block (send (const {nil? cbase} :Struct) :new ...) (args) ...)` and
/// the `Data.define` twin.
fn struct_new_or_data_define_block(call: &CallNode<'_>, block: &BlockNode<'_>) -> bool {
    if call.is_safe_navigation() {
        return false;
    }
    let Some(recv) = call.receiver() else {
        return false;
    };
    let send = match call.name().as_slice() {
        b"new" => is_global_const(&recv, &[b"Struct"]),
        b"define" => is_global_const(&recv, &[b"Data"]),
        _ => false,
    };
    if !send {
        return false;
    }
    match block.parameters() {
        None => true,
        Some(p) => p.as_block_parameters_node().is_some_and(|bp| {
            bp.locals().iter().next().is_none() && bp.parameters().is_none_or(|p| empty_params(&p))
        }),
    }
}

fn empty_params(p: &ParametersNode<'_>) -> bool {
    p.requireds().iter().next().is_none()
        && p.optionals().iter().next().is_none()
        && p.rest().is_none()
        && p.posts().iter().next().is_none()
        && p.keywords().iter().next().is_none()
        && p.keyword_rest().is_none()
        && p.block().is_none()
}

/// `lambda_or_proc?` on the block: `BlockNode#lambda?` (the call is named
/// `lambda`, whatever its receiver and arguments), or `Node#proc?`:
/// `proc { }`, `Proc.new { }` (without arguments, not `&.`).
fn lambda_or_proc(call: &CallNode<'_>) -> bool {
    let name = call.name().as_slice();
    if name == b"lambda" {
        return true;
    }
    if call.arguments().is_some() {
        return false;
    }
    match call.receiver() {
        None => name == b"proc",
        Some(r) => !call.is_safe_navigation() && name == b"new" && is_global_const(&r, &[b"Proc"]),
    }
}

impl Finder<'_> {
    fn on_def<'pr>(&mut self, node: &DefNode<'pr>) {
        let loc = node.location();
        let params = node.parameters();
        let optargs = params.as_ref().map_or(0, |p| p.optionals().iter().count()) as i64;
        if optargs > self.cop.max_optional {
            let max = self.cop.max_optional;
            self.add(
                format!("Method has too many optional parameters. [{optargs}/{max}]"),
                loc.start() as usize,
                loc.end() as usize,
            );
        }
        if !self.exempt_defs.contains(&(loc.start() as usize)) {
            let count = params.as_ref().map_or(0, |p| self.params_count(p));
            if count > 0 {
                let (begin, end) = match (node.lparen_loc(), node.rparen_loc()) {
                    (Some(l), Some(r)) => (l.start() as usize, r.end() as usize),
                    _ => {
                        let p = params.as_ref().expect("counted parameters").location();
                        (p.start() as usize, p.end() as usize)
                    }
                };
                self.check_args(count, begin, end);
            }
        }
    }

    fn on_call<'pr>(&mut self, node: &CallNode<'pr>) {
        if let Some(block) = node.block().and_then(|b| b.as_block_node()) {
            if lambda_or_proc(node) {
                self.exempt_blocks.insert(block.location().start() as usize);
            } else if struct_new_or_data_define_block(node, &block) {
                self.mark_struct_initialize(&block);
            }
        }
    }

    fn on_block<'pr>(&mut self, node: &BlockNode<'pr>) {
        let exempt = self
            .exempt_blocks
            .contains(&(node.location().start() as usize));
        if let Some(bp) = node.parameters().and_then(|p| p.as_block_parameters_node())
            && !exempt
        {
            self.check_block_params(&bp);
        }
    }

    // A stabby lambda is `(block (send nil :lambda) (args ...))` upstream:
    // exempt, like `lambda { }`. The default walk visits its body.
}
