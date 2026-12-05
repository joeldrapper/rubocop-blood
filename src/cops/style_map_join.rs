//! `Style/MapJoin`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend` (`RESTRICT_ON_SEND
//! = [:join]`) and tries four patterns on the `join` call, whose receiver
//! must be:
//!
//! * `(call _ {:map :collect} (block_pass (sym :to_s)))`: a `map`/`collect`
//!   call (any receiver, none included, `&.` too) whose only Parser argument
//!   is `&:to_s` (`&:"to_s"` and `&%s(to_s)` are the same `sym`). In Prism:
//!   no `arguments`, a `BlockArgumentNode` holding a `SymbolNode`.
//! * `(block (call _ {:map :collect}) (args (arg _x)) (send (lvar _x)
//!   :to_s))`: `_x` unifies, so the block's one plain parameter (`|x|`, or
//!   `|x,|`, whose implicit rest is no Parser node; not `|(x)|`, `|*x|`, a
//!   shadow argument, ...) must be the receiver of the lone body statement
//!   `x.to_s` (a `send`: not `x&.to_s`; no arguments, no block). The `map`
//!   call has no arguments.
//! * `(numblock (call _ {:map :collect}) 1 (send (lvar :_1) :to_s))`, only
//!   for Ruby >= 2.7 (older parsers read `_1` as a method call).
//! * `(itblock (call _ {:map :collect}) :it (send (lvar :it) :to_s))`, only
//!   for Ruby >= 3.4 under `parser_prism` (the Parser gem, at any target
//!   Ruby, and Prism below 3.4 read `it` as a method call and give the block
//!   no parameters, so nothing matches).
//!
//! `on_send` also runs on the `send` inside an `op_asgn`/`or_asgn`/
//! `and_asgn` (`a.map(&:to_s).join += 1`), which Prism keeps as
//! `CallOperatorWriteNode`/`CallOrWriteNode`/`CallAndWriteNode` with
//! `read_name` `join`; a multiple-assignment target is `join=` and never
//! matches.
//!
//! The offense is on the `map` selector; the message always says
//! `map(&:to_s)`/`collect(&:to_s)`, block forms included. The correction
//! (`corrector.replace(range, '')` only, so plain edits) removes, with a
//! receiver, from the receiver's end when it ends on a line before the
//! `map` dot (else from the dot) to the end of the `map` node (its block
//! included); without a receiver, from the start of the `map` node through
//! the `join` dot.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Location, Node, Visit};

use super::util::line0;

pub const COP_NAME: &str = "Style/MapJoin";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MapJoin),
    notes: "Verified against 1.92.3: 0 diffs (offenses, -a, -A) on spec corpus and full corpus (src+default); native without the bridge. Earlier: ~100 adversarial inputs at Ruby 2.6/3.3/3.4/4.0 and both parser engines (numblock by target Ruby; itblock only on parser_prism >= 3.4; `|x,|`; op-assign `join`; multiline receivers). Quirk kept: a receiver ending on an earlier line is cut from its end, so a comment between it and `.map` is removed too",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MapJoin;

#[derive(Debug, Clone)]
pub struct Cfg {
    /// Ruby >= 2.7: `_1` makes a `numblock`.
    numblock: bool,
    /// Ruby >= 3.4 with `parser_prism`: `it` makes an `itblock`
    /// (`parser_whitequark` never emits one).
    itblock: bool,
}

impl super::NativeCop for MapJoin {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let v = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: v >= 2.7,
            itblock: v >= 3.4 && config.parser_engine() == "parser_prism",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            source: file.source,
            cfg: self,
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.name().as_slice() == b"join" {
            if let Some(recv) = node.receiver() {
                self.on_join(recv, node.call_operator_loc());
            }
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if node.read_name().as_slice() == b"join" {
            if let Some(recv) = node.receiver() {
                self.on_join(recv, node.call_operator_loc());
            }
        }
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if node.read_name().as_slice() == b"join" {
            if let Some(recv) = node.receiver() {
                self.on_join(recv, node.call_operator_loc());
            }
        }
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if node.read_name().as_slice() == b"join" {
            if let Some(recv) = node.receiver() {
                self.on_join(recv, node.call_operator_loc());
            }
        }
        ruby_prism::visit_call_and_write_node(self, node);
    }
}

/// `(send (lvar name) :to_s)` as a block's whole body; `it` reads an
/// `ItLocalVariableReadNode` in Prism (`(lvar :it)` in Parser).
fn body_is_to_s(body: Option<Node<'_>>, name: Option<&[u8]>) -> bool {
    let Some(stmts) = body.and_then(|b| b.as_statements_node()) else {
        return false;
    };
    let stmts = stmts.body();
    if stmts.len() != 1 {
        return false;
    }
    let Some(call) = stmts.iter().next().and_then(|s| s.as_call_node()) else {
        return false;
    };
    if call.name().as_slice() != b"to_s"
        || call.is_safe_navigation()
        || call.arguments().is_some()
        || call.block().is_some()
    {
        return false;
    }
    let Some(recv) = call.receiver() else {
        return false;
    };
    match name {
        Some(name) => recv
            .as_local_variable_read_node()
            .is_some_and(|l| l.name().as_slice() == name),
        None => recv.as_it_local_variable_read_node().is_some(),
    }
}

impl Checker<'_> {
    /// The four patterns on a `join` call's receiver; `join_dot` is the
    /// `join` call's `loc.dot`.
    fn on_join(&mut self, recv: Node<'_>, join_dot: Option<Location<'_>>) {
        let Some(map) = recv.as_call_node() else {
            return;
        };
        let method = map.name().as_slice();
        if method != b"map" && method != b"collect" {
            return;
        }
        if map.arguments().is_some() {
            return;
        }
        let matched = match map.block() {
            Some(b) => {
                if let Some(arg) = b.as_block_argument_node() {
                    arg.expression()
                        .and_then(|e| e.as_symbol_node())
                        .is_some_and(|s| s.unescaped() == b"to_s")
                } else if let Some(block) = b.as_block_node() {
                    self.block_matches(&block)
                } else {
                    false
                }
            }
            None => false,
        };
        if !matched {
            return;
        }
        let Some(selector) = map.message_loc() else {
            return;
        };
        let map_loc = map.location();
        let (map_begin, map_end) = (map_loc.start() as usize, map_loc.end() as usize);
        let range = match map.receiver() {
            Some(receiver) => {
                let Some(dot) = map.call_operator_loc() else {
                    return;
                };
                let recv_end = receiver.location().end() as usize;
                let dot_begin = dot.start() as usize;
                // `receiver.last_line < map_send.loc.dot.line`.
                // (Parser's `last_line` is the line of `end_pos`.)
                let start = if line0(self.source, recv_end) < line0(self.source, dot_begin) {
                    recv_end
                } else {
                    dot_begin
                };
                (start, map_end)
            }
            None => {
                let Some(dot) = join_dot else {
                    return;
                };
                (map_begin, dot.end() as usize)
            }
        };
        let message = format!(
            "Remove redundant `{}(&:to_s)` before `join`.",
            String::from_utf8_lossy(method)
        );
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: selector.start() as usize,
            end: selector.end() as usize,
            correctable: true,
            edits: vec![Edit {
                begin: range.0,
                end: range.1,
                replacement: vec![],
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    fn block_matches(&self, block: &ruby_prism::BlockNode<'_>) -> bool {
        match block.parameters() {
            None => false,
            Some(p) => {
                if let Some(num) = p.as_numbered_parameters_node() {
                    self.cfg.numblock
                        && num.maximum() == 1
                        && body_is_to_s(block.body(), Some(b"_1"))
                } else if p.as_it_parameters_node().is_some() {
                    self.cfg.itblock && body_is_to_s(block.body(), None)
                } else if let Some(bp) = p.as_block_parameters_node() {
                    if bp.locals().iter().next().is_some() {
                        return false;
                    }
                    let Some(params) = bp.parameters() else {
                        return false;
                    };
                    let reqs = params.requireds();
                    if reqs.len() != 1
                        || params.optionals().iter().next().is_some()
                        || params
                            .rest()
                            .is_some_and(|r| r.as_implicit_rest_node().is_none())
                        || params.posts().iter().next().is_some()
                        || params.keywords().iter().next().is_some()
                        || params.keyword_rest().is_some()
                        || params.block().is_some()
                    {
                        return false;
                    }
                    let Some(arg) = reqs
                        .iter()
                        .next()
                        .and_then(|r| r.as_required_parameter_node())
                    else {
                        return false;
                    };
                    body_is_to_s(block.body(), Some(arg.name().as_slice()))
                } else {
                    false
                }
            }
        }
    }
}
