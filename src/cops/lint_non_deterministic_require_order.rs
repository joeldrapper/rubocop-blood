//! `Lint/NonDeterministicRequireOrder`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags `Dir[...]`/`Dir.glob(...)` loops that
//! require each file without sorting first. The class has
//! `maximum_target_ruby_version 2.7` (`max_ruby` in
//! `vendor/rubocop/registry.json`), so the runner never asks it about a file
//! whose target Ruby is newer. It has three callbacks:
//!
//! * `on_block`: the block has a body, its send is `Dir.glob(...)` or
//!   `Dir[...]`/`Dir.glob(...)` `.each` (no arguments), its arguments are
//!   exactly `(args (arg name))`, and the body holds
//!   `require name`/`require_relative name`. The offense is the send.
//! * `on_numblock`: the same, with any of `_1.._max` required.
//! * `on_block_pass`: `&method(:require)` (or `:require_relative`) passed to
//!   `Dir.glob(...)` or to `Dir[...]`/`Dir.glob(...)` `.each`. The offense is
//!   the send holding the block-pass.
//!
//! Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode that is not `&.` (every pattern says `send`,
//!   so a `csend` anywhere fails). `(const {nil? cbase} :Dir)` =
//!   `util::is_global_const`. `Dir[...]` is a CallNode named `[]`.
//! * `block` = a CallNode with a BlockNode; Parser's send range is
//!   `util::send_range`. Parser's `(args (arg $_))` = BlockParametersNode
//!   with one required parameter and nothing else (no block-locals). `|a,|`
//!   is `(args (arg :a))` in Parser; Prism adds an ImplicitRestNode, which
//!   is ignored.
//! * `numblock` = a BlockNode with NumberedParametersNode, only when the
//!   target Ruby is 2.7: below it Parser reads `_1` as a method call (`(args)`
//!   and `(send nil :_1)`), so nothing matches. `_1` reads are Prism
//!   LocalVariableReadNodes, as Parser's `lvar`s.
//! * `itblock` never occurs (Ruby <= 2.7): Parser reads `it` as a method
//!   call in a block with `(args)`, which fails `(args (arg $_))`, and Prism's
//!   ItParametersNode block fails the same check.
//! * `block-pass` = the CallNode's BlockArgumentNode; it is the call's last
//!   Parser argument, so upstream's `last_argument&.block_pass_type?` always
//!   holds and the `correct_block` fallback is unreachable.
//! * `(send nil? {:require :require_relative} (lvar %1))`, searched through
//!   the body: a receiverless CallNode with exactly one argument, a
//!   LocalVariableReadNode of that name, and no BlockArgumentNode (a literal
//!   block wraps the send in Parser and does not change it).
//!
//! Corrections are upstream's: the block forms `replace` the send with
//! `"#{send.source}.sort.each"` (`Dir.glob`) or
//! `"#{receiver.source}.sort.each"` (`.each`), the `.each(&method(...))` form
//! replaces the selector with `sort.each`, and `Dir.glob(..., &method(...))`
//! removes from the previous argument's end through the block-pass and
//! inserts `.sort.each(&method(...))` after the send (a corrector, since it
//! inserts).
//!
//! Upstream bug reproduced: `Dir.glob(&method(:require))` has no argument
//! before the block-pass, so `last_arg_range` raises `NoMethodError` inside
//! the corrector block: no offense, a cop error at the block-pass (unless a
//! directive disables the offense, when the block does not run).

use super::util::{is_global_const, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/NonDeterministicRequireOrder";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NonDeterministicRequireOrder),
    notes: "0 diffs: spec corpus, 5 repos own+default config, default repos at \
            TargetRubyVersion 2.7 and 2.6 (max_ruby 2.7), block/numblock/itblock and \
            &method(:require) fixtures at 2.0/2.6/2.7/3.0/3.4; -a/-A difftest on repos \
            and specs; upstream NoMethodError for Dir.glob(&method(:require)) reproduced.",
};

const MSG: &str = "Sort files before requiring them.";

pub struct NonDeterministicRequireOrder;

pub struct Cfg {
    /// Target Ruby >= 2.7: Parser builds `numblock`s.
    numblocks: bool,
}

impl super::NativeCop for NonDeterministicRequireOrder {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            numblocks: config.target_ruby_version() >= 2.7,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            numblocks: self.numblocks,
            offenses: vec![],
            locations: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    numblocks: bool,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    locations: Vec<(usize, usize)>,
}

fn span(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// A Parser `send` (not `csend`) whose receiver is `Dir`/`::Dir`.
fn dir_send(call: &CallNode<'_>, names: &[&[u8]]) -> bool {
    !call.is_safe_navigation()
        && names.contains(&call.name().as_slice())
        && call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"Dir"]))
}

/// `(send (send (const {nil? cbase} :Dir) {:[] :glob} ...) :each ...)`.
fn dir_each(call: &CallNode<'_>) -> bool {
    !call.is_safe_navigation()
        && call.name().as_slice() == b"each"
        && call
            .receiver()
            .and_then(|r| r.as_call_node())
            // A receiver with a literal block is a Parser `block`, not a `send`.
            .is_some_and(|r| {
                dir_send(&r, &[b"[]", b"glob"])
                    && !r.block().is_some_and(|b| b.as_block_node().is_some())
            })
}

/// `(block-pass (send nil? :method (sym {:require :require_relative})))`.
fn method_require(node: &Node<'_>) -> bool {
    let Some(ba) = node.as_block_argument_node() else {
        return false;
    };
    let Some(call) = ba.expression().and_then(|e| e.as_call_node()) else {
        return false;
    };
    if call.receiver().is_some() || call.name().as_slice() != b"method" || call.block().is_some() {
        return false;
    }
    let Some(args) = call.arguments() else {
        return false;
    };
    let args: Vec<Node<'_>> = args.arguments().iter().collect();
    args.len() == 1
        && args[0]
            .as_symbol_node()
            .is_some_and(|s| matches!(s.unescaped(), b"require" | b"require_relative"))
}

/// `(args (arg $_))`.
fn loop_variable<'pr>(block: &ruby_prism::BlockNode<'pr>) -> Option<Vec<u8>> {
    let bp = block.parameters()?.as_block_parameters_node()?;
    if bp.locals().iter().next().is_some() {
        return None;
    }
    let p = bp.parameters()?;
    let requireds: Vec<Node<'_>> = p.requireds().iter().collect();
    if requireds.len() != 1
        || p.optionals().iter().next().is_some()
        || p.rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
        || p.posts().iter().next().is_some()
        || p.keywords().iter().next().is_some()
        || p.keyword_rest().is_some()
        || p.block().is_some()
    {
        return None;
    }
    let arg = requireds[0].as_required_parameter_node()?;
    Some(arg.name().as_slice().to_vec())
}

/// `def_node_search :var_is_required?`: a `require`/`require_relative` of
/// one of `names` anywhere in `body`.
struct RequireSearch<'n> {
    names: &'n [Vec<u8>],
    found: bool,
}

impl<'pr> Visit<'pr> for RequireSearch<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.found {
            return;
        }
        if node.receiver().is_none()
            && matches!(node.name().as_slice(), b"require" | b"require_relative")
            && !node
                .block()
                .is_some_and(|b| b.as_block_argument_node().is_some())
            && let Some(args) = node.arguments()
        {
            let args: Vec<Node<'_>> = args.arguments().iter().collect();
            if args.len() == 1
                && args[0]
                    .as_local_variable_read_node()
                    .is_some_and(|l| self.names.iter().any(|n| n == l.name().as_slice()))
            {
                self.found = true;
                return;
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}

fn var_is_required(body: &Node<'_>, names: &[Vec<u8>]) -> bool {
    let mut s = RequireSearch {
        names,
        found: false,
    };
    s.visit(body);
    s.found
}

impl Walker<'_, '_> {
    fn text(&self, (b, e): (usize, usize)) -> String {
        // Parser's buffer: transcoded to UTF-8, CRLF normalized to LF.
        self.file.source.text(b, e).into_owned()
    }

    fn on_block(&mut self, call: &CallNode<'_>, block: &ruby_prism::BlockNode<'_>) {
        let Some(body) = block.body() else {
            return;
        };
        let glob = dir_send(call, &[b"glob"]);
        if !glob && !(dir_each(call) && call.arguments().is_none()) {
            return;
        }
        let names = match block.parameters() {
            Some(p) if p.as_numbered_parameters_node().is_some() => {
                if !self.numblocks {
                    return;
                }
                let max = p.as_numbered_parameters_node().unwrap().maximum();
                (1..=max).map(|i| format!("_{i}").into_bytes()).collect()
            }
            Some(p) if p.as_it_parameters_node().is_some() => return,
            _ => match loop_variable(block) {
                Some(n) => vec![n],
                None => return,
            },
        };
        if !var_is_required(&body, &names) {
            return;
        }
        let range = send_range(call);
        if self.locations.contains(&range) {
            return;
        }
        self.locations.push(range);
        // `correct_block`.
        let source = if glob {
            self.text(range)
        } else {
            self.text(span(&call.receiver().unwrap()))
        };
        let edits = vec![Edit {
            begin: range.0,
            end: range.1,
            replacement: format!("{source}.sort.each").into_bytes(),
            replacement_json: None,
        }];
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            range.0,
            range.1,
            Some(edits),
        ));
    }

    fn on_block_pass(&mut self, call: &CallNode<'_>, block_arg: &Node<'_>) {
        if !method_require(block_arg) {
            return;
        }
        let glob = dir_send(call, &[b"glob"]);
        if !glob && !(dir_each(call) && call.arguments().is_none()) {
            return;
        }
        let range = send_range(call);
        if self.locations.contains(&range) {
            return;
        }
        self.locations.push(range);
        if glob {
            // `correct_block_pass` with `unsorted_dir_glob_pass?`.
            let prev = call
                .arguments()
                .and_then(|a| a.arguments().iter().last().map(|n| span(&n).1));
            let Some(prev_end) = prev else {
                // `node.arguments[-2]` is nil: `NoMethodError`.
                let b = span(block_arg).0;
                if self.file.enabled_lines(COP_NAME, range.0, range.1) {
                    let src = self.file.source;
                    self.file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: Some(super::util::line0(src, b) as u64 + 1),
                        column: Some(super::util::column(src, b) as u64),
                        class: "NoMethodError".into(),
                        message: "undefined method `source_range' for nil".into(),
                    });
                    return;
                }
                self.offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.to_string(),
                    range.0,
                    range.1,
                    None,
                ));
                return;
            };
            let ba = span(block_arg);
            let mut c = Corrector::new(self.file.source.raw.len());
            let ok = c.remove(prev_end, ba.1).is_ok()
                && c.insert_after(range.0, range.1, format!(".sort.each({})", self.text(ba)))
                    .is_ok();
            let mut o = offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                range.0,
                range.1,
                None,
            );
            if ok {
                o.correctable = true;
                o.corrector = Some(c);
            }
            self.offenses.push(o);
        } else {
            let sel = call.message_loc().unwrap();
            let edits = vec![Edit {
                begin: sel.start() as usize,
                end: sel.end() as usize,
                replacement: b"sort.each".to_vec(),
                replacement_json: None,
            }];
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                range.0,
                range.1,
                Some(edits),
            ));
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(b) = node.block() {
            if let Some(block) = b.as_block_node() {
                self.on_block(node, &block);
            } else if b.as_block_argument_node().is_some() {
                self.on_block_pass(node, &b);
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}
