//! `Style/ArrayIntersect`, matched on Prism's AST.
//!
//! The runner applies the cop's `minimum_target_ruby_version 3.1` and its
//! `pending` status; this file reproduces the three matchers and the two
//! callbacks.
//!
//! # Parser shapes on Prism
//!
//! - `(begin (send $_ :& $_))`: a `ParenthesesNode` whose body is a
//!   `StatementsNode` holding exactly one statement (so `(a & b;)` counts and
//!   `((a & b))` does not), a `CallNode` named `&` without safe navigation or
//!   literal block, with a receiver and exactly one Parser argument.
//! - `(call $!nil? :intersection $_)`: a `CallNode` (`.`, `&.` or `::`) named
//!   `intersection` with a receiver, no literal block and exactly one Parser
//!   argument. A Parser argument is any element of `arguments()` (a splat, a
//!   keyword hash, `...`) or a `&blk` (`BlockArgumentNode` in `block()`).
//! - `(call RECV $%1)` / `(call RECV %ARRAY_SIZE_METHODS)`: a `CallNode` with
//!   that receiver and no Parser arguments. `on_send` skips a call with a
//!   literal block (`node.block_literal?`); in Prism that is a `CallNode`
//!   whose `block()` is a `BlockNode`.
//! - `{$:> (int 0) | $:positive? | $:!= (int 0) | $:== (int 0) | $:zero?}`:
//!   the comparison methods take exactly one argument, an `IntegerNode` of
//!   value 0 (`0x0`, `+0`, `-0`; `- 0` only under `parser_whitequark`,
//!   which folds a spaced sign into the literal where `parser_prism` and
//!   Prism keep a `-@` call), the predicates none.
//! - `(block (call $_receiver ${:any? :none?}) (args (arg _key)) BODY)`: a
//!   `CallNode` without arguments whose `block()` is a `BlockNode` with
//!   exactly one required plain parameter (`|x|` or `|x,|`, the latter an
//!   `ImplicitRestNode` in Prism and `(args (arg :x))` in Parser) and nothing
//!   else (no block locals). `numblock ... 1` is `NumberedParametersNode`
//!   with maximum 1, `itblock ... :it` is `ItParametersNode`, which Parser
//!   only builds for target Ruby 3.4+ (below it `it` is a method call and the
//!   block has no parameters, so nothing matches).
//! - BODY `(send $!nil? ${:member? :include?} (lvar _key))`: the block body is
//!   a `StatementsNode` with one statement (a `rescue`/`ensure` body is a
//!   `BeginNode`, not a `send`), a `CallNode` without safe navigation or block
//!   whose receiver exists and whose single argument reads the block
//!   parameter: a `LocalVariableReadNode` of the same name (the two `_key`s
//!   unify), `_1`, or `ItLocalVariableReadNode`.
//!
//! # Upstream quirks reproduced
//!
//! - The block form with no receiver (`any? { |x| [1].include?(x) }`) matches
//!   (`$_receiver` matches nil), and `node.send_node.loc.dot.source` then
//!   raises `NoMethodError` (undefined method `source' for nil) at the block
//!   node; it is recorded as a cop error and no offense is added.
//! - `a&.intersection(b).none?` is flagged and corrected to
//!   `!a.intersect?(b)`: only the predicate's own dot is checked for `&.`,
//!   and the dot copied into the replacement is the predicate's (or, for the
//!   size checks, the `count`/`size`/`length` call's), so `a&.intersection(b)`
//!   loses its safe navigation and `(a & b)::any?` becomes `a::intersect?(b)`.
//!
//! Offense ranges are the `send` node (the whole call) or the block node (the
//! call with its block); the correction replaces that range.

use super::util::{column, line0, signed_numeric};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/ArrayIntersect";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArrayIntersect),
    notes: "0 diffs: spec corpus, corpus (own/default config), ActiveSupportExtensionsEnabled, \
            TargetRubyVersion 3.0/3.4, parser_prism/parser_whitequark, -a/-A, \
            ISO-8859-1/Shift_JIS LF/CRLF fixtures",
};

pub struct ArrayIntersect;

struct Cfg {
    active_support: bool,
    itblock: bool,
    /// `ParserEngine: parser_whitequark`.
    fold_signed: bool,
}

impl super::NativeCop for ArrayIntersect {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            active_support: config
                .all_cops("ActiveSupportExtensionsEnabled")
                .is_some_and(Value::truthy),
            itblock: config.target_ruby_version() >= 3.4,
            fold_signed: config.parser_engine() == "parser_whitequark",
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
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

const STRAIGHT_METHODS: &[&[u8]] = &[b"present?", b"any?", b">", b"positive?", b"!="];

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn has_literal_block(call: &CallNode<'_>) -> bool {
    call.block().is_some_and(|b| b.as_block_node().is_some())
}

/// The call's Parser arguments (`&blk` included), when it has no literal
/// block.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

fn single_arg<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    let mut args = parser_args(call);
    (args.len() == 1).then(|| args.pop()).flatten()
}

/// `{(begin (send $_ :& $_)) (call $!nil? :intersection $_)}`.
fn intersection<'pr>(node: &Node<'pr>) -> Option<(Node<'pr>, Node<'pr>)> {
    let call = if let Some(p) = node.as_parentheses_node() {
        let stmts = p.body()?.as_statements_node()?;
        let body = stmts.body();
        if body.len() != 1 {
            return None;
        }
        let c = body.iter().next()?.as_call_node()?;
        if c.name().as_slice() != b"&" || c.is_safe_navigation() {
            return None;
        }
        c
    } else {
        let c = node.as_call_node()?;
        if c.name().as_slice() != b"intersection" {
            return None;
        }
        c
    };
    if has_literal_block(&call) {
        return None;
    }
    let receiver = call.receiver()?;
    Some((receiver, single_arg(&call)?))
}

/// `(int 0)`. Prism folds an adjacent sign into the literal (`+0`, `-0`)
/// as both Parser engines do; `parser_whitequark` also folds a spaced one
/// (`- 0`), which Prism and `parser_prism` keep as a `-@` call.
fn int_zero(node: &Node<'_>, fold_signed: bool) -> bool {
    if let Some(i) = node.as_integer_node() {
        return i.value().to_u32_digits().1.iter().all(|&d| d == 0);
    }
    fold_signed
        && node
            .as_call_node()
            .and_then(|c| signed_numeric(&c))
            .is_some_and(|n| int_zero(&n, false))
}

fn dot_of(call: &CallNode<'_>) -> Option<(usize, usize)> {
    call.call_operator_loc()
        .map(|l| (l.start() as usize, l.end() as usize))
}

/// What `bad_intersection?` captures: the node whose dot is copied, the
/// intersection's receiver and argument, and the method deciding the bang.
struct Captures<'pr> {
    /// The dot of the node whose dot is copied (`dot_node.loc.dot`).
    dot: Option<(usize, usize)>,
    receiver: Node<'pr>,
    argument: Node<'pr>,
    method: Vec<u8>,
}

impl Cfg {
    fn predicate(&self, name: &[u8]) -> bool {
        matches!(name, b"any?" | b"empty?" | b"none?")
            || (self.active_support && matches!(name, b"present?" | b"blank?"))
    }

    /// `bad_intersection_check?(node, predicates)`.
    fn bad_intersection_check<'pr>(&self, call: &CallNode<'pr>) -> Option<Captures<'pr>> {
        let name = call.name().as_slice();
        if !self.predicate(name) || !parser_args(call).is_empty() {
            return None;
        }
        let (receiver, argument) = intersection(&call.receiver()?)?;
        Some(Captures {
            dot: dot_of(call),
            receiver,
            argument,
            method: name.to_vec(),
        })
    }
}

/// `intersection_size_check?(node)`.
fn intersection_size_check<'pr>(call: &CallNode<'pr>, fold_signed: bool) -> Option<Captures<'pr>> {
    let name = call.name().as_slice();
    let args = parser_args(call);
    let ok = match name {
        b">" | b"!=" | b"==" => args.len() == 1 && int_zero(&args[0], fold_signed),
        b"positive?" | b"zero?" => args.is_empty(),
        _ => false,
    };
    if !ok {
        return None;
    }
    let size = call.receiver()?.as_call_node()?;
    if !matches!(size.name().as_slice(), b"count" | b"length" | b"size")
        || has_literal_block(&size)
        || !parser_args(&size).is_empty()
    {
        return None;
    }
    let (receiver, argument) = intersection(&size.receiver()?)?;
    Some(Captures {
        dot: dot_of(&size),
        receiver,
        argument,
        method: name.to_vec(),
    })
}

/// What `any_none_block_intersection` captures.
struct BlockCaptures<'pr> {
    receiver: Option<Node<'pr>>,
    none: bool,
    argument: Node<'pr>,
    include: bool,
}

impl<'a, 'f> Walker<'a, 'f> {
    fn src_bytes(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        let (b, e) = range(node);
        self.file.source.buffer_bytes(b, e, out);
    }

    /// `"#{bang}#{receiver.source}#{dot}intersect?(#{argument.source})"`.
    fn replacement(
        &self,
        bang: bool,
        receiver: &Node<'_>,
        dot: (usize, usize),
        argument: &Node<'_>,
    ) -> Vec<u8> {
        let mut out = Vec::new();
        if bang {
            out.push(b'!');
        }
        self.src_bytes(receiver, &mut out);
        self.file.source.buffer_bytes(dot.0, dot.1, &mut out);
        out.extend_from_slice(b"intersect?(");
        self.src_bytes(argument, &mut out);
        out.push(b')');
        out
    }

    fn register_offense(&mut self, node: (usize, usize), replacement: Vec<u8>) {
        let (begin, end) = node;
        let message = format!(
            "Use `{}` instead of `{}`.",
            String::from_utf8_lossy(&replacement),
            self.file.source.text(begin, end)
        );
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        let Some(c) = self
            .cfg
            .bad_intersection_check(call)
            .or_else(|| intersection_size_check(call, self.cfg.fold_signed))
        else {
            return;
        };
        let Some(dot) = c.dot else {
            return;
        };
        let bang = !STRAIGHT_METHODS.contains(&c.method.as_slice());
        if bang && &self.file.source.raw[dot.0..dot.1] == b"&." {
            return;
        }
        let replacement = self.replacement(bang, &c.receiver, dot, &c.argument);
        let l = call.location();
        self.register_offense((l.start() as usize, l.end() as usize), replacement);
    }

    /// `any_none_block_intersection(node)`.
    fn block_intersection<'pr>(&self, call: &CallNode<'pr>) -> Option<BlockCaptures<'pr>> {
        let none = match call.name().as_slice() {
            b"any?" => false,
            b"none?" => true,
            _ => return None,
        };
        if call.arguments().is_some() {
            return None;
        }
        let block = call.block()?.as_block_node()?;
        enum Key<'k> {
            Lvar(&'k [u8]),
            It,
        }
        let params = block.parameters();
        let key = match &params {
            Some(p) if p.as_numbered_parameters_node().is_some() => {
                if p.as_numbered_parameters_node()?.maximum() != 1 {
                    return None;
                }
                Key::Lvar(b"_1")
            }
            Some(p) if p.as_it_parameters_node().is_some() => {
                if !self.cfg.itblock {
                    return None;
                }
                Key::It
            }
            Some(p) => {
                let bp = p.as_block_parameters_node()?;
                if bp.locals().iter().next().is_some() {
                    return None;
                }
                let ps = bp.parameters()?;
                let rest_ok = ps
                    .rest()
                    .is_none_or(|r| r.as_implicit_rest_node().is_some());
                if ps.requireds().len() != 1
                    || ps.optionals().iter().next().is_some()
                    || !rest_ok
                    || ps.posts().iter().next().is_some()
                    || ps.keywords().iter().next().is_some()
                    || ps.keyword_rest().is_some()
                    || ps.block().is_some()
                {
                    return None;
                }
                let req = ps.requireds().iter().next()?;
                Key::Lvar(req.as_required_parameter_node()?.name().as_slice())
            }
            None => return None,
        };
        let stmts = block.body()?.as_statements_node()?;
        let body = stmts.body();
        if body.len() != 1 {
            return None;
        }
        let send = body.iter().next()?.as_call_node()?;
        let include = match send.name().as_slice() {
            b"member?" => false,
            b"include?" => true,
            _ => return None,
        };
        if send.is_safe_navigation() || send.block().is_some() {
            return None;
        }
        let argument = send.receiver()?;
        let args = send.arguments()?;
        let args = args.arguments();
        if args.len() != 1 {
            return None;
        }
        let arg = args.iter().next()?;
        let reads_key = match key {
            Key::Lvar(name) => arg
                .as_local_variable_read_node()
                .is_some_and(|l| l.name().as_slice() == name),
            Key::It => arg.as_it_local_variable_read_node().is_some(),
        };
        if !reads_key {
            return None;
        }
        Some(BlockCaptures {
            receiver: call.receiver(),
            none,
            argument,
            include,
        })
    }

    fn on_block(&mut self, call: &CallNode<'_>) {
        let Some(c) = self.block_intersection(call) else {
            return;
        };
        // `uncorrectable_block_intersection?`
        if c.none && call.is_safe_navigation() {
            return;
        }
        if c.include && c.argument.as_array_node().is_none() {
            return;
        }
        let l = call.location();
        let (begin, end) = (l.start() as usize, l.end() as usize);
        let (Some(dot), Some(receiver)) = (call.call_operator_loc(), c.receiver) else {
            // `node.send_node.loc.dot.source` on a receiverless call.
            let src = self.file.source;
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line0(src, begin) as u64 + 1),
                column: Some(column(src, begin) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `source' for nil".into(),
            });
            return;
        };
        let dot = (dot.start() as usize, dot.end() as usize);
        let replacement = self.replacement(c.none, &receiver, dot, &c.argument);
        self.register_offense((begin, end), replacement);
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if has_literal_block(node) {
            self.on_block(node);
        } else {
            self.on_send(node);
        }
        ruby_prism::visit_call_node(self, node);
    }
}
