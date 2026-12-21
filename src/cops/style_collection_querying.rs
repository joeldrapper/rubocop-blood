//! `Style/CollectionQuerying`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` (no `on_csend`) for
//! `positive?`, `>`, `!=`, `zero?` and `==`, and matches `count_predicate`.
//! Parser-vs-Prism mapping:
//!
//! * The outer `send` is a `CallNode` without `&.`. Its Parser arguments
//!   are Prism's arguments plus a `&blk` block argument; a literal block on
//!   it wraps the send in Parser (`(block (send ...) ...)`), so it does not
//!   stop the match, and `node.source_range` then ends before the block
//!   (`send_range`).
//! * `(int 0)` / `(int 1)`: an `IntegerNode` of that value (`-0`, `0x0`,
//!   `0b1`, ...). Under `parser_whitequark`, `- 1`/`+ 1` (a sign, whitespace,
//!   a literal) is also one `int` (Prism keeps a `-@`/`+@` call).
//! * `(any_block $(call !nil? :count) _ _)`: the receiver is a `CallNode`
//!   `count` with a receiver, no arguments and a literal `BlockNode` (of any
//!   parameter kind: `block`, `numblock`, `itblock` are all `any_block`).
//!   `$(call !nil? :count (block-pass _)?)`: a `CallNode` `count` with a
//!   receiver, no arguments and either no block or a `BlockArgumentNode`
//!   (anonymous `&` included). `&.` is allowed on `count` (`call`).
//! * `block_given_to_count?`: the first form, or a block argument.
//! * `receiver_of_call?(node)`: the Parser parent of the outer send is a
//!   `send`/`csend` with `loc.dot` whose receiver `==` the node
//!   (structural Parser equality). With a literal block on the outer call
//!   the parent is the `block`: false. Otherwise the Prism parent is
//!   - a `CallNode` with the node as receiver: its `call_operator_loc`
//!     (`.`, `&.`, `::`) is the dot (`!x`, `a | b`, `a[1]` have none);
//!   - a `CallNode` with the node as an argument (Prism's visitor walks
//!     `ArgumentsNode` without the generic hook, so it is not on the
//!     stack): that call's receiver compared structurally (`parser_eq`)
//!     with the node, plus its dot (an upstream quirk:
//!     `a.count.positive?.foo = a.count.positive?` counts as a receiver);
//!   - a `Call{Operator,And,Or}WriteNode` / `CallTargetNode` with the node
//!     as receiver: Parser's `(send recv :b)` inside `op_asgn`/`mlhs`,
//!     whose dot is the `call_operator_loc`;
//!   - anything else (parentheses are a `StatementsNode` here, `begin` in
//!     Parser): not a call.
//! * Offense: from `count`'s selector (`message_loc`) to the outer send's
//!   end. Corrections: `replace` + `remove` (edits) for `any?`/`none?`/
//!   `one?`/`many?`/`empty?`; for `!empty?` `insert_before(count_node, '!')`
//!   first (a corrector, wrapping the `count` send's range). The removal
//!   range is `(dot || selector).join(end)` widened by
//!   `range_with_surrounding_space(side: :left)`: spaces/tabs, then
//!   newlines, on the CRLF-normalized buffer (a raw `\r\n` is one newline).
//!
//! Upstream quirks kept on purpose: the structural `receiver == node`
//! above; `x&.count.positive?` becomes `!x&.empty?`; spaces/tabs before a
//! newline that precedes a leading-dot predicate are left in place.

use super::util::{ParserEq, offense, send_range, signed_numeric};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Style/CollectionQuerying";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CollectionQuerying),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (g01-g03, 21 offenses), 10 corpus dirs (146 offenses), ActiveSupportExtensionsEnabled variant on default repos, edge fixtures (block/numblock/itblock/block-pass/anonymous &, csend, receiver_of_call? parents incl. op-asgn/mlhs/args quirk, signed ints under whitequark and parser_prism, leading-dot/CRLF removal, Ruby 2.7/3.4, ISO-8859-1 and Shift_JIS LF/CRLF)",
};

pub struct CollectionQuerying;

struct Cfg {
    active_support: bool,
}

impl super::NativeCop for CollectionQuerying {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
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
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut w = Walker {
            file,
            cfg: self,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            parent: None,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for (id, call) in nodes.calls() {
            // The old walk ran `on_send` from the generic enter hook, with
            // the stack of the nodes that hook had entered.
            if !nodes.entered(id) {
                continue;
            }
            w.parent = nodes
                .ancestors(id)
                .find(|&a| nodes.entered(a))
                .map(|a| nodes.node(a));
            w.on_send(&call);
        }
        w.offenses
    }
}

struct Walker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    eq: ParserEq<'a>,
    /// The nearest ancestor ruby-prism's visitor entered through `visit`
    /// (the top of the old walk's stack).
    parent: Option<&'a Node<'pr>>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// The value of an `(int _)` argument, if it is a small one.
fn int_value(node: &Node<'_>, fold_signed: bool) -> Option<i64> {
    if let Some(i) = node.as_integer_node() {
        let v: i32 = i.value().try_into().ok()?;
        return Some(v.into());
    }
    if fold_signed
        && let Some(c) = node.as_call_node()
        && let Some(lit) = signed_numeric(&c)
        && let Some(i) = lit.as_integer_node()
    {
        let v: i32 = i.value().try_into().ok()?;
        let v = i64::from(v);
        return Some(if c.name().as_slice() == b"-@" { -v } else { v });
    }
    None
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn on_send(&mut self, node: &CallNode<'pr>) {
        if node.is_safe_navigation() {
            return;
        }
        let method = node.name().as_slice();
        if !matches!(method, b"positive?" | b">" | b"!=" | b"zero?" | b"==") {
            return;
        }
        // Parser arguments: Prism's plus a block argument.
        let mut args: Vec<Node<'pr>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        args.extend(
            node.block()
                .filter(|b| b.as_block_argument_node().is_some()),
        );
        let value = match method {
            b"positive?" | b"zero?" => {
                if !args.is_empty() {
                    return;
                }
                None
            }
            _ => {
                if args.len() != 1 {
                    return;
                }
                let Some(v) = int_value(&args[0], self.eq.fold_signed_numeric) else {
                    return;
                };
                let ok = match method {
                    b">" | b"==" => v == 0 || v == 1,
                    _ => v == 0,
                };
                if !ok {
                    return;
                }
                Some(v)
            }
        };
        let Some(count) = node.receiver().and_then(|r| r.as_call_node()) else {
            return;
        };
        if count.name().as_slice() != b"count"
            || count.receiver().is_none()
            || count.arguments().is_some()
        {
            return;
        }
        // Both forms of the pattern: a literal block, or none / `&blk`.
        let block_given = count.block().is_some();
        let replacement = replacement_method(method, value, block_given);
        let Some(replacement) = replacement else {
            return;
        };
        if replacement == "many?" && !self.cfg.active_support {
            return;
        }
        let negated = replacement.starts_with('!');
        if negated && self.receiver_of_call(node) {
            return;
        }
        let Some(selector) = count.message_loc() else {
            return;
        };
        let (sel_b, sel_e) = (selector.start() as usize, selector.end() as usize);
        let node_end = send_range(node).1;
        let message = format!("Use `{replacement}` instead.");
        let mut o = offense(
            COP_NAME,
            Severity::Convention,
            message,
            sel_b,
            node_end,
            None,
        );
        o.correctable = true;
        let (rem_b, rem_e) = self.removal_range(node, node_end);
        if negated {
            let (cb, ce) = send_range(&count);
            let mut c = Corrector::new(self.file.source.raw.len());
            let ok = c.insert_before(cb, ce, b"!".to_vec()).is_ok()
                && c.replace(sel_b, sel_e, b"empty?".to_vec()).is_ok()
                && c.remove(rem_b, rem_e).is_ok();
            if ok {
                o.corrector = Some(c);
            }
        } else {
            o.edits = vec![
                edit(sel_b, sel_e, replacement.as_bytes().to_vec()),
                edit(rem_b, rem_e, vec![]),
            ];
        }
        self.offenses.push(o);
    }

    /// `receiver_of_call?(node)`, from the Prism ancestors.
    fn receiver_of_call(&self, node: &CallNode<'pr>) -> bool {
        // A literal block wraps the send: its Parser parent is the `block`.
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            return false;
        }
        let me = range(&node.as_node());
        let Some(parent) = self.parent else {
            return false;
        };
        let is_me = |r: Option<Node<'_>>| r.is_some_and(|r| range(&r) == me);
        if let Some(p) = parent.as_call_node() {
            if p.call_operator_loc().is_none() {
                return false;
            }
            if is_me(p.receiver()) {
                return true;
            }
            // An argument (Prism visits `ArgumentsNode` without the generic
            // hook, so the call is the parent here): Parser's `==`.
            let is_arg = p
                .arguments()
                .is_some_and(|a| a.arguments().iter().any(|a| range(&a) == me));
            return is_arg
                && p.receiver()
                    .is_some_and(|r| self.eq.sexp(&r) == self.eq.sexp(&node.as_node()));
        }
        if let Some(p) = parent.as_call_operator_write_node() {
            return is_me(p.receiver()) && p.call_operator_loc().is_some();
        }
        if let Some(p) = parent.as_call_and_write_node() {
            return is_me(p.receiver()) && p.call_operator_loc().is_some();
        }
        if let Some(p) = parent.as_call_or_write_node() {
            return is_me(p.receiver()) && p.call_operator_loc().is_some();
        }
        if let Some(p) = parent.as_call_target_node() {
            return range(&p.receiver()) == me;
        }
        false
    }

    /// `removal_range(node)`: `(dot || selector).join(end)`, widened left
    /// over spaces/tabs, then newlines.
    fn removal_range(&self, node: &CallNode<'pr>, end: usize) -> (usize, usize) {
        let raw = &self.file.source.raw;
        let begin = node
            .call_operator_loc()
            .or_else(|| node.message_loc())
            .map_or(end, |l| l.start() as usize);
        let mut pos = begin;
        while pos > 0 && matches!(raw[pos - 1], b' ' | b'\t') {
            pos -= 1;
        }
        while pos > 0 && raw[pos - 1] == b'\n' {
            pos -= 1;
            if pos > 0 && raw[pos - 1] == b'\r' {
                pos -= 1;
            }
        }
        (pos, end)
    }
}

/// `REPLACEMENTS` (a block given to `count`) or `NO_BLOCK_REPLACEMENTS`.
fn replacement_method(method: &[u8], value: Option<i64>, block: bool) -> Option<&'static str> {
    let r = match (method, value) {
        (b"positive?", None) | (b">", Some(0)) | (b"!=", Some(0)) => {
            if block {
                "any?"
            } else {
                "!empty?"
            }
        }
        (b"zero?", None) | (b"==", Some(0)) => {
            if block {
                "none?"
            } else {
                "empty?"
            }
        }
        (b"==", Some(1)) if block => "one?",
        (b">", Some(1)) if block => "many?",
        _ => return None,
    };
    Some(r)
}

fn edit(begin: usize, end: usize, replacement: Vec<u8>) -> Edit {
    Edit {
        begin,
        end,
        replacement,
        replacement_json: None,
    }
}
