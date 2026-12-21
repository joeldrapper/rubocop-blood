//! `Lint/RescueException`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every `resbody` one of whose exceptions
//! has the `const_name` `Exception`. Parser-vs-Prism mapping:
//!
//! * `resbody` = a Prism RescueNode, found in the `rescue_clause` /
//!   `subsequent` chain of a BeginNode (explicit `begin`, or the implicit
//!   one Prism makes for `def`/block/class bodies). `a rescue b` is a
//!   RescueModifierNode, a `resbody` without exceptions: never an offense.
//! * `exceptions` = the RescueNode's `exceptions` list (Parser's `array`
//!   values).
//! * `const_name == 'Exception'`: `Exception` (ConstantReadNode) or
//!   `::Exception` (ConstantPathNode without parent, a `cbase` namespace).
//!   `Foo::Exception` names `Foo::Exception`, and a non-constant namespace
//!   (`foo::Exception`) gives `::Exception`; splats and other nodes have no
//!   `const_name`.
//! * The offense covers the `resbody` (`rescue_body_map`): from `rescue`
//!   through its body, or else its `then` token, variable, exception list
//!   or keyword. With the Parser gem the `then` token is `then` or a `;`
//!   (never a newline); Prism's Parser translation (`parser_prism`) only
//!   takes a `;` after any whitespace, never `then`.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, Node, RescueNode};

pub const COP_NAME: &str = "Lint/RescueException";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RescueException),
    notes: "0 diffs: spec corpus, 10 corpus dirs, default repos at Ruby 3.4 (parser_prism), resbody-range stress (`;`/`then`/empty bodies/CRLF, Ruby 2.7 and 3.4)",
};

const MSG: &str =
    "Avoid rescuing the `Exception` class. Perhaps you meant to rescue `StandardError`?";

pub struct RescueException;

impl super::NativeCop for RescueException {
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

struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            prism: file.config.parser_engine() == "parser_prism",
            offenses: vec![],
        };
        for (_, n) in file.nodes().of(Kind::BeginNode) {
            w.check_begin(&n.as_begin_node().unwrap());
        }
        w.offenses
    }
}

struct Walker<'a> {
    src: &'a [u8],
    prism: bool,
    offenses: Vec<Offense>,
}

/// `rescue_arg_node.const_name == 'Exception'`.
fn targets_exception(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return c.name().as_slice() == b"Exception";
    }
    if let Some(p) = node.as_constant_path_node() {
        return p.parent().is_none() && p.name().is_some_and(|n| n.as_slice() == b"Exception");
    }
    // `const_name` also names a `casgn`: `rescue Exception = x`, `::Exception = x`.
    if let Some(c) = node.as_constant_write_node() {
        return c.name().as_slice() == b"Exception";
    }
    if let Some(w) = node.as_constant_path_write_node() {
        return targets_exception(&w.target().as_node());
    }
    false
}

impl Walker<'_> {
    /// Where Parser's `resbody` ends. `tail` is where Prism's translation
    /// stops looking for a `;` (what follows the clauses).
    fn resbody_end(&self, r: &RescueNode<'_>, tail: Option<usize>) -> usize {
        if let Some(st) = r.statements().filter(|s| !s.body().is_empty()) {
            return st.location().end() as usize;
        }
        let head = r
            .reference()
            .map(|n| n.location().end() as usize)
            .or_else(|| {
                r.exceptions()
                    .iter()
                    .last()
                    .map(|n| n.location().end() as usize)
            })
            .unwrap_or_else(|| r.keyword_loc().end() as usize);
        if self.prism {
            let stop = r
                .subsequent()
                .map(|s| s.location().start() as usize)
                .or(tail)
                .unwrap_or(head + 1)
                .min(self.src.len());
            let mut i = head;
            while i < stop
                && matches!(
                    self.src[i],
                    b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r'
                )
            {
                i += 1;
            }
            if i < stop && self.src[i] == b';' {
                return i + 1;
            }
        } else {
            if let Some(t) = r.then_keyword_loc() {
                return t.end() as usize;
            }
            let mut i = head;
            while i < self.src.len() {
                match self.src[i] {
                    b' ' | b'\t' | b'\x0b' | b'\x0c' => i += 1,
                    b'\\' if self.src.get(i + 1) == Some(&b'\n') => i += 2,
                    b'\\' if self.src[i + 1..].starts_with(b"\r\n") => i += 3,
                    _ => break,
                }
            }
            if self.src.get(i) == Some(&b';') {
                return i + 1;
            }
        }
        head
    }
}

impl Walker<'_> {
    fn check_begin(&mut self, node: &BeginNode<'_>) {
        let tail = node
            .else_clause()
            .map(|n| n.location().start() as usize)
            .or_else(|| node.ensure_clause().map(|n| n.location().start() as usize))
            .or_else(|| node.end_keyword_loc().map(|l| l.start() as usize));
        let mut clause = node.rescue_clause();
        while let Some(r) = clause {
            if r.exceptions().iter().any(|e| targets_exception(&e)) {
                let begin = r.keyword_loc().start() as usize;
                let end = self.resbody_end(&r, tail);
                self.offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.to_string(),
                    begin,
                    end,
                    None,
                ));
            }
            clause = r.subsequent();
        }
    }
}
