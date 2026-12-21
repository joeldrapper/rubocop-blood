//! `Lint/SuppressedException`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_resbody` for every Parser `resbody`
//! and flags it when its body is empty or `nil`, unless `AllowComments` is
//! truthy and a line from the one after `rescue` through the line of the
//! nearest `kwbegin`/`def`/`defs`/`block`/`numblock`/`itblock` ancestor's
//! `end` (its last line when it has none) starts with a comment
//! (`/^\s*#/`), or `AllowNil` is truthy and the body is `nil`. No
//! correction. Parser-vs-Prism mapping:
//!
//! * `resbody` = a Prism RescueNode (a `rescue` clause; Prism chains them
//!   through `subsequent`, all under one BeginNode) or a
//!   RescueModifierNode (`x rescue y`, whose body is `y`).
//! * The body is the clause's StatementsNode: none is `nil`, one statement
//!   is that node (a NilNode is `nil_type?`), several are a `begin`. A
//!   parenthesized `(nil)` or `()` is a `begin`, so not `nil`.
//! * The offense is the `resbody` expression (`rescue_body_map`): from
//!   `rescue` to the body, else the `then` token, else the variable, else
//!   the last exception, else the keyword. The `then` token differs by
//!   engine:
//!   - `parser_whitequark`: the grammar's `then`: the `then` keyword
//!     (Prism's `then_keyword_loc`, also after a `;`), else a `;` right
//!     after the exception list/variable/keyword (spaces and `\`-newlines
//!     between); a newline gives none.
//!   - `parser_prism`: the translation never passes `then`; it passes the
//!     first `;` matching `\A\s*;` (newlines included) between the end of
//!     the variable/last exception/keyword and the start of the body, the
//!     next clause, `else`, `ensure` or `end`.
//! * Ancestors: `kwbegin` = a BeginNode with `begin`; `def`/`defs` = a
//!   DefNode (endless: no `end`, so its last line); a `block` = a BlockNode
//!   or a LambdaNode (`end`/`}` = `closing_loc`). Parser's `block` holds
//!   its `send` (receiver and arguments), so a call with a literal block
//!   (CallNode, SuperNode, ForwardingSuperNode) is the ancestor of all its
//!   children.
//! * `AllowComments`/`AllowNil` are read with Ruby truthiness.
//! * Other `ParserEngine`s go to the bridge.

use super::nodes::{Id, Kind, NodeIndex};
use super::util::{line0, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, BlockNode, Node, RescueNode, StatementsNode};

pub const COP_NAME: &str = "Lint/SuppressedException";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SuppressedException),
    notes: "0 diffs: spec corpus, 5 repos own/default config, AllowComments/AllowNil false (and non-boolean values), `rescue` ranges under both parser engines; other `ParserEngine`s go to the bridge",
};

const MSG: &str = "Do not suppress exceptions.";

pub struct SuppressedException;

struct Settings {
    allow_comments: bool,
    allow_nil: bool,
    whitequark: bool,
}

impl super::NativeCop for SuppressedException {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        let whitequark = match config.parser_engine().as_str() {
            "parser_whitequark" => true,
            "parser_prism" => false,
            _ => return Err("unsupported ParserEngine".into()),
        };
        Ok(Box::new(Settings {
            allow_comments: truthy("AllowComments"),
            allow_nil: truthy("AllowNil"),
            whitequark,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        let mut w = Walker {
            file,
            cfg: self,
            src: file.source.raw.as_slice(),
            nodes,
            cur: 0,
            out: vec![],
        };
        for id in nodes.ids_of_any(&[Kind::BeginNode, Kind::RescueModifierNode]) {
            w.cur = id;
            let node = nodes.node(id);
            if let Some(node) = node.as_begin_node() {
                let mut cur = node.rescue_clause();
                while let Some(rc) = cur {
                    let kw = rc.keyword_loc().start() as usize;
                    let end = w.resbody_end(&rc, &node);
                    w.on_resbody(kw, end, body_kind(rc.statements()));
                    cur = rc.subsequent();
                }
            } else {
                let node = node.as_rescue_modifier_node().unwrap();
                let kw = node.keyword_loc().start() as usize;
                let end = node.rescue_expression().location().end() as usize;
                let nil_body = Some(node.rescue_expression().as_nil_node().is_some());
                w.on_resbody(kw, end, nil_body);
            }
        }
        w.out
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Settings,
    src: &'a [u8],
    nodes: &'a NodeIndex<'f>,
    /// The `begin` or `rescue` modifier being checked.
    cur: Id,
    out: Vec<Offense>,
}

/// The Parser body of a clause: `None` (no body), `Some(true)` (`nil`) or
/// `Some(false)` (anything else).
fn body_kind(stmts: Option<StatementsNode<'_>>) -> Option<bool> {
    let stmts = stmts?;
    let body = stmts.body();
    match body.len() {
        0 => None,
        1 => Some(
            body.iter()
                .next()
                .is_some_and(|n| n.as_nil_node().is_some()),
        ),
        _ => Some(false),
    }
}

impl Walker<'_, '_> {
    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    /// `on_resbody` for a clause whose `rescue` is at `kw` and whose
    /// expression ends at `end`; `nil_body` as from [`body_kind`].
    fn on_resbody(&mut self, kw: usize, end: usize, nil_body: Option<bool>) {
        if nil_body == Some(false) {
            return;
        }
        if self.cfg.allow_comments && self.comment_between_rescue_and_end(kw) {
            return;
        }
        if self.cfg.allow_nil && nil_body == Some(true) {
            return;
        }
        if self.out.iter().any(|o| o.begin == kw && o.end == end) {
            return;
        }
        self.out.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            kw,
            end,
            None,
        ));
    }

    fn comment_between_rescue_and_end(&self, kw: usize) -> bool {
        let Some(end_line) = self.enclosing_end_line() else {
            return false;
        };
        let first = self.line(kw) + 1;
        (first..=end_line).any(|l| {
            let text = self.file.source.line_text(l);
            let t = text.trim_start_matches([' ', '\t', '\n', '\x0b', '\x0c', '\r']);
            t.starts_with('#')
        })
    }

    /// End of the `resbody` expression of `rc`, a clause of `begin`.
    fn resbody_end(&self, rc: &RescueNode<'_>, begin: &BeginNode<'_>) -> usize {
        if let Some(s) = rc.statements().filter(|s| !s.body().is_empty()) {
            return s.location().end() as usize;
        }
        let find_start = rc
            .reference()
            .map(|n| n.location().end() as usize)
            .or_else(|| {
                rc.exceptions()
                    .iter()
                    .last()
                    .map(|n| n.location().end() as usize)
            })
            .unwrap_or(rc.keyword_loc().end() as usize);
        if let Some(t) = self.then_end(rc, begin, find_start) {
            return t;
        }
        find_start
    }

    /// End of the `then` token Parser's `rescue_body_map` gets, if any.
    fn then_end(&self, rc: &RescueNode<'_>, begin: &BeginNode<'_>, start: usize) -> Option<usize> {
        let src = self.src;
        if self.cfg.whitequark {
            if let Some(t) = rc.then_keyword_loc() {
                return Some(t.end() as usize);
            }
            let mut i = start;
            loop {
                match src.get(i) {
                    Some(b' ' | b'\t' | b'\x0b' | b'\x0c' | b'\r') => i += 1,
                    Some(b'\\') if src.get(i + 1) == Some(&b'\n') => i += 2,
                    Some(b'\\')
                        if src.get(i + 1) == Some(&b'\r') && src.get(i + 2) == Some(&b'\n') =>
                    {
                        i += 3
                    }
                    Some(b';') => return Some(i + 1),
                    _ => return None,
                }
            }
        }
        let find_end = rc
            .statements()
            .map(|s| s.location().start() as usize)
            .or_else(|| rc.subsequent().map(|s| s.location().start() as usize))
            .or_else(|| begin.else_clause().map(|e| e.location().start() as usize))
            .or_else(|| begin.ensure_clause().map(|e| e.location().start() as usize))
            .or_else(|| begin.end_keyword_loc().map(|e| e.start() as usize))
            .unwrap_or(start + 1);
        let end = find_end.min(src.len());
        let mut i = start;
        while i < end {
            match src[i] {
                b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' => i += 1,
                b';' => return Some(i + 1),
                _ => return None,
            }
        }
        None
    }

    /// 0-based `end` line of the innermost `kwbegin`/`def`/`block` around
    /// (or at) the node being checked: a `BeginNode` with a `begin` keyword,
    /// a `DefNode`, a `BlockNode`, a `LambdaNode`, or a call, `super` or
    /// `zsuper` with a literal block (from its receiver and arguments on).
    fn enclosing_end_line(&self) -> Option<usize> {
        let n = self.nodes;
        std::iter::once(self.cur)
            .chain(n.ancestors(self.cur))
            .find_map(|id| {
                let node = n.node(id);
                match node {
                    Node::BeginNode { .. } => {
                        let node = node.as_begin_node().unwrap();
                        node.begin_keyword_loc().map(|_| {
                            self.line(
                                node.end_keyword_loc()
                                    .map_or(node.location().end() as usize, |e| e.start() as usize),
                            )
                        })
                    }
                    Node::DefNode { .. } => {
                        let node = node.as_def_node().unwrap();
                        Some(match node.end_keyword_loc() {
                            Some(e) => self.line(e.start() as usize),
                            None => self.line((node.location().end() as usize).saturating_sub(1)),
                        })
                    }
                    Node::CallNode { .. } => node
                        .as_call_node()
                        .unwrap()
                        .block()
                        .and_then(|b| b.as_block_node())
                        .map(|b| self.block_end_line(&b)),
                    Node::SuperNode { .. } => node
                        .as_super_node()
                        .unwrap()
                        .block()
                        .and_then(|b| b.as_block_node())
                        .map(|b| self.block_end_line(&b)),
                    Node::ForwardingSuperNode { .. } => node
                        .as_forwarding_super_node()
                        .unwrap()
                        .block()
                        .map(|b| self.block_end_line(&b)),
                    Node::BlockNode { .. } => {
                        Some(self.block_end_line(&node.as_block_node().unwrap()))
                    }
                    Node::LambdaNode { .. } => {
                        let node = node.as_lambda_node().unwrap();
                        Some(self.line(node.closing_loc().start() as usize))
                    }
                    _ => None,
                }
            })
    }
}

impl Walker<'_, '_> {
    fn block_end_line(&self, b: &BlockNode<'_>) -> usize {
        self.line(b.closing_loc().start() as usize)
    }
}
