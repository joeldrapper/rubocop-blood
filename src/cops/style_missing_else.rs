//! `Style/MissingElse`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `if` node that is not a
//! modifier or ternary (`OnNormalIfUnless`; `elsif` nodes included) unless
//! `EnforcedStyle: case`, skipping `unless` while `Style/UnlessElse`'s raw
//! `Enabled` is truthy, and every `case` (not `case`/`in`) unless
//! `EnforcedStyle: if`. A node with `loc.else` passes; so does an `if`-type
//! node whose `if_branch`/`else_branch` is a `guard_clause?` while
//! `Style/GuardClause` is enabled. The message and correction depend on
//! `Style/EmptyElse`'s `EnforcedStyle`: `empty` gives `MSG_NIL` (sic) and
//! inserts `else; nil; ` before `loc.end`, `nil` gives `MSG_EMPTY` (sic) and
//! inserts `else; `, anything else gives `MSG` and no correction. An
//! `elsif` has no `loc.end`, so the insertion goes before its chain head's
//! `end`. Parser-vs-Prism mapping:
//!
//! * Parser `if` nodes are Prism `IfNode`s whose `if`/`elsif` keyword starts
//!   the node, and `UnlessNode`s whose `unless` keyword does. Parser's
//!   `unless` swaps its branches, so the body is the `else_branch` that
//!   `guard_clause_cop_conflict?` reads.
//! * An `elsif`'s expression is `condition_map`'s join of its keyword with
//!   its body, `loc.begin` (`then`, or a `;` after the condition) or
//!   condition. Under `parser_prism` the translation takes Prism's
//!   `then_keyword_loc` as is, which for an `elsif` without one can be a
//!   stale earlier `then`.

use super::nodes::{Kind, NodeIndex};
use crate::config::value::Value;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CaseNode, IfNode, Node, StatementsNode, UnlessNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/MissingElse";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MissingElse),
    notes: "0 diffs: spec corpus, 5 repos, EnforcedStyle if/case/both and Style/EmptyElse \
            empty/nil, UnlessElse/GuardClause off/pending, Preview, Ruby 2.7/3.4 variants, \
            -a/-A acdiff and edge files (CRLF, BOM, elsif `then`/`;`); other ParserEngines bridge",
};

pub struct MissingElse;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    If,
    Case,
    Both,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EmptyElse {
    Empty,
    Nil,
    Other,
}

struct Settings {
    style: Style,
    /// `unless_else_cop_enabled?`.
    skip_unless: bool,
    /// `@config.cop_enabled?('Style/GuardClause')`.
    guard_clause: bool,
    empty_else: EmptyElse,
    prism: bool,
}

impl super::NativeCop for MissingElse {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let engine = config.parser_engine();
        if engine != "parser_prism" && engine != "parser_whitequark" {
            return Err("unsupported ParserEngine".into());
        }
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s) | Value::Sym(s)) => match s.as_str() {
                "if" => Style::If,
                "case" => Style::Case,
                "both" => Style::Both,
                _ => return Err("unsupported EnforcedStyle".into()),
            },
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        // `empty_else_style`: nil without the key, else `to_sym`.
        let ee = config.for_cop_owned("Style/EmptyElse");
        let empty_else = match ee.get("EnforcedStyle") {
            None => EmptyElse::Other,
            Some(Value::Str(s) | Value::Sym(s)) => match s.as_str() {
                "empty" => EmptyElse::Empty,
                "nil" => EmptyElse::Nil,
                _ => EmptyElse::Other,
            },
            Some(_) => return Err("unsupported Style/EmptyElse EnforcedStyle".into()),
        };
        let unless_else = config.for_cop_owned("Style/UnlessElse");
        Ok(Box::new(Settings {
            style,
            skip_unless: unless_else.enabled().truthy(),
            guard_clause: config.cop_enabled_in_config("Style/GuardClause"),
            empty_else,
            prism: engine == "parser_prism",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            src: &file.source.raw,
            seen: HashSet::new(),
            out: vec![],
        };
        w.walk(file.nodes());
        w.out
    }
}

struct Walker<'a> {
    cfg: &'a Settings,
    src: &'a [u8],
    seen: HashSet<(usize, usize)>,
    out: Vec<Offense>,
}

fn stmts<'pr>(s: Option<StatementsNode<'pr>>) -> Vec<Node<'pr>> {
    s.map(|s| s.body().iter().collect()).unwrap_or_default()
}

/// `guard_clause?` of a Parser branch (one statement; a `begin` of two or
/// more never matches).
fn guard_clause(body: Vec<Node<'_>>) -> bool {
    let Ok([n]) = <[Node<'_>; 1]>::try_from(body) else {
        return false;
    };
    let target = if let Some(a) = n.as_and_node() {
        a.right()
    } else if let Some(o) = n.as_or_node() {
        o.right()
    } else {
        n
    };
    let matched = target.as_return_node().is_some()
        || target.as_break_node().is_some()
        || target.as_next_node().is_some()
        || target.as_call_node().is_some_and(|c| {
            c.receiver().is_none()
                && matches!(c.name().as_slice(), b"raise" | b"fail")
                && !c.block().is_some_and(|b| b.as_block_node().is_some())
        });
    // `single_line?`.
    matched && !target.location().as_slice().contains(&b'\n')
}

impl Walker<'_> {
    fn message(&self, ty: &str) -> String {
        match self.cfg.empty_else {
            EmptyElse::Empty => {
                format!("`{ty}` condition requires an `else`-clause with `nil` in it.")
            }
            EmptyElse::Nil => format!("`{ty}` condition requires an empty `else`-clause."),
            EmptyElse::Other => format!("`{ty}` condition requires an `else`-clause."),
        }
    }

    /// `add_offense(node)` with the `autocorrect` block inserting before the
    /// `end` keyword at `end_kw`.
    fn add(&mut self, ty: &str, range: (usize, usize), end_kw: Option<(usize, usize)>) {
        if !self.seen.insert(range) {
            return;
        }
        let text = match self.cfg.empty_else {
            EmptyElse::Empty => Some("else; nil; "),
            EmptyElse::Nil => Some("else; "),
            EmptyElse::Other => None,
        };
        let corrector = match (text, end_kw) {
            (Some(t), Some((b, e))) => {
                let mut c = Corrector::new(self.src.len());
                c.insert_before(b, e, t).ok().map(|_| c)
            }
            _ => None,
        };
        self.out.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: self.message(ty),
            begin: range.0,
            end: range.1,
            correctable: corrector.is_some(),
            corrector,
            ..Offense::default()
        });
    }

    fn on_if(&mut self, node: &IfNode<'_>) {
        let Some(kw) = node.if_keyword_loc() else {
            return; // ternary
        };
        if kw.start() != node.location().start() || kw.as_slice() != b"if" {
            return; // modifier, or an `elsif` (checked with its head)
        }
        if self.cfg.style == Style::Case {
            return;
        }
        let end_kw = node
            .end_keyword_loc()
            .map(|l| (l.start() as usize, l.end() as usize));
        if node.subsequent().is_none() {
            if !(self.cfg.guard_clause && guard_clause(stmts(node.statements()))) {
                let l = node.location();
                self.add("if", (l.start() as usize, l.end() as usize), end_kw);
            }
            return;
        }
        // The `elsif` chain: only its last link can lack `loc.else`.
        let mut cur = node.subsequent();
        while let Some(sub) = cur {
            let Some(e) = sub.as_if_node() else {
                return;
            };
            if e.subsequent().is_none() {
                let body = stmts(e.statements());
                let range = self.elsif_range(&e, &body);
                if !(self.cfg.guard_clause && guard_clause(body)) {
                    self.add("if", range, end_kw);
                }
                return;
            }
            cur = e.subsequent();
        }
    }

    /// An `elsif` (without an else part) node's Parser expression.
    fn elsif_range(&self, e: &IfNode<'_>, body: &[Node<'_>]) -> (usize, usize) {
        let kw = e.if_keyword_loc().expect("elsif keyword");
        let (ks, ke) = (kw.start() as usize, kw.end() as usize);
        let end_l = if let (Some(first), Some(last)) = (body.first(), body.last()) {
            (
                first.location().start() as usize,
                last.location().end() as usize,
            )
        } else {
            let pred = e.predicate().location();
            let pred = (pred.start() as usize, pred.end() as usize);
            self.parser_begin(e, pred).unwrap_or(pred)
        };
        (ks.min(end_l.0), ke.max(end_l.1))
    }

    /// `loc.begin` of an `elsif` without a body: the `then` token, or a `;`
    /// ending the condition.
    fn parser_begin(&self, e: &IfNode<'_>, pred: (usize, usize)) -> Option<(usize, usize)> {
        let pred_end = pred.1;
        if let Some(t) = e.then_keyword_loc()
            && (self.cfg.prism || t.start() as usize >= pred_end)
        {
            return Some((t.start() as usize, t.end() as usize));
        }
        let limit = e
            .statements()
            .map(|s| s.location().start())
            .or_else(|| e.subsequent().map(|s| s.location().start()))
            .or_else(|| e.end_keyword_loc().map(|l| l.start()))
            .unwrap_or(e.location().end()) as usize;
        let src = self.src;
        let mut i = pred_end;
        if self.cfg.prism {
            // `srange_semicolon`: `\A\s*;` before the body.
            while i < limit && super::util::is_space(src[i]) {
                i += 1;
            }
        } else {
            loop {
                match src.get(i) {
                    Some(b' ' | b'\t' | b'\x0b' | b'\x0c' | b'\r') => i += 1,
                    Some(b'\\') if src.get(i + 1) == Some(&b'\n') => i += 2,
                    Some(b'\\') if src[i + 1..].starts_with(b"\r\n") => i += 3,
                    _ => break,
                }
            }
        }
        (i < limit && src.get(i) == Some(&b';')).then_some((i, i + 1))
    }

    fn on_unless(&mut self, node: &UnlessNode<'_>) {
        let kw = node.unless_keyword_loc();
        if kw.start() != node.location().start() {
            return; // modifier
        }
        if self.cfg.style == Style::Case || self.cfg.skip_unless {
            return;
        }
        if node.else_clause().is_some() {
            return;
        }
        // Parser's `unless` body is its `else_branch`.
        if self.cfg.guard_clause && guard_clause(stmts(node.statements())) {
            return;
        }
        let end_kw = node
            .end_keyword_loc()
            .map(|l| (l.start() as usize, l.end() as usize));
        let l = node.location();
        self.add("if", (l.start() as usize, l.end() as usize), end_kw);
    }

    fn on_case(&mut self, node: &CaseNode<'_>) {
        if self.cfg.style == Style::If || node.else_clause().is_some() {
            return;
        }
        let e = node.end_keyword_loc();
        let l = node.location();
        self.add(
            "case",
            (l.start() as usize, l.end() as usize),
            Some((e.start() as usize, e.end() as usize)),
        );
    }
}

impl Walker<'_> {
    fn walk(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode, Kind::CaseNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_if_node() {
                self.on_if(&node);
            } else if let Some(node) = node.as_unless_node() {
                self.on_unless(&node);
            } else if let Some(node) = node.as_case_node() {
                self.on_case(&node);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(
        src: &str,
        style: Style,
        empty_else: EmptyElse,
    ) -> Vec<(String, String, Option<String>)> {
        let cfg = Settings {
            style,
            skip_unless: true,
            guard_clause: true,
            empty_else,
            prism: false,
        };
        let parse = ruby_prism::parse(src.as_bytes());
        let mut w = Walker {
            cfg: &cfg,
            src: src.as_bytes(),
            seen: HashSet::new(),
            out: vec![],
        };
        w.walk(&NodeIndex::build(&parse.node()));
        w.out
            .into_iter()
            .map(|o| {
                let fixed = o
                    .corrector
                    .map(|c| String::from_utf8(c.rewrite(src.as_bytes())).unwrap());
                (src[o.begin..o.end].to_string(), o.message, fixed)
            })
            .collect()
    }

    #[test]
    fn if_and_case() {
        let r = run(
            "if a\n  b\nend\ncase x\nwhen 1\nend\n",
            Style::Both,
            EmptyElse::Empty,
        );
        assert_eq!(r.len(), 2);
        assert_eq!(r[0].0, "if a\n  b\nend");
        assert_eq!(
            r[0].1,
            "`if` condition requires an `else`-clause with `nil` in it."
        );
        assert_eq!(
            r[0].2.as_deref(),
            Some("if a\n  b\nelse; nil; end\ncase x\nwhen 1\nend\n")
        );
        assert_eq!(
            r[1].1,
            "`case` condition requires an `else`-clause with `nil` in it."
        );
        assert!(run("case x\nwhen 1\nend\n", Style::If, EmptyElse::Nil).is_empty());
        assert!(run("if a\n  b\nend\n", Style::Case, EmptyElse::Nil).is_empty());
    }

    #[test]
    fn elsif_unless_guard_modifier() {
        let r = run(
            "if a\n  b\nelsif c\n  d\nend\n",
            Style::Both,
            EmptyElse::Nil,
        );
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].0, "elsif c\n  d");
        assert_eq!(r[0].1, "`if` condition requires an empty `else`-clause.");
        assert_eq!(
            r[0].2.as_deref(),
            Some("if a\n  b\nelsif c\n  d\nelse; end\n")
        );
        assert!(run("unless a\n  b\nend\n", Style::Both, EmptyElse::Nil).is_empty());
        assert!(run("if a\n  return\nend\n", Style::Both, EmptyElse::Nil).is_empty());
        assert!(run("b if a\nc ? d : e\n", Style::Both, EmptyElse::Nil).is_empty());
        let r = run("if a\n  b\nend\n", Style::Both, EmptyElse::Other);
        assert_eq!(r[0].1, "`if` condition requires an `else`-clause.");
        assert!(r[0].2.is_none());
    }
}
