//! `Layout/EmptyLineAfterMultilineCondition` (rubocop 1.92.3), matched
//! directly on Prism's AST.
//!
//! Upstream flags a multiline condition (`condition.multiline?`) whose next
//! line is not blank (`processed_source[last_line].blank?`) and is not the
//! line the following code starts on (`body_on_line?`), for:
//!
//! | upstream | Prism | following code |
//! |---|---|---|
//! | `on_if`, not ternary, not modifier (`if`, `unless`, `elsif`) | `IfNode`/`UnlessNode` whose location starts at its keyword | `if_branch`: the node's own statements (rubocop-ast swaps `unless` branches back) |
//! | `on_if` modifier, `followed_by_statement?` | the same nodes starting before the keyword, not the last statement of a `StatementsNode` | `right_sibling`: the next statement |
//! | `on_while`/`on_until` (`do`/`end` form) | `WhileNode`/`UntilNode` starting at its keyword | `body` |
//! | `on_while`/`on_until` modifier and `on_while_post`/`on_until_post` | the same nodes starting before the keyword (`begin ... end while` included), followed by a statement | `right_sibling` |
//! | `on_case`: each `when` whose conditions span lines | `CaseNode` `WhenNode`s (not `case`/`in`) | the `when` body |
//! | `on_rescue`: each `resbody` with two or more exceptions spanning lines | `RescueNode` chain of a `BeginNode` (modifier `rescue` has no exceptions) | the `resbody` body |
//!
//! `followed_by_statement?` (`parent` is `begin`/`kwbegin` with a right
//! sibling) holds exactly for a statement of a Prism `StatementsNode` other
//! than its last: two or more statements are always a Parser `begin` (or
//! `kwbegin`'s own children), including parentheses and `#{}`. Pattern
//! guards (`in x if y`) are `IfNode`s in Prism but `if_guard` in Parser, so
//! they are skipped.
//!
//! Offense ranges: the condition, the `when` (keyword to the end of its body,
//! else of its last condition: Parser's `keyword_map` ignores `then`), the
//! `resbody` (`rescue_body_map`: body, else `then` token, else variable,
//! else last exception; the `then` token differs by `ParserEngine` as in
//! `Lint/ShadowedException`). The correction is `insert_after` of `"\n"` on
//! `range_by_whole_lines` of the condition (last `when` condition / last
//! exception).
//!
//! `blank?` is RuboCop's `String#blank?` (`lstrip.empty?`: `\0`, `\t`,
//! `\n`, `\v`, `\f`, `\r`, space), or ActiveSupport's
//! (`/\A[[:space:]]*\z/`) when a plugin loads it (`rubocop-discourse`,
//! detected through the shared `nil_methods`), which also defines
//! `nil.blank?` as true. Without it, a next line that does not exist (the
//! condition ends on the last line of a file with no final newline, or the
//! next line is the `__END__` that `processed_source.lines` drops) raises
//! `NoMethodError` in the callback, reproduced as a cop error at the
//! callback's node (offenses the callback added before stay).

use super::util::{column, line_end_of, line_start_of, line0};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, CaseNode, InNode, Node, RescueNode, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/EmptyLineAfterMultilineCondition";

const MSG: &str = "Use empty line after multiline condition.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&EmptyLineAfterMultilineCondition),
    notes: "",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyLineAfterMultilineCondition;

struct Cfg {
    whitequark: bool,
    active_support: bool,
}

impl super::NativeCop for EmptyLineAfterMultilineCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let whitequark = match config.parser_engine().as_str() {
            "parser_whitequark" => true,
            "parser_prism" => false,
            e => return Err(format!("ParserEngine {e}")),
        };
        // `nil.methods` holds `blank?` exactly when ActiveSupport's
        // `object/blank` is loaded; unknown `require`s go to the bridge.
        let active_support = super::util::nil_methods(cop_config, config)?.contains(&b"blank?"[..]);
        Ok(Box::new(Cfg {
            whitequark,
            active_support,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            src: &file.source.raw,
            data_start: file.parse.data_loc().map(|l| l.start() as usize),
            seen: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    data_start: Option<usize>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A raised `NoMethodError` (`nil.blank?`).
struct Raised;

fn start(n: &Node<'_>) -> usize {
    n.location().start() as usize
}

fn end(n: &Node<'_>) -> usize {
    n.location().end() as usize
}

fn first_statement<'pr>(s: Option<StatementsNode<'pr>>) -> Option<Node<'pr>> {
    s.and_then(|s| s.body().iter().next())
}

impl Walker<'_, '_> {
    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    /// `processed_source[line].blank?` for the line after the one holding
    /// `byte`; `Err` where that line is `nil` and `nil.blank?` raises.
    fn next_line_empty(&self, byte: usize) -> Result<bool, Raised> {
        let src = self.src;
        let Some(nl) = src[byte.min(src.len())..].iter().position(|&b| b == b'\n') else {
            return self.nil_blank();
        };
        let begin = byte + nl + 1;
        if self.data_start == Some(begin) {
            return self.nil_blank();
        }
        let stop = src[begin..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(src.len(), |p| begin + p);
        let text = &src[begin..stop];
        if !self.cfg.active_support {
            return Ok(text
                .iter()
                .all(|&b| matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')));
        }
        Ok(match std::str::from_utf8(text) {
            Ok(s) => s.chars().all(crate::unicode::is_space),
            Err(_) => text.iter().all(|&b| super::util::is_space(b)),
        })
    }

    fn nil_blank(&self) -> Result<bool, Raised> {
        if self.cfg.active_support {
            Ok(true)
        } else {
            Err(Raised)
        }
    }

    fn raise(&self, at: usize) {
        let src = self.file.source;
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line0(src, at) as u64 + 1),
            column: Some(column(src, at) as u64),
            class: "NoMethodError".into(),
            message: "undefined method `blank?' for nil".into(),
        });
    }

    /// `add_offense(begin..end, &autocorrect(node))`, where `node` ends at
    /// `fix_end` and starts at `fix_start`.
    fn add(&mut self, begin: usize, end: usize, fix_start: usize, fix_end: usize) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        // `insert_after(range_by_whole_lines(node.source_range), "\n")`.
        let mut corrector = Corrector::new(self.src.len());
        let _ = corrector.insert_after(
            line_start_of(self.file.source, fix_start),
            line_end_of(self.src, fix_end),
            "\n",
        );
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }

    /// `check_condition(condition, following_node)`, from the callback of
    /// the node starting at `callback`.
    fn check_condition(&mut self, callback: usize, cond: &Node<'_>, following: Option<usize>) {
        let (cb, ce) = (start(cond), end(cond));
        let last = self.line(ce);
        if self.line(cb) == last {
            return;
        }
        match self.next_line_empty(ce) {
            Err(Raised) => return self.raise(callback),
            Ok(true) => return,
            Ok(false) => {}
        }
        if following.is_some_and(|f| self.line(f) == last) {
            return;
        }
        self.add(cb, ce, cb, ce);
    }

    /// The modifier forms of `on_if`, `on_while` and `on_while_post`, for a
    /// statement followed by `next`.
    fn modifier_followed(&mut self, stmt: &Node<'_>, next: &Node<'_>) {
        let s = start(stmt);
        let cond = if let Some(n) = stmt.as_if_node() {
            n.if_keyword_loc()
                .filter(|k| k.start() as usize != s)
                .map(|_| n.predicate())
        } else if let Some(n) = stmt.as_unless_node() {
            (n.unless_keyword_loc().start() as usize != s).then(|| n.predicate())
        } else if let Some(n) = stmt.as_while_node() {
            (n.while_keyword_loc().start() as usize != s).then(|| n.predicate())
        } else if let Some(n) = stmt.as_until_node() {
            (n.until_keyword_loc().start() as usize != s).then(|| n.predicate())
        } else {
            None
        };
        if let Some(cond) = cond {
            self.check_condition(s, &cond, Some(start(next)));
        }
    }

    fn on_case(&mut self, node: &CaseNode<'_>) {
        for w in node.conditions().iter() {
            let Some(w) = w.as_when_node() else { continue };
            let conds: Vec<Node<'_>> = w.conditions().iter().collect();
            let (Some(first), Some(last)) = (conds.first(), conds.last()) else {
                continue;
            };
            let last_line = self.line(end(last));
            if self.line(start(first)) == last_line {
                continue;
            }
            match self.next_line_empty(end(last)) {
                Err(Raised) => return self.raise(node.location().start() as usize),
                Ok(true) => continue,
                Ok(false) => {}
            }
            let body = w.statements();
            if first_statement(w.statements()).is_some_and(|b| self.line(start(&b)) == last_line) {
                continue;
            }
            let begin = w.when_keyword_loc().start() as usize;
            let stop = body
                .and_then(|s| s.body().iter().last())
                .map_or(end(last), |b| end(&b));
            self.add(begin, stop, start(last), end(last));
        }
    }

    fn on_rescue(&mut self, node: &BeginNode<'_>, first: RescueNode<'_>) {
        let first_keyword = first.keyword_loc().start() as usize;
        let mut cur = Some(first);
        while let Some(r) = cur {
            cur = r.subsequent();
            let exceptions: Vec<Node<'_>> = r.exceptions().iter().collect();
            if exceptions.len() <= 1 {
                continue;
            }
            let last = &exceptions[exceptions.len() - 1];
            let last_line = self.line(end(last));
            if self.line(start(&exceptions[0])) == last_line {
                continue;
            }
            match self.next_line_empty(end(last)) {
                Err(Raised) => {
                    // The Parser `rescue` node starts at the body, else at
                    // the first `rescue`.
                    let at = first_statement(node.statements())
                        .map(|n| start(&n))
                        .unwrap_or(first_keyword);
                    return self.raise(at);
                }
                Ok(true) => continue,
                Ok(false) => {}
            }
            if first_statement(r.statements()).is_some_and(|b| self.line(start(&b)) == last_line) {
                continue;
            }
            let (b, e) = self.resbody_range(node, &r);
            self.add(b, e, start(last), end(last));
        }
    }

    /// The Parser `resbody`'s expression (`rescue_body_map`), as
    /// `Lint/ShadowedException` builds it.
    fn resbody_range(&self, node: &BeginNode<'_>, r: &RescueNode<'_>) -> (usize, usize) {
        let begin = r.keyword_loc().start() as usize;
        if let Some(last) = r.statements().and_then(|s| s.body().iter().last()) {
            return (begin, end(&last));
        }
        let after = r
            .reference()
            .map(|n| n.location().end())
            .or_else(|| r.exceptions().iter().last().map(|n| n.location().end()))
            .unwrap_or(r.keyword_loc().end()) as usize;
        let then = if self.cfg.whitequark {
            r.then_keyword_loc().map(|t| t.end() as usize).or_else(|| {
                let mut i = after;
                while i < self.src.len() && matches!(self.src[i], b' ' | b'\t') {
                    i += 1;
                }
                (self.src.get(i) == Some(&b';')).then_some(i + 1)
            })
        } else {
            // `srange_semicolon(find_start_offset, find_end_offset)`.
            let limit = r
                .subsequent()
                .map(|s| s.location().start())
                .or_else(|| node.else_clause().map(|e| e.location().start()))
                .or_else(|| node.ensure_clause().map(|e| e.location().start()))
                .or_else(|| node.end_keyword_loc().map(|e| e.start()))
                .map(|x| x as usize)
                .unwrap_or(after + 1)
                .min(self.src.len());
            let mut i = after;
            while i < limit && super::util::is_space(self.src[i]) {
                i += 1;
            }
            (i < limit && self.src[i] == b';').then_some(i + 1)
        };
        (begin, then.unwrap_or(after))
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let body: Vec<Node<'pr>> = node.body().iter().collect();
        for pair in body.windows(2) {
            self.modifier_followed(&pair[0], &pair[1]);
        }
        ruby_prism::visit_statements_node(self, node);
    }

    /// `on_if` (not ternary, not modifier): `check_condition(condition,
    /// if_branch)`.
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let s = node.location().start() as usize;
        if node
            .if_keyword_loc()
            .is_some_and(|k| k.start() as usize == s)
        {
            let body = first_statement(node.statements()).map(|b| start(&b));
            self.check_condition(s, &node.predicate(), body);
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        let s = node.location().start() as usize;
        if node.unless_keyword_loc().start() as usize == s {
            let body = first_statement(node.statements()).map(|b| start(&b));
            self.check_condition(s, &node.predicate(), body);
        }
        ruby_prism::visit_unless_node(self, node);
    }

    /// `on_while` (not modifier): `check_condition(condition, body)`.
    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        let s = node.location().start() as usize;
        if node.while_keyword_loc().start() as usize == s {
            let body = first_statement(node.statements()).map(|b| start(&b));
            self.check_condition(s, &node.predicate(), body);
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        let s = node.location().start() as usize;
        if node.until_keyword_loc().start() as usize == s {
            let body = first_statement(node.statements()).map(|b| start(&b));
            self.check_condition(s, &node.predicate(), body);
        }
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        self.on_case(node);
        ruby_prism::visit_case_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if let Some(first) = node.rescue_clause() {
            self.on_rescue(node, first);
        }
        ruby_prism::visit_begin_node(self, node);
    }

    /// A pattern guard is Parser's `if_guard`/`unless_guard`, not an `if`.
    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        let pattern = node.pattern();
        if let Some(g) = pattern.as_if_node() {
            self.visit(&g.predicate());
            if let Some(s) = g.statements() {
                self.visit_statements_node(&s);
            }
        } else if let Some(g) = pattern.as_unless_node() {
            self.visit(&g.predicate());
            if let Some(s) = g.statements() {
                self.visit_statements_node(&s);
            }
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}
