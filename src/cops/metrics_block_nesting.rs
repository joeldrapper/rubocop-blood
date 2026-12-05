//! `Metrics/BlockNesting` (`lib/rubocop/cop/metrics/block_nesting.rb` in
//! rubocop 1.92.3).
//!
//! Upstream walks the whole Parser AST from the root, adding one level for
//! each `case`, `case_match`, `if` (not an `elsif`; a modifier `if`/`unless`
//! only with `CountModifierForms`; a ternary always), `while`, `until` (and
//! their `begin ... end` forms), `for` and `resbody` node, and with
//! `CountBlocks` each `block`/`numblock`/`itblock`. Every such node deeper
//! than `Max` is an offense unless its range lies inside one already
//! reported (`part_of_ignored_node?`, a range check, not ancestry), and a
//! reported node is only ignored when no directive disables its offense
//! (`add_offense` yields its block only then).
//!
//! On Prism's AST:
//!
//! * Parser wraps a call with a literal block in the `block` node, so the
//!   call's receiver and arguments are one level deeper too:
//!   `a.map { }.select { }` nests the `map` block inside the `select` one.
//! * A `rescue` clause is a `resbody` around its exception list, variable
//!   and body (Prism chains the clauses; Parser has them as siblings). Its
//!   range ends at the body, else at the `then`/`;` after the clause head
//!   (as the Parser gem or Prism's Parser translation sees it), else at the
//!   variable, the exceptions or the keyword. `a rescue b` has a `resbody`
//!   around `b`, from the keyword.
//! * Prism's `elsif` runs to the shared `end`; Parser's has no `end` of its
//!   own and ends at its `else` part, else its body, else its `then`/`;`
//!   (found as for a `resbody`), else its condition.
//! * A pattern guard (`in x if y`) is Prism's `IfNode` but Parser's
//!   `if_guard`, which does not count.

use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::*;

pub const COP_NAME: &str = "Metrics/BlockNesting";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BlockNesting),
    notes: "0 diffs: spec corpus 20, edge files x 60 configs (Max 0/1/2/3/5 x CountBlocks x CountModifierForms x Ruby 2.7/3.4/parser_prism), 5 repos own+default 338, 21 stress variants on default repos (1.16M offenses)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct BlockNesting;

impl super::NativeCop for BlockNesting {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let max = cop_config
            .int("Max")
            .ok_or_else(|| "Max is not an integer".to_string())?;
        let flag = |key| cop_config.get(key).is_some_and(|v| v.truthy());
        Ok(Box::new(Configured {
            max,
            count_blocks: flag("CountBlocks"),
            count_modifier_forms: flag("CountModifierForms"),
        }))
    }
}

struct Configured {
    max: i64,
    count_blocks: bool,
    count_modifier_forms: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut walker = Walker {
            cop: self,
            file,
            src: &file.source.raw,
            prism: file.config.parser_engine() == "parser_prism",
            level: 0,
            ignored: vec![],
            offenses: vec![],
        };
        walker.visit(&file.parse.node());
        walker.offenses
    }
}

struct Walker<'a, 'f> {
    cop: &'a Configured,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    /// Parsed by Prism's Parser translation (target Ruby 3.3+), not the
    /// Parser gem: they end an empty `resbody` differently.
    prism: bool,
    level: i64,
    /// Ranges of the reported nodes (`ignore_node`).
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    /// `check_nesting_level` for a node upstream considers; returns the
    /// level to restore after its children.
    fn consider(&mut self, begin: usize, end: usize, counts: bool) -> i64 {
        let saved = self.level;
        if counts {
            self.level += 1;
        }
        let max = self.cop.max;
        if self.level > max
            && !self.ignored.iter().any(|&(b, e)| b <= begin && e >= end)
            && !self
                .offenses
                .iter()
                .any(|o| o.begin == begin && o.end == end)
        {
            self.offenses.push(super::util::offense(
                COP_NAME,
                Severity::Refactor,
                format!("Avoid more than {max} levels of block nesting."),
                begin,
                end,
                None,
            ));
            if self.file.enabled_lines(COP_NAME, begin, end) {
                self.ignored.push((begin, end));
            }
        }
        saved
    }

    fn consider_node(&mut self, node: &Location<'_>, counts: bool) -> i64 {
        self.consider(node.start() as usize, node.end() as usize, counts)
    }

    fn consider_block(&mut self, loc: &Location<'_>) -> Option<i64> {
        self.cop.count_blocks.then(|| self.consider_node(loc, true))
    }

    /// Where Parser's `resbody` ends for a clause without a body: at its
    /// `then` token (`then`, or a `;` right after the clause head), else at
    /// the head's last part.
    fn resbody_end(&self, r: &RescueNode<'_>, tail: Option<usize>) -> usize {
        if let Some(st) = r.statements() {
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
            // `srange_semicolon(find_start_offset, find_end_offset)`: never
            // `then`.
            let stop = r
                .subsequent()
                .map(|s| s.location().start() as usize)
                .or(tail)
                .unwrap_or(head + 1);
            if let Some(end) = self.prism_semicolon(head, stop) {
                return end;
            }
        } else {
            if let Some(t) = r.then_keyword_loc() {
                return t.end() as usize;
            }
            if let Some(end) = self.parser_semicolon(head) {
                return end;
            }
        }
        head
    }

    /// Where Parser's `if` for an `elsif` ends. It has no `end` of its own
    /// (Prism's `elsif` runs to the shared `end`), so `condition_map` ends
    /// it at the `else` part (the nested `elsif`, else the `else` body,
    /// else the `else` keyword), else at the body, else at its `then`
    /// token, else at the condition.
    fn elsif_end(&self, node: &IfNode<'_>) -> usize {
        if let Some(sub) = node.subsequent() {
            if let Some(elsif) = sub.as_if_node() {
                return self.elsif_end(&elsif);
            }
            if let Some(e) = sub.as_else_node() {
                return match e.statements() {
                    Some(st) => st.location().end() as usize,
                    None => e.else_keyword_loc().end() as usize,
                };
            }
        }
        if let Some(st) = node.statements() {
            return st.location().end() as usize;
        }
        if let Some(t) = node.then_keyword_loc() {
            return t.end() as usize;
        }
        let head = node.predicate().location().end() as usize;
        let semicolon = if self.prism {
            // Up to the `end` (there is no body or `else` part here).
            let stop = node
                .end_keyword_loc()
                .map_or(self.src.len(), |l| l.start() as usize);
            self.prism_semicolon(head, stop)
        } else {
            self.parser_semicolon(head)
        };
        semicolon.unwrap_or(head)
    }

    /// Prism's translation's `srange_semicolon(head, stop)`: the end of a
    /// `;` that follows `head` after any whitespace, newlines included.
    fn prism_semicolon(&self, head: usize, stop: usize) -> Option<usize> {
        let stop = stop.min(self.src.len());
        let mut i = head;
        while i < stop
            && matches!(
                self.src[i],
                b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r'
            )
        {
            i += 1;
        }
        (i < stop && self.src[i] == b';').then_some(i + 1)
    }

    /// The Parser gem's `then` rule taking a `;` term (not a newline) right
    /// after `head`: the end of that `;`.
    fn parser_semicolon(&self, head: usize) -> Option<usize> {
        let mut i = head;
        while i < self.src.len() {
            match self.src[i] {
                b' ' | b'\t' | b'\x0b' | b'\x0c' => i += 1,
                b'\\' if self.src.get(i + 1) == Some(&b'\n') => i += 2,
                b'\\' if self.src[i + 1..].starts_with(b"\r\n") => i += 3,
                _ => break,
            }
        }
        (self.src.get(i) == Some(&b';')).then_some(i + 1)
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        let begin = node.location().start() as usize;
        let saved = match node.if_keyword_loc() {
            None => self.consider_node(&node.location(), true), // ternary
            Some(kw) if kw.as_slice() == b"elsif" => {
                let end = self.elsif_end(node);
                self.consider(begin, end, false)
            }
            Some(_) if node.end_keyword_loc().is_none() => {
                self.consider_node(&node.location(), self.cop.count_modifier_forms)
            }
            Some(_) => self.consider_node(&node.location(), true),
        };
        ruby_prism::visit_if_node(self, node);
        self.level = saved;
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        let counts = node.end_keyword_loc().is_some() || self.cop.count_modifier_forms;
        let saved = self.consider_node(&node.location(), counts);
        ruby_prism::visit_unless_node(self, node);
        self.level = saved;
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        // `in pattern if guard`: an `if_guard`/`unless_guard`, not an `if`.
        let pattern = node.pattern();
        if let Some(guard) = pattern.as_if_node() {
            if let Some(st) = guard.statements() {
                self.visit_statements_node(&st);
            }
            self.visit(&guard.predicate());
        } else if let Some(guard) = pattern.as_unless_node() {
            if let Some(st) = guard.statements() {
                self.visit_statements_node(&st);
            }
            self.visit(&guard.predicate());
        } else {
            self.visit(&pattern);
        }
        if let Some(st) = node.statements() {
            self.visit_statements_node(&st);
        }
    }

    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        let saved = self.consider_node(&node.location(), true);
        ruby_prism::visit_case_node(self, node);
        self.level = saved;
    }

    fn visit_case_match_node(&mut self, node: &CaseMatchNode<'pr>) {
        let saved = self.consider_node(&node.location(), true);
        ruby_prism::visit_case_match_node(self, node);
        self.level = saved;
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        let saved = self.consider_node(&node.location(), true);
        ruby_prism::visit_while_node(self, node);
        self.level = saved;
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        let saved = self.consider_node(&node.location(), true);
        ruby_prism::visit_until_node(self, node);
        self.level = saved;
    }

    fn visit_for_node(&mut self, node: &ForNode<'pr>) {
        let saved = self.consider_node(&node.location(), true);
        ruby_prism::visit_for_node(self, node);
        self.level = saved;
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if let Some(st) = node.statements() {
            self.visit_statements_node(&st);
        }
        // Prism's translation looks for the `;` up to what follows the
        // clauses.
        let tail = node
            .else_clause()
            .map(|n| n.location().start() as usize)
            .or_else(|| node.ensure_clause().map(|n| n.location().start() as usize))
            .or_else(|| node.end_keyword_loc().map(|l| l.start() as usize));
        let mut clause = node.rescue_clause();
        while let Some(r) = clause {
            let begin = r.keyword_loc().start() as usize;
            let end = self.resbody_end(&r, tail);
            let saved = self.consider(begin, end, true);
            for e in r.exceptions().iter() {
                self.visit(&e);
            }
            if let Some(var) = r.reference() {
                self.visit(&var);
            }
            if let Some(st) = r.statements() {
                self.visit_statements_node(&st);
            }
            self.level = saved;
            clause = r.subsequent();
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(e) = node.ensure_clause() {
            self.visit_ensure_node(&e);
        }
    }

    fn visit_rescue_modifier_node(&mut self, node: &RescueModifierNode<'pr>) {
        self.visit(&node.expression());
        let rescued = node.rescue_expression();
        let begin = node.keyword_loc().start() as usize;
        let saved = self.consider(begin, rescued.location().end() as usize, true);
        self.visit(&rescued);
        self.level = saved;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let saved = if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            self.consider_block(&node.location())
        } else {
            None
        };
        ruby_prism::visit_call_node(self, node);
        if let Some(saved) = saved {
            self.level = saved;
        }
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let saved = if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            self.consider_block(&node.location())
        } else {
            None
        };
        ruby_prism::visit_super_node(self, node);
        if let Some(saved) = saved {
            self.level = saved;
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        let saved = if node.block().is_some() {
            self.consider_block(&node.location())
        } else {
            None
        };
        ruby_prism::visit_forwarding_super_node(self, node);
        if let Some(saved) = saved {
            self.level = saved;
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let saved = self.consider_block(&node.location());
        ruby_prism::visit_lambda_node(self, node);
        if let Some(saved) = saved {
            self.level = saved;
        }
    }
}
