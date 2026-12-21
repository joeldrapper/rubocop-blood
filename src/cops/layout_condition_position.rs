//! `Layout/ConditionPosition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` for every Parser `if` node (`if`,
//! `unless`, each `elsif`; not ternaries) and `on_while` for `while` and
//! `until` (not the `begin ... end while` forms, which are `while_post`).
//! It skips modifier forms (`loc.end` is nil; an `elsif` has no `end` but is
//! neither `if?` nor `unless?`, so it is checked) and nodes whose condition
//! starts on the keyword's line, then flags the condition with
//! ``Place the condition on the same line as `<keyword>`.``
//!
//! The correction inserts `" #{condition.source}"` after the keyword and
//! removes the condition: from its start up to the body when the body
//! (`if_branch` for `if`/`unless`, the loop body for loops) starts on the
//! condition's last line, else its whole lines with the final newline.
//! Parser-vs-Prism mapping:
//!
//! * Modifier forms (and pattern guards, which Prism nests as modifier
//!   `if`/`unless`) are the nodes whose keyword does not start the node.
//! * The body's start is the first statement's start (Parser's implicit
//!   `begin` starts there too).

use super::util::{line0, whole_lines_removal};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{IfNode, Location, Node, StatementsNode, UnlessNode, UntilNode, WhileNode};

pub const COP_NAME: &str = "Layout/ConditionPosition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ConditionPosition),
    notes: "0 diffs incl. edits: spec corpus (9 offenses), 75 edge cases (Parser and Prism engines, CRLF, Latin-1) and all 10 corpus variants plain/-a/-A (none offend there); native autocorrect on",
};

pub struct ConditionPosition;

struct Settings;

impl super::NativeCop for ConditionPosition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        if config.parser_engine() != "parser_prism" && config.parser_engine() != "parser_whitequark"
        {
            return Err("unsupported ParserEngine".into());
        }
        Ok(Box::new(Settings))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { file, out: vec![] };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::IfNode,
            super::nodes::Kind::UnlessNode,
            super::nodes::Kind::WhileNode,
            super::nodes::Kind::UntilNode,
        ]) {
            let n = nodes.node(id);
            if let Some(n) = n.as_if_node() {
                w.visit_if_node(&n);
            } else if let Some(n) = n.as_unless_node() {
                w.visit_unless_node(&n);
            } else if let Some(n) = n.as_while_node() {
                w.visit_while_node(&n);
            } else if let Some(n) = n.as_until_node() {
                w.visit_until_node(&n);
            }
        }
        w.out
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    out: Vec<Offense>,
}

fn first_statement(s: Option<StatementsNode<'_>>) -> Option<usize> {
    s.and_then(|s| s.body().iter().next())
        .map(|n| n.location().start() as usize)
}

impl Walker<'_, '_> {
    /// `check(node)` for a node whose keyword starts it (not a modifier).
    fn check(&mut self, keyword: &Location<'_>, condition: &Node<'_>, body: Option<usize>) {
        let src = self.file.source;
        let kw_begin = keyword.start() as usize;
        let kw_end = keyword.end() as usize;
        let cond = condition.location();
        let (cb, ce) = (cond.start() as usize, cond.end() as usize);
        // `single_line_condition?`
        if line0(src, kw_begin) == line0(src, cb) {
            return;
        }
        let kw_text = src.text(kw_begin, kw_end);
        let message = format!("Place the condition on the same line as `{kw_text}`.");

        let mut text = b" ".to_vec();
        src.buffer_bytes(cb, ce, &mut text);
        let mut c = Corrector::new(src.raw.len());
        let _ = c.insert_after(kw_begin, kw_end, text);
        // `removal_range`
        match body {
            Some(bb) if line0(src, bb) == line0(src, ce) => {
                let _ = c.remove(cb, bb);
            }
            _ => {
                let e = whole_lines_removal(&src.raw, cb, ce);
                let _ = c.remove(e.begin, e.end);
            }
        }
        self.out.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: cb,
            end: ce,
            correctable: true,
            corrector: Some(c),
            // A clobbered correction (nested offending `if`s) is reported
            // at the visited node, which starts with the keyword.
            visited_at: Some(kw_begin),
            ..Default::default()
        });
    }
}

impl Walker<'_, '_> {
    fn visit_if_node(&mut self, node: &IfNode<'_>) {
        // Ternaries have no keyword; modifiers don't start with theirs.
        if let Some(kw) = node.if_keyword_loc()
            && kw.start() == node.location().start()
        {
            self.check(&kw, &node.predicate(), first_statement(node.statements()));
        }
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'_>) {
        let kw = node.unless_keyword_loc();
        if kw.start() == node.location().start() {
            self.check(&kw, &node.predicate(), first_statement(node.statements()));
        }
    }

    fn visit_while_node(&mut self, node: &WhileNode<'_>) {
        let kw = node.while_keyword_loc();
        if kw.start() == node.location().start() {
            self.check(&kw, &node.predicate(), first_statement(node.statements()));
        }
    }

    fn visit_until_node(&mut self, node: &UntilNode<'_>) {
        let kw = node.until_keyword_loc();
        if kw.start() == node.location().start() {
            self.check(&kw, &node.predicate(), first_statement(node.statements()));
        }
    }
}
