//! `Style/RedundantSelfAssignmentBranch`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback on the Parser gem's AST,
//! `on_lvasgn`: a local variable write whose value is an `if` node (`if`,
//! `unless`, ternary; `use_if_and_else_branch?` is true for all of them), the
//! write being a statement (`statement?`), neither branch a non-empty `begin`
//! and the else branch not an `elsif`, where one branch's source is the
//! variable's name. The offense is that branch; the correction replaces the
//! `if` node with `<other branch or nil> <if|unless> <condition>`, plus the
//! heredoc body when the other branch is a heredoc string.
//!
//! Prism to Parser:
//!
//! * Only `LocalVariableWriteNode` has a value (`rescue => e`, `for x`,
//!   multiple and op-assignments have none in Parser).
//! * Branches: a `StatementsNode` with one statement is that statement, with
//!   several a `begin` (multiple statements), with none `nil`; a
//!   `ParenthesesNode` is a `begin` whose children are empty only for `()`.
//!   For `unless`, rubocop-ast's `if_branch` is the `unless` body (it undoes
//!   Parser's swap), so its correction inverts the condition: reproduced. An
//!   `elsif` is a Prism `IfNode` as the subsequent.
//! * `statement?` asks about the Parser parent. Several statements are an
//!   implicit `begin` (true) unless they sit in parentheses or `#{}` (false).
//!   A single statement's parent is the Prism container: the program (`nil`),
//!   `begin`/`def`/block/lambda/class/module/`class <<`/rescue clause/
//!   `ensure` bodies, non-ternary `if`/`unless`/`elsif` branches, `case`
//!   else, `when`/`in`/`while`/`until`/`for` bodies, and a rescue modifier's
//!   body are true; ternary branches, parentheses, `#{}`, `BEGIN`/`END`, a
//!   rescue modifier's rescue value and every expression position are false.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/RedundantSelfAssignmentBranch";
pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantSelfAssignmentBranch),
    status: super::Status::Verified,
    notes: "0 diffs (no options): copdiff 67/67, difftest repos+specs, -a/-A repos+mini, Enabled: true without --only; edge file (all statement?/parent positions, unless, elsif, (), heredoc/xstr, CRLF, multibyte, &., numblock/itblock) at 2.7/3.3/3.4, parser_prism and parser_whitequark; `unless` correction inverts the condition as upstream does",
};

const MSG: &str = "Remove the self-assignment branch.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantSelfAssignmentBranch;

impl super::NativeCop for RedundantSelfAssignmentBranch {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters. `safe_autocorrect?`: `Safe` and `SafeAutoCorrect`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(file.source, &file.parse.node());
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &crate::source::SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        src: &source.raw,
        buffer: std::cell::OnceCell::new(),
        statements: HashSet::new(),
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    /// [`crate::source::SourceFile::buffer_source`], computed on first use.
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    /// Starts of the local variable writes whose Parser parent makes them a
    /// statement (`statement?`), marked by their containers.
    statements: HashSet<usize>,
    offenses: Vec<Offense>,
}

/// A Parser branch of an `if` node, from Prism.
enum Branch<'pr> {
    /// No branch (`nil`).
    Nil,
    /// A `begin` with children (several statements, or non-empty
    /// parentheses): `multiple_statements?`.
    Multiple,
    /// Any other single node, with its Parser range and heredoc end.
    Node(Node<'pr>),
}

fn statements_branch<'pr>(s: Option<StatementsNode<'pr>>) -> Branch<'pr> {
    let Some(s) = s else {
        return Branch::Nil;
    };
    let body = s.body();
    match body.len() {
        0 => Branch::Nil,
        1 => node_branch(body.iter().next().unwrap()),
        _ => Branch::Multiple,
    }
}

fn node_branch(n: Node<'_>) -> Branch<'_> {
    match n.as_parentheses_node() {
        Some(p) if p.body().is_some() => Branch::Multiple,
        _ => Branch::Node(n),
    }
}

/// `loc.heredoc_end.end_pos` when `n` is a `str`/`dstr`/`xstr` heredoc.
fn heredoc_end(src: &[u8], n: &Node<'_>) -> Option<usize> {
    let (open, close) = if let Some(s) = n.as_string_node() {
        (s.opening_loc(), s.closing_loc())
    } else if let Some(s) = n.as_interpolated_string_node() {
        (s.opening_loc(), s.closing_loc())
    } else if let Some(s) = n.as_x_string_node() {
        (Some(s.opening_loc()), Some(s.closing_loc()))
    } else {
        let s = n.as_interpolated_x_string_node()?;
        (Some(s.opening_loc()), Some(s.closing_loc()))
    };
    if !open?.as_slice().starts_with(b"<<") {
        return None;
    }
    let close = close?;
    let mut end = close.end() as usize;
    let begin = close.start() as usize;
    if end > begin && src[end - 1] == b'\n' {
        end -= 1;
        if end > begin && src[end - 1] == b'\r' {
            end -= 1;
        }
    }
    Some(end)
}

impl Checker<'_> {
    /// `Node#source`: the raw range `begin..end` as Parser's buffer holds it
    /// (UTF-8, CRLF as LF).
    fn buffer_slice(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => self.src[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        }
    }

    /// Marks the writes among `s`'s statements whose Parser parent is a
    /// statement body: always for several statements (an implicit `begin`),
    /// for one only when `single` (the container itself).
    fn mark(&mut self, s: Option<StatementsNode<'_>>, single: bool) {
        let Some(s) = s else { return };
        let body = s.body();
        if body.len() > 1 || single {
            for n in body.iter() {
                if let Some(w) = n.as_local_variable_write_node() {
                    self.statements.insert(w.location().start() as usize);
                }
            }
        }
    }

    /// A `def`/block/class/... body: statements, or an implicit `begin`
    /// (marked when visited).
    fn mark_body(&mut self, body: Option<Node<'_>>) {
        if let Some(s) = body.and_then(|b| b.as_statements_node()) {
            self.mark(Some(s), true);
        }
    }

    fn self_assign(&self, name: &[u8], b: &Branch<'_>) -> bool {
        match b {
            Branch::Node(n) => {
                let l = n.location();
                &self.src[l.start() as usize..l.end() as usize] == name
            }
            _ => false,
        }
    }

    fn on_lvasgn(&mut self, node: &ruby_prism::LocalVariableWriteNode<'_>) {
        let value = node.value();
        let (if_branch, else_branch, condition, elsif) = if let Some(n) = value.as_if_node() {
            let (else_branch, elsif) = match n.subsequent() {
                None => (Branch::Nil, false),
                Some(s) => match s.as_else_node() {
                    Some(e) => (statements_branch(e.statements()), false),
                    None => {
                        let elsif = s.as_if_node().is_some();
                        (node_branch(s), elsif)
                    }
                },
            };
            (
                statements_branch(n.statements()),
                else_branch,
                n.predicate(),
                elsif,
            )
        } else if let Some(n) = value.as_unless_node() {
            // rubocop-ast's `if_branch`/`else_branch` undo Parser's swap for
            // `unless`, so the correction keeps the keyword the wrong way
            // round (`foo = unless c; foo; end` becomes `foo = nil unless c`).
            (
                statements_branch(n.statements()),
                statements_branch(n.else_clause().and_then(|e| e.statements())),
                n.predicate(),
                false,
            )
        } else {
            return;
        };
        if !self
            .statements
            .contains(&(node.location().start() as usize))
        {
            return;
        }
        if matches!(if_branch, Branch::Multiple) || matches!(else_branch, Branch::Multiple) || elsif
        {
            return;
        }
        let name = node.name().as_slice();
        let (offense, opposite, keyword) = if self.self_assign(name, &if_branch) {
            (if_branch, else_branch, "unless")
        } else if self.self_assign(name, &else_branch) {
            (else_branch, if_branch, "if")
        } else {
            return;
        };
        let Branch::Node(offense) = offense else {
            return;
        };
        let mut replacement = match &opposite {
            Branch::Node(n) => {
                let l = n.location();
                self.buffer_slice(l.start() as usize, l.end() as usize)
            }
            _ => b"nil".to_vec(),
        };
        replacement.push(b' ');
        replacement.extend_from_slice(keyword.as_bytes());
        replacement.push(b' ');
        let cl = condition.location();
        replacement.extend(self.buffer_slice(cl.start() as usize, cl.end() as usize));
        if let Branch::Node(n) = &opposite
            && let Some(end) = heredoc_end(self.src, n)
        {
            let from = n.location().end() as usize;
            replacement.extend(self.buffer_slice(from, end));
        }
        let vl = value.location();
        let ol = offense.location();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: ol.start() as usize,
            end: ol.end() as usize,
            correctable: true,
            edits: vec![Edit {
                begin: vl.start() as usize,
                end: vl.end() as usize,
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.on_lvasgn(node);
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_program_node(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        self.mark(Some(node.statements()), true);
        ruby_prism::visit_program_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        self.mark(node.statements(), true);
        if let Some(e) = node.else_clause() {
            self.mark(e.statements(), true);
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        self.mark(node.statements(), true);
        ruby_prism::visit_rescue_node(self, node);
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        self.mark(node.statements(), true);
        ruby_prism::visit_ensure_node(self, node);
    }

    fn visit_rescue_modifier_node(&mut self, node: &ruby_prism::RescueModifierNode<'pr>) {
        // Parser: `(rescue body (resbody nil nil value) nil)`; only the body's
        // parent is a statement body.
        if let Some(w) = node.expression().as_local_variable_write_node() {
            self.statements.insert(w.location().start() as usize);
        }
        ruby_prism::visit_rescue_modifier_node(self, node);
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.mark_body(node.body());
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.mark_body(node.body());
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.mark_body(node.body());
        ruby_prism::visit_lambda_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.mark_body(node.body());
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.mark_body(node.body());
        ruby_prism::visit_module_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.mark_body(node.body());
        ruby_prism::visit_singleton_class_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        // A ternary's branches (one statement each) are not statements.
        if node.if_keyword_loc().is_some() {
            self.mark(node.statements(), true);
            if let Some(e) = node.subsequent().and_then(|s| s.as_else_node()) {
                self.mark(e.statements(), true);
            }
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.mark(node.statements(), true);
        if let Some(e) = node.else_clause() {
            self.mark(e.statements(), true);
        }
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_case_node(&mut self, node: &ruby_prism::CaseNode<'pr>) {
        if let Some(e) = node.else_clause() {
            self.mark(e.statements(), true);
        }
        ruby_prism::visit_case_node(self, node);
    }

    fn visit_case_match_node(&mut self, node: &ruby_prism::CaseMatchNode<'pr>) {
        if let Some(e) = node.else_clause() {
            self.mark(e.statements(), true);
        }
        ruby_prism::visit_case_match_node(self, node);
    }

    fn visit_when_node(&mut self, node: &ruby_prism::WhenNode<'pr>) {
        self.mark(node.statements(), true);
        ruby_prism::visit_when_node(self, node);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        self.mark(node.statements(), true);
        ruby_prism::visit_in_node(self, node);
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        self.mark(node.statements(), true);
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        self.mark(node.statements(), true);
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'pr>) {
        self.mark(node.statements(), true);
        ruby_prism::visit_for_node(self, node);
    }

    fn visit_pre_execution_node(&mut self, node: &ruby_prism::PreExecutionNode<'pr>) {
        self.mark(node.statements(), false);
        ruby_prism::visit_pre_execution_node(self, node);
    }

    fn visit_post_execution_node(&mut self, node: &ruby_prism::PostExecutionNode<'pr>) {
        self.mark(node.statements(), false);
        ruby_prism::visit_post_execution_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&file, &result.node())
    }

    fn corrected(src: &str) -> String {
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = run(src).into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        out
    }

    #[test]
    fn corrections() {
        for (src, fixed) in [
            ("foo = c ? bar : foo\n", "foo = bar if c\n"),
            ("foo = c ? foo : bar\n", "foo = bar unless c\n"),
            ("foo = unless c\n  foo\nend\n", "foo = nil unless c\n"),
            (
                "foo = if c\n  foo\nelse\n  <<~T\n    x\n  T\nend\n",
                "foo = <<~T unless c\n    x\n  T\n",
            ),
            (
                "def m\n  foo = c ? foo : bar\nend\n",
                "def m\n  foo = bar unless c\nend\n",
            ),
        ] {
            assert_eq!(corrected(src), fixed, "{src:?}");
        }
    }

    #[test]
    fn no_offenses() {
        for src in [
            "x ? (foo = c ? foo : bar) : y\n",
            "(a; foo = c ? foo : bar)\n",
            "baz = foo = c ? foo : bar\n",
            "foo = c ? (bar) : foo\n",
            "foo = if c\n  bar\nelsif d\n  baz\nelse\n  foo\nend\n",
            "END { foo = c ? foo : bar }\n",
            "x rescue foo = c ? foo : bar\n",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }
}
