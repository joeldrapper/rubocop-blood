//! `Lint/RedundantRequireStatement`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags `(send nil? :require (str
//! #redundant_feature?))` when the send is a statement (`statement?`), and
//! removes it: a send that is the body of a modifier `if`/`unless`/`while`/
//! `until` gets `insert_after(parent, "\nend")` plus the removal of the send
//! with the spaces (and newlines) after it; any other send gets
//! `range_for_statement_removal` (its whole lines when nothing but a comment
//! shares them, else the send and the spaces after it). The features depend
//! on `TargetRubyVersion` (`enumerator` always; `thread` 2.1+; `rational`,
//! `complex` 2.2+; `ruby2_keywords` 2.7+; `fiber` 3.1+; `set` 3.2+;
//! `pathname` 4.0+).
//!
//! Parser-vs-Prism mapping:
//!
//! * The send = a Prism CallNode with no receiver, named `require`, one
//!   argument that is a StringNode (Parser's `str`; `'a' 'b'` is an
//!   InterpolatedStringNode, Parser's `dstr`), and no block (a literal block
//!   makes the send a `block`'s child, never its body; a block-pass is a
//!   second argument in Parser). The feature is the StringNode's unescaped
//!   value, as Parser's `str` value.
//! * `statement?` asks about the send's Parser parent. Prism puts a
//!   statement in a StatementsNode; Parser wraps two or more statements in a
//!   `begin`, which counts, so only a lone statement looks at the
//!   StatementsNode's owner:
//!   - no parent (ProgramNode), `begin` (ParenthesesNode,
//!     EmbeddedStatementsNode: `#{}` is a `begin` in Parser), `kwbegin`/
//!     `rescue`/`ensure`/`resbody` bodies (BeginNode, RescueNode,
//!     EnsureNode, and their ElseNode), `if`/`unless`/`while`/`until`
//!     bodies, `case`/`case_match` else branches (ElseNode), `when`/`in`
//!     bodies, `for`, block (BlockNode, LambdaNode), `class`/`module`/
//!     `sclass` and `def` bodies count;
//!   - a ternary's branches (IfNode without `if_keyword_loc`, and its
//!     ElseNode), an endless def's body (DefNode with `equal_loc`),
//!     `preexe`/`postexe` (BEGIN/END) do not.
//! * A send anywhere else (an argument, a condition, an assignment value,
//!   either side of a `rescue` modifier) is not a statement, except directly
//!   under `^(...)` (Prism's PinnedExpressionNode, Parser's `(pin (begin
//!   ...))`) or a ParenthesesNode.
//! * `modifier_form?` = an `if`/`unless` without `end_keyword_loc` (not
//!   `elsif`, not a ternary), or a `while`/`until` without `end_keyword_loc`;
//!   `begin ... end while x` holds a BeginNode, never the send.
//! * Ranges: `range_with_surrounding_space(side: :right)` skips `[ \t]`
//!   and then, with `newlines`, `\n` (a CRLF is one `\n` in Parser's buffer);
//!   the whole-lines removal is `util::whole_lines_removal`.

use super::util::{is_space, offense, whole_lines_removal};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, StatementsNode, Visit};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/RedundantRequireStatement";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantRequireStatement),
    notes: "0 diffs: spec corpus, corpus (own/default config), TargetRubyVersion 2.0/3.2/4.0 \
            variants, -a/-A autocorrect (repos and specs); 2.0-4.0 edge cases incl. CRLF/BOM",
};

const MSG: &str = "Remove unnecessary `require` statement.";

pub struct RedundantRequireStatement;

pub struct Cfg {
    ruby: f64,
}

impl super::NativeCop for RedundantRequireStatement {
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
            ruby: config.target_ruby_version(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            src: &file.source.raw,
            stack: vec![],
            decided: HashMap::new(),
            offenses: vec![],
        };
        // Only a candidate `require` can be flagged; the walk (with its
        // stack and statement contexts) runs only when the file has one.
        if !file.nodes().calls().any(|(_, c)| w.candidate(&c)) {
            return vec![];
        }
        w.visit(&file.parse.node());
        w.offenses
    }
}

impl Cfg {
    /// `redundant_feature?`.
    fn redundant_feature(&self, name: &[u8]) -> bool {
        let v = self.ruby;
        name == b"enumerator"
            || (v >= 2.1 && name == b"thread")
            || (v >= 2.2 && (name == b"rational" || name == b"complex"))
            || (v >= 2.7 && name == b"ruby2_keywords")
            || (v >= 3.1 && name == b"fiber")
            || (v >= 3.2 && name == b"set")
            || (v >= 4.0 && name == b"pathname")
    }
}

/// How a statement-position send relates to its Parser parent.
#[derive(Clone, Copy)]
enum Ctx {
    /// `statement?` is false.
    NotStatement,
    /// A statement; the parent is not a modifier form.
    Statement,
    /// A statement whose parent is a modifier `if`/`unless`/`while`/`until`
    /// at these bytes.
    Modifier(usize, usize),
}

struct Walker<'a, 'pr> {
    cfg: &'a Cfg,
    src: &'a [u8],
    /// Prism ancestors (every node `visit` enters).
    stack: Vec<Node<'pr>>,
    /// Contexts of candidate sends that are lone or listed statements, by
    /// start offset.
    decided: HashMap<usize, Ctx>,
    offenses: Vec<Offense>,
}

fn is_ternary_if(node: &Node<'_>) -> bool {
    node.as_if_node()
        .is_some_and(|i| i.if_keyword_loc().is_none())
}

impl<'pr> Walker<'_, 'pr> {
    /// `redundant_require_statement?`.
    fn candidate(&self, call: &CallNode<'_>) -> bool {
        if call.receiver().is_some()
            || call.block().is_some()
            || call.name().as_slice() != b"require"
        {
            return false;
        }
        let Some(args) = call.arguments() else {
            return false;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return false;
        }
        let Some(arg) = args.iter().next() else {
            return false;
        };
        arg.as_string_node()
            .is_some_and(|s| self.cfg.redundant_feature(s.unescaped()))
    }

    /// The context of a lone statement, from the StatementsNode's owner.
    fn lone_statement_ctx(&self) -> Ctx {
        // The owner: the nearest ancestor that is not the StatementsNode
        // itself (it is on the stack when its owner visits it as a node).
        let mut it = self
            .stack
            .iter()
            .rev()
            .skip_while(|n| n.as_statements_node().is_some());
        let Some(owner) = it.next() else {
            return Ctx::Statement;
        };
        let parent = it.next();
        match owner {
            Node::IfNode { .. } => {
                let i = owner.as_if_node().unwrap();
                match i.if_keyword_loc() {
                    None => Ctx::NotStatement,
                    Some(k) if k.as_slice() == b"if" && i.end_keyword_loc().is_none() => {
                        Ctx::Modifier(i.location().start() as usize, i.location().end() as usize)
                    }
                    Some(_) => Ctx::Statement,
                }
            }
            Node::UnlessNode { .. } => {
                let u = owner.as_unless_node().unwrap();
                if u.end_keyword_loc().is_none() {
                    Ctx::Modifier(u.location().start() as usize, u.location().end() as usize)
                } else {
                    Ctx::Statement
                }
            }
            Node::WhileNode { .. } => {
                let w = owner.as_while_node().unwrap();
                if w.end_keyword_loc().is_none() {
                    Ctx::Modifier(w.location().start() as usize, w.location().end() as usize)
                } else {
                    Ctx::Statement
                }
            }
            Node::UntilNode { .. } => {
                let u = owner.as_until_node().unwrap();
                if u.end_keyword_loc().is_none() {
                    Ctx::Modifier(u.location().start() as usize, u.location().end() as usize)
                } else {
                    Ctx::Statement
                }
            }
            Node::ElseNode { .. } => {
                if parent.is_some_and(is_ternary_if) {
                    Ctx::NotStatement
                } else {
                    Ctx::Statement
                }
            }
            Node::DefNode { .. } => {
                if owner.as_def_node().unwrap().equal_loc().is_some() {
                    Ctx::NotStatement
                } else {
                    Ctx::Statement
                }
            }
            Node::ProgramNode { .. }
            | Node::ParenthesesNode { .. }
            | Node::EmbeddedStatementsNode { .. }
            | Node::BeginNode { .. }
            | Node::RescueNode { .. }
            | Node::EnsureNode { .. }
            | Node::CaseNode { .. }
            | Node::CaseMatchNode { .. }
            | Node::WhenNode { .. }
            | Node::InNode { .. }
            | Node::ForNode { .. }
            | Node::BlockNode { .. }
            | Node::LambdaNode { .. }
            | Node::ClassNode { .. }
            | Node::ModuleNode { .. }
            | Node::SingletonClassNode { .. } => Ctx::Statement,
            _ => Ctx::NotStatement,
        }
    }

    fn on_send(&mut self, call: &CallNode<'pr>) {
        if !self.candidate(call) {
            return;
        }
        let loc = call.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let ctx = match self.decided.get(&begin) {
            Some(&ctx) => ctx,
            None => {
                // Not in a StatementsNode: the stack ends with the call and
                // its Prism parent.
                let parent = self.stack.len().checked_sub(2).map(|i| &self.stack[i]);
                match parent {
                    Some(Node::PinnedExpressionNode { .. } | Node::ParenthesesNode { .. }) => {
                        Ctx::Statement
                    }
                    _ => Ctx::NotStatement,
                }
            }
        };
        let o = match ctx {
            Ctx::NotStatement => return,
            Ctx::Statement => {
                let edit = self.statement_removal(begin, end);
                offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.to_string(),
                    begin,
                    end,
                    Some(vec![edit]),
                )
            }
            Ctx::Modifier(parent_begin, parent_end) => {
                let mut c = Corrector::new(self.src.len());
                let _ = c.insert_after(parent_begin, parent_end, "\nend");
                let stop = self.skip_space_right(end, true);
                let _ = c.remove(begin, stop);
                Offense {
                    corrector: Some(c),
                    ..offense(
                        COP_NAME,
                        Severity::Warning,
                        MSG.to_string(),
                        begin,
                        end,
                        Some(vec![]),
                    )
                }
            }
        };
        self.offenses.push(o);
    }

    /// `range_for_statement_removal`.
    fn statement_removal(&self, begin: usize, end: usize) -> Edit {
        let src = self.src;
        let mut p = end;
        while p < src.len() && src[p] != b'\n' && is_space(src[p]) {
            p += 1;
        }
        let rest_ok = p >= src.len() || src[p] == b'\n' || src[p] == b'#';
        if begins_its_line_raw(src, begin) && rest_ok {
            whole_lines_removal(src, begin, end)
        } else {
            Edit {
                begin,
                end: self.skip_space_right(end, false),
                replacement: vec![],
                replacement_json: None,
            }
        }
    }

    /// `range_with_surrounding_space(side: :right)`'s end position.
    fn skip_space_right(&self, mut pos: usize, newlines: bool) -> usize {
        let src = self.src;
        while pos < src.len() && matches!(src[pos], b' ' | b'\t') {
            pos += 1;
        }
        if newlines {
            loop {
                if src.get(pos) == Some(&b'\n') {
                    pos += 1;
                } else if src.get(pos) == Some(&b'\r') && src.get(pos + 1) == Some(&b'\n') {
                    pos += 2;
                } else {
                    break;
                }
            }
        }
        pos
    }

    fn statements(&mut self, node: &StatementsNode<'pr>) {
        let body = node.body();
        let multi = body.len() > 1;
        let mut lone = None;
        for stmt in body.iter() {
            if let Some(call) = stmt.as_call_node()
                && self.candidate(&call)
            {
                let begin = call.location().start() as usize;
                let ctx = if multi {
                    Ctx::Statement
                } else {
                    *lone.get_or_insert_with(|| self.lone_statement_ctx())
                };
                self.decided.insert(begin, ctx);
            }
        }
    }
}

/// `Util#begins_its_line?` on the raw source.
fn begins_its_line_raw(src: &[u8], byte: usize) -> bool {
    let start = src[..byte]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    src[start..byte].iter().all(|&b| is_space(b))
}

impl<'pr> Visit<'pr> for Walker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        self.statements(node);
        ruby_prism::visit_statements_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
