//! `Layout/IndentationConsistency`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks the children of every Parser `begin`
//! and `kwbegin` node. In Prism terms a Parser `begin` is:
//!
//! * a `StatementsNode` with two or more statements (a body), except the
//!   statements of a `begin ... end` without `rescue`/`ensure`, which are
//!   the `kwbegin`'s own children;
//! * a `ParenthesesNode` (any number of statements);
//! * an `EmbeddedStatementsNode` (`#{}`).
//!
//! A `kwbegin` with `rescue`/`ensure` has a single child and can never
//! report, so only `begin ... end` without them is checked as a `kwbegin`.
//!
//! Bare access modifiers (`private` and friends without arguments, in a
//! macro scope) are skipped and may set the base column; `macro?` follows
//! rubocop-ast's `in_macro_scope?`, tracked top-down while visiting.

use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, display_column, line0};
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/IndentationConsistency";
const MSG: &str = "Inconsistent indentation detected.";
const INDENTATION_WIDTH: &str = "Layout/IndentationWidth";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Normal,
    IndentedInternalMethods,
}

#[derive(Debug)]
pub struct Config {
    style: Style,
    /// `config.cop_enabled?('Layout/IndentationWidth')`.
    indentation_width_enabled: bool,
    indentation: Indentation,
}

pub struct IndentationConsistency;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IndentationConsistency),
    notes: "0 diffs: full harness (10 repo variants, 4 spec suites) and 5 repos x {default, indented_internal_methods, tabs}",
};

impl super::NativeCop for IndentationConsistency {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle").map(|v| v.to_s()).as_deref() {
            Some("normal") => Style::Normal,
            Some("indented_internal_methods") => Style::IndentedInternalMethods,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        Ok(Box::new(Config {
            style,
            indentation_width_enabled: config
                .for_cop(INDENTATION_WIDTH)
                .and_then(|c| c.get("Enabled"))
                .is_some_and(|v| v.truthy()),
            indentation: indentation(config)?,
        }))
    }
}

/// How `AlignmentCorrector` re-indents: `Layout/IndentationStyle` and
/// `Layout/IndentationWidth: Width`.
pub fn indentation(config: &crate::config::Config) -> Result<Indentation, String> {
    let using_tabs = config
        .for_cop("Layout/IndentationStyle")
        .and_then(|c| c.str("EnforcedStyle"))
        == Some("tabs");
    let width = match config
        .for_cop(INDENTATION_WIDTH)
        .and_then(|c| c.get("Width"))
    {
        None => 2,
        Some(v) if v.is_nil() || v.as_bool() == Some(false) => 2,
        Some(crate::config::Value::Int(i)) => *i,
        Some(v) => {
            return Err(format!(
                "unsupported Layout/IndentationWidth Width {}",
                v.to_s()
            ));
        }
    };
    Ok(Indentation { using_tabs, width })
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let strings = StringRanges::new(&file.source.raw, file.parse);
        let mut v = Checker {
            cfg: self,
            file,
            strings,
            stack: vec![],
            heres: vec![],
            scopes: vec![],
            scope: true,
            here: true,
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// A child of a Parser `begin`/`kwbegin`.
#[derive(Clone, Copy)]
struct Item {
    begin: usize,
    end: usize,
    bare_access_modifier: bool,
}

struct Checker<'a, 'f, 'pr> {
    cfg: &'a Config,
    file: &'a super::FileContext<'f>,
    strings: StringRanges,
    /// Prism nodes entered through `visit`.
    stack: Vec<Node<'pr>>,
    /// `in_macro_scope?` at each node of `stack`.
    heres: Vec<bool>,
    scopes: Vec<bool>,
    /// `in_macro_scope?` for a node visited now.
    scope: bool,
    /// `in_macro_scope?` of the node just entered.
    here: bool,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    alignment_corrector::node_range(node)
}

const ACCESS_MODIFIERS: [&[u8]; 4] = [b"public", b"protected", b"private", b"module_function"];

/// `bare_access_modifier?` of a child whose `in_macro_scope?` is `scope`.
fn bare_access_modifier(node: &Node<'_>, scope: bool) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    scope
        && call.receiver().is_none()
        && call.arguments().is_none()
        && call.block().is_none()
        && ACCESS_MODIFIERS.contains(&call.name().as_slice())
}

impl<'a, 'f, 'pr> Checker<'a, 'f, 'pr> {
    fn items(&self, nodes: &[Node<'pr>], scope: bool) -> Vec<Item> {
        nodes
            .iter()
            .map(|n| {
                let (begin, end) = range(n);
                Item {
                    begin,
                    end,
                    bare_access_modifier: bare_access_modifier(n, scope),
                }
            })
            .collect()
    }

    /// The start of the Parser parent of a node whose innermost enclosing
    /// node on the stack is `stack[idx]`; `None` at the root.
    fn parent_start(&self, mut idx: Option<usize>) -> Option<usize> {
        while let Some(i) = idx {
            let n = &self.stack[i];
            if let Some(s) = n.as_statements_node() {
                if s.body().len() >= 2 && !self.statements_belong_to_owner(i) {
                    return Some(range(n).0);
                }
            } else if n.as_block_node().is_none() && n.as_else_node().is_none() {
                if let Some(p) = n.as_program_node() {
                    return (p.statements().body().len() >= 2)
                        .then(|| range(&p.statements().as_node()).0);
                }
                return Some(range(n).0);
            }
            idx = i.checked_sub(1);
        }
        None
    }

    /// Whether the statements at `stack[i]` are the children of a
    /// `kwbegin`/parentheses/interpolation rather than a `begin` of their own.
    fn statements_belong_to_owner(&self, i: usize) -> bool {
        i.checked_sub(1)
            .map(|o| owns_statements(&self.stack[o]))
            .unwrap_or(false)
    }

    fn check(&mut self, nodes: &[Node<'pr>], scope: bool, parent_start: Option<usize>) {
        let children = self.items(nodes, scope);
        match self.cfg.style {
            Style::Normal => {
                let items: Vec<Item> = children
                    .iter()
                    .copied()
                    .filter(|c| !c.bare_access_modifier)
                    .collect();
                let base = self
                    .base_column_for_normal_style(&children, parent_start)
                    .or_else(|| self.governed_base_column(&items));
                self.check_alignment(&items, base);
            }
            Style::IndentedInternalMethods => {
                let mut groups: Vec<Vec<Item>> = vec![vec![]];
                for c in children {
                    if c.bare_access_modifier {
                        groups.push(vec![]);
                    } else {
                        groups.last_mut().unwrap().push(c);
                    }
                }
                for g in groups {
                    let base = self.governed_base_column(&g);
                    self.check_alignment(&g, base);
                }
            }
        }
    }

    fn base_column_for_normal_style(
        &self,
        children: &[Item],
        parent_start: Option<usize>,
    ) -> Option<usize> {
        let first = children.first().filter(|c| c.bare_access_modifier)?;
        let src = self.file.source;
        let access_modifier_indent = display_column(src, first.begin);
        let Some(p) = parent_start else {
            return Some(access_modifier_indent);
        };
        (access_modifier_indent > display_column(src, p)).then_some(access_modifier_indent)
    }

    fn governed_base_column(&self, items: &[Item]) -> Option<usize> {
        if !self.cfg.indentation_width_enabled {
            return None;
        }
        let first = items.first()?;
        if self.indentation_width_enabled_at(first) {
            return None;
        }
        let governed = items
            .iter()
            .find(|i| self.indentation_width_enabled_at(i))?;
        Some(display_column(self.file.source, governed.begin))
    }

    fn indentation_width_enabled_at(&self, item: &Item) -> bool {
        self.file.comment_config.is_none_or(|cc| {
            cc.cop_enabled_at_line(INDENTATION_WIDTH, line0(self.file.source, item.begin))
        })
    }

    fn check_alignment(&mut self, items: &[Item], base: Option<usize>) {
        let Some(base) = base.or_else(|| {
            items
                .first()
                .map(|i| display_column(self.file.source, i.begin))
        }) else {
            return;
        };
        let src = self.file.source;
        let mut prev_line: i64 = -1;
        for cur in items {
            let line = line0(src, cur.begin) as i64;
            if line > prev_line && begins_its_line(src, cur.begin) {
                let delta = base as i64 - display_column(src, cur.begin) as i64;
                if delta != 0 {
                    self.register(cur, delta);
                }
            }
            prev_line = line;
        }
    }

    fn register(&mut self, item: &Item, delta: i64) {
        let within_earlier = self
            .offenses
            .iter()
            .any(|o| item.begin >= o.begin && item.end <= o.end);
        if !self.seen.insert((item.begin, item.end)) {
            return;
        }
        let (edits, corrector) = if within_earlier {
            (vec![], None)
        } else {
            let src = &self.file.source.raw;
            let edits = alignment_corrector::correct(
                src,
                &self.strings,
                item.begin,
                item.end,
                delta,
                false,
                self.cfg.indentation,
            );
            let corrector = alignment_corrector::corrector(src, |c| {
                alignment_corrector::correct_into(
                    c,
                    src,
                    &self.strings,
                    item.begin,
                    item.end,
                    delta,
                    false,
                    self.cfg.indentation,
                )
            });
            (edits, corrector)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: item.begin,
            end: item.end,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }

    /// The stack index of `node` when it is the node last entered.
    fn self_index(&self, node: &Node<'pr>) -> Option<usize> {
        let t = self.top()?;
        let n = &self.stack[t];
        (std::mem::discriminant(n) == std::mem::discriminant(node) && range(n) == range(node))
            .then_some(t)
    }

    /// `in_macro_scope?` at `node` and the stack index of its enclosing node.
    fn position(&self, node: &Node<'pr>) -> (bool, Option<usize>) {
        match self.self_index(node) {
            Some(i) => (self.heres[i], i.checked_sub(1)),
            None => (self.scope, self.top()),
        }
    }

    /// `stack.len() - 1`, or `None`.
    fn top(&self) -> Option<usize> {
        self.stack.len().checked_sub(1)
    }
}

/// Nodes whose statements are their own Parser children (no `begin` of
/// their own): `begin ... end` without `rescue`/`ensure`, parentheses and
/// interpolations.
fn owns_statements(n: &Node<'_>) -> bool {
    if let Some(b) = n.as_begin_node() {
        return b.begin_keyword_loc().is_some()
            && b.rescue_clause().is_none()
            && b.ensure_clause().is_none();
    }
    n.as_parentheses_node().is_some() || n.as_embedded_statements_node().is_some()
}

/// The statements inside a parentheses or interpolation body.
fn body_nodes<'pr>(body: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    match body {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    }
}

impl<'a, 'f, 'pr> Visit<'pr> for Checker<'a, 'f, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.here = self.scope;
        self.scopes.push(self.scope);
        self.heres.push(self.here);
        // Statements are transparent: a statement's Parser parent is the
        // body's owner (or the `begin`, which is in the same scope).
        if node.as_statements_node().is_none() {
            self.scope = false;
        }
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
        self.heres.pop();
        self.scope = self.scopes.pop().unwrap_or(false);
    }

    fn visit_program_node(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_program_node(self, node);
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        // The owner: the enclosing node on the stack (the statements
        // themselves are on it when visited through `visit`).
        let mut owner = self.top();
        if let Some(i) = owner
            && self.stack[i].as_statements_node().is_some()
            && range(&self.stack[i]) == range(&node.as_node())
        {
            owner = i.checked_sub(1);
        }
        let owned = owner.is_some_and(|o| owns_statements(&self.stack[o]));
        let body: Vec<Node<'pr>> = node.body().iter().collect();
        if !owned && body.len() >= 2 {
            let parent_start = match owner.map(|o| &self.stack[o]) {
                None => None,
                Some(o) if o.as_program_node().is_some() => None,
                // The Parser parent is the `rescue`/`ensure`, which starts
                // where the body does.
                Some(o) if o.as_begin_node().is_some() => Some(range(&node.as_node()).0),
                Some(_) => self.parent_start(owner),
            };
            let scope = self.scope;
            self.check(&body, scope, parent_start);
        }
        ruby_prism::visit_statements_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        let (here, parent) = self.position(&node.as_node());
        if owns_statements(&node.as_node()) {
            let body: Vec<Node<'pr>> = node
                .statements()
                .map(|s| s.body().iter().collect())
                .unwrap_or_default();
            let parent_start = self.parent_start(parent);
            self.check(&body, here, parent_start);
            self.scope = here;
        } else {
            self.scope = false;
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'pr>) {
        let (here, parent) = self.position(&node.as_node());
        let body = body_nodes(node.body());
        let parent_start = self.parent_start(parent);
        self.check(&body, here, parent_start);
        self.scope = here;
        ruby_prism::visit_parentheses_node(self, node);
    }

    fn visit_embedded_statements_node(&mut self, node: &ruby_prism::EmbeddedStatementsNode<'pr>) {
        let body: Vec<Node<'pr>> = node
            .statements()
            .map(|s| s.body().iter().collect())
            .unwrap_or_default();
        let (_, parent) = self.position(&node.as_node());
        let parent_start = self.parent_start(parent);
        self.check(&body, false, parent_start);
        ruby_prism::visit_embedded_statements_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_module_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_singleton_class_node(self, node);
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        // Parser: (block (send ...) args body); the block sits where the
        // call does, and `Class.new do ... end` is a class-like scope.
        let n = self.stack.len();
        let call_here = n >= 2 && self.heres[n - 2];
        let ctor = n >= 2 && class_constructor(&self.stack[n - 2]);
        self.scope = call_here || ctor;
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.scope = self.here;
        ruby_prism::visit_lambda_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let here = self.here;
        self.scope = false;
        self.visit(&node.predicate());
        self.scope = here;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit(&s);
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        let here = self.here;
        self.scope = false;
        self.visit(&node.predicate());
        self.scope = here;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.else_clause() {
            self.visit(&s.as_node());
        }
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        // An `else` body's Parser parent is the `if`/`case`/`rescue`; only
        // an `if` is a macro-scope wrapper.
        let owner = match self.self_index(&node.as_node()) {
            Some(i) => i.checked_sub(1),
            None => self.top(),
        };
        self.scope = owner.is_some_and(|i| {
            let o = &self.stack[i];
            (o.as_if_node().is_some() || o.as_unless_node().is_some()) && self.heres[i]
        });
        ruby_prism::visit_else_node(self, node);
    }
}

/// rubocop-ast's `class_constructor?` for the call a block belongs to:
/// `Class.new`, `Module.new`, `Struct.new` or `Data.define` on a top-level
/// constant.
fn class_constructor(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    let Some(recv) = call.receiver() else {
        return false;
    };
    let name = if let Some(c) = recv.as_constant_read_node() {
        c.name().as_slice().to_vec()
    } else if let Some(p) = recv.as_constant_path_node() {
        if p.parent().is_some() {
            return false;
        }
        match p.name() {
            Some(n) => n.as_slice().to_vec(),
            None => return false,
        }
    } else {
        return false;
    };
    let method = call.name().as_slice();
    match name.as_slice() {
        b"Class" | b"Module" | b"Struct" => method == b"new",
        b"Data" => method == b"define",
        _ => false,
    }
}
