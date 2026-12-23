//! `Layout/AccessModifierIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks the bare access modifiers among the
//! children of the body of every `class`, `sclass`, `module` and `block`
//! (not `numblock`/`itblock`) whose body is a Parser `begin`. In Prism terms
//! such a body is a `StatementsNode` with two or more statements, or with a
//! single `ParenthesesNode` (whose statements are then the children). A body
//! with `rescue`/`ensure` is a `rescue`/`ensure` node in Parser, never checked.
//!
//! `bare_access_modifier?` needs `in_macro_scope?`: always true in a class
//! body, and for a block the block's own `in_macro_scope?` (or its being a
//! `Class.new`-style constructor). That is tracked top-down while visiting,
//! mapping Prism nodes onto their Parser counterparts: statements, arguments
//! and `else` clauses are transparent, a call with a literal block stands for
//! the Parser `block`.
//!
//! Columns are characters (`Range#column`, a BOM not counting on line 1, as
//! `RangeHelp#effective_column`); the correction is upstream's
//! `AlignmentCorrector.correct` without tab indentation.

use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{column, is_class_constructor_send, line0};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, Visit};
use std::cell::OnceCell;

pub const COP_NAME: &str = "Layout/AccessModifierIndentation";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Indent,
    Outdent,
}

#[derive(Debug)]
pub struct Config {
    style: Style,
    /// `Alignment#configured_indentation_width`.
    width: i64,
    indentation: Indentation,
    /// Parser emits `numblock` (target Ruby 2.7+) and `itblock` (3.4+).
    numblock: bool,
    itblock: bool,
}

pub struct AccessModifierIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AccessModifierIndentation),
    notes: "Verified 0 diffs: spec corpus (20), src+default own config (123), stress \
            configs outdent / IndentationWidth 4 / outdent+3 / IndentationWidth.Width 4 / \
            tabs+width 1 (5352-5413 each), Prism 3.4 (62), adversarial (CRLF, BOM, \
            multibyte, binary, tabs, heredocs, directives, numblock/itblock at Ruby \
            2.6-3.4); -a/-A identical. Bridge: unknown EnforcedStyle, non-integer width.",
};

impl super::NativeCop for AccessModifierIndentation {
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
            Some("indent") => Style::Indent,
            Some("outdent") => Style::Outdent,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        // `cop_config['IndentationWidth'] ||
        //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let width_value = [
            cop_config.get("IndentationWidth"),
            config
                .for_cop("Layout/IndentationWidth")
                .and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        let width = match width_value {
            None => 2,
            Some(crate::config::Value::Int(i)) => *i,
            Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
        };
        let ruby = config.target_ruby_version();
        Ok(Box::new(Config {
            style,
            width,
            indentation: super::layout_indentation_consistency::indentation(config)?,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl Config {
    fn expected_indent_offset(&self) -> i64 {
        match self.style {
            Style::Outdent => 0,
            Style::Indent => self.width,
        }
    }

    fn style_name(&self) -> &'static str {
        match self.style {
            Style::Indent => "Indent",
            Style::Outdent => "Outdent",
        }
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // Only bare access modifiers are flagged: without one, skip the walk
        // (its `in_macro_scope?` state machine stays as it is).
        if !file
            .nodes()
            .of(super::nodes::Kind::CallNode)
            .any(|(_, n)| bare_access_modifier_declaration(n))
        {
            return vec![];
        }
        let mut v = Checker {
            cfg: self,
            file,
            bom_line1: file.source.raw.starts_with(b"\xEF\xBB\xBF"),
            strings: OnceCell::new(),
            scope: true,
            here: true,
            saved: vec![],
            offenses: vec![],
        };
        Walker(&mut v).visit(&file.parse.node());
        v.offenses
    }
}

const ACCESS_MODIFIERS: [&[u8]; 4] = [b"public", b"protected", b"private", b"module_function"];

/// `(send nil? {:public :protected :private :module_function})`.
fn bare_access_modifier_declaration(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    call.receiver().is_none()
        && call.arguments().is_none()
        && call.block().is_none()
        && ACCESS_MODIFIERS.contains(&call.name().as_slice())
}

/// The children of a body that is a Parser `begin`, or `None`.
fn begin_children<'pr>(body: Option<Node<'pr>>) -> Option<Vec<Node<'pr>>> {
    let stmts = body?.as_statements_node()?;
    let nodes: Vec<Node<'pr>> = stmts.body().iter().collect();
    if nodes.len() >= 2 {
        return Some(nodes);
    }
    let paren = nodes.first()?.as_parentheses_node()?;
    Some(match paren.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    })
}

struct Checker<'a, 'f> {
    cfg: &'a Config,
    file: &'a super::FileContext<'f>,
    bom_line1: bool,
    strings: OnceCell<StringRanges>,
    /// `in_macro_scope?` for the Parser node visited next.
    scope: bool,
    /// `in_macro_scope?` of the node just entered.
    here: bool,
    saved: Vec<bool>,
    offenses: Vec<Offense>,
}

/// Prism nodes with no Parser node of their own: their children sit where
/// they do.
fn transparent(node: &Node<'_>) -> bool {
    node.as_statements_node().is_some()
        || node.as_arguments_node().is_some()
        || node.as_else_node().is_some()
}

impl<'a, 'f> Checker<'a, 'f> {
    /// `RangeHelp#effective_column`.
    fn effective_column(&self, byte: usize) -> i64 {
        let c = column(self.file.source, byte) as i64;
        if self.bom_line1 && line0(self.file.source, byte) == 0 {
            c - 1
        } else {
            c
        }
    }

    /// `check_body(body, node)` for a node starting at `node_start` whose
    /// indentation base starts at `base`; `scope` is `in_macro_scope?` of the
    /// body's children.
    fn check_body(&mut self, body: Option<Node<'_>>, node_start: usize, base: usize, scope: bool) {
        if !scope {
            return;
        }
        let Some(children) = begin_children(body) else {
            return;
        };
        let src = self.file.source;
        let node_line = line0(src, node_start);
        for child in children
            .iter()
            .filter(|c| bare_access_modifier_declaration(c))
        {
            let (b, e) = alignment_corrector::node_range(child);
            if line0(src, b) == node_line {
                continue;
            }
            let offset = self.effective_column(b) - self.effective_column(base);
            let delta = self.cfg.expected_indent_offset() - offset;
            if delta == 0 {
                continue;
            }
            let strings = self
                .strings
                .get_or_init(|| StringRanges::new(&src.raw, self.file.parse));
            let edits = alignment_corrector::correct(
                &src.raw,
                strings,
                b,
                e,
                delta,
                false,
                self.cfg.indentation,
            );
            let corrector = alignment_corrector::corrector(&src.raw, |c| {
                alignment_corrector::correct_into(
                    c,
                    &src.raw,
                    strings,
                    b,
                    e,
                    delta,
                    false,
                    self.cfg.indentation,
                )
            });
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: format!(
                    "{} access modifiers like `{}`.",
                    self.cfg.style_name(),
                    src.text(b, e)
                ),
                begin: b,
                end: e,
                correctable: !edits.is_empty(),
                edits,
                corrector,
                ..Default::default()
            });
        }
    }

    /// Visits `node` as a child whose `in_macro_scope?` is `scope`.
    fn visit_in(&mut self, node: &Node<'_>, scope: bool) {
        let s = self.scope;
        self.scope = scope;
        Walker(self).visit(node);
        self.scope = s;
    }

    /// A Parser `block` (a call or `super` with a literal block): `here` is
    /// its `in_macro_scope?`, `ctor` whether it is a `Class.new`-style block.
    fn block(
        &mut self,
        block: &ruby_prism::BlockNode<'_>,
        node_start: usize,
        here: bool,
        ctor: bool,
    ) {
        let body_scope = here || ctor;
        let kind = super::util::block_kind(block);
        let is_block = match kind {
            super::util::BlockKind::Block => true,
            super::util::BlockKind::Numblock => !self.cfg.numblock,
            super::util::BlockKind::Itblock => !self.cfg.itblock,
        };
        if is_block {
            self.check_body(
                block.body(),
                node_start,
                block.closing_loc().start() as usize,
                body_scope,
            );
        }
        if let Some(p) = block.parameters() {
            self.visit_in(&p, false);
        }
        if let Some(b) = block.body() {
            self.visit_in(&b, body_scope);
        }
    }

    fn class_like(&mut self, start: usize, keyword: Location<'_>, body: Option<Node<'_>>) {
        self.check_body(body, start, keyword.start() as usize, true);
    }
}

/// The visitor proper, generic over the tree's lifetime.
struct Walker<'c, 'a, 'f>(&'c mut Checker<'a, 'f>);

impl<'pr> Visit<'pr> for Walker<'_, '_, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let c = &mut *self.0;
        c.saved.push(c.scope);
        c.here = c.scope;
        if !transparent(&node) {
            c.scope = false;
        }
    }

    fn visit_branch_node_leave(&mut self) {
        let c = &mut *self.0;
        c.scope = c.saved.pop().unwrap_or(false);
    }

    fn visit_program_node(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        self.0.scope = true;
        ruby_prism::visit_program_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.0.class_like(
            node.location().start() as usize,
            node.class_keyword_loc(),
            node.body(),
        );
        self.0.scope = true;
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.0.class_like(
            node.location().start() as usize,
            node.module_keyword_loc(),
            node.body(),
        );
        self.0.scope = true;
        ruby_prism::visit_module_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.0.class_like(
            node.location().start() as usize,
            node.class_keyword_loc(),
            node.body(),
        );
        self.0.scope = true;
        ruby_prism::visit_singleton_class_node(self, node);
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let here = self.0.here;
        // The receiver and arguments are children of the Parser `send`.
        let ctor = is_class_constructor_send(node);
        if let Some(r) = node.receiver() {
            self.0.visit_in(&r, ctor);
        }
        if let Some(a) = node.arguments() {
            self.0.visit_in(&a.as_node(), ctor);
        }
        if let Some(b) = node.block() {
            match b.as_block_node() {
                Some(block) => {
                    self.0
                        .block(&block, node.location().start() as usize, here, ctor);
                }
                None => self.0.visit_in(&b, ctor),
            }
        }
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let here = self.0.here;
        if let Some(a) = node.arguments() {
            self.0.visit_in(&a.as_node(), false);
        }
        if let Some(b) = node.block() {
            match b.as_block_node() {
                Some(block) => {
                    self.0
                        .block(&block, node.location().start() as usize, here, false);
                }
                None => self.0.visit_in(&b, false),
            }
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        let here = self.0.here;
        if let Some(block) = node.block() {
            self.0
                .block(&block, node.location().start() as usize, here, false);
        }
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        let here = self.0.here;
        let kind_is_block = match node.parameters() {
            Some(p) if p.as_numbered_parameters_node().is_some() => !self.0.cfg.numblock,
            Some(p) if p.as_it_parameters_node().is_some() => !self.0.cfg.itblock,
            _ => true,
        };
        if kind_is_block {
            self.0.check_body(
                node.body(),
                node.location().start() as usize,
                node.closing_loc().start() as usize,
                here,
            );
        }
        if let Some(p) = node.parameters() {
            self.0.visit_in(&p, false);
        }
        if let Some(b) = node.body() {
            self.0.visit_in(&b, here);
        }
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let here = self.0.here;
        let scope = here
            && super::util::ParserEq::for_file(self.0.file).condition_is_branch(&node.as_node());
        self.0.visit_in(&node.predicate(), scope);
        if let Some(s) = node.statements() {
            self.0.visit_in(&s.as_node(), here);
        }
        if let Some(s) = node.subsequent() {
            self.0.visit_in(&s, here);
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        let here = self.0.here;
        let scope = here
            && super::util::ParserEq::for_file(self.0.file).condition_is_branch(&node.as_node());
        self.0.visit_in(&node.predicate(), scope);
        if let Some(s) = node.statements() {
            self.0.visit_in(&s.as_node(), here);
        }
        if let Some(s) = node.else_clause() {
            self.0.visit_in(&s.as_node(), here);
        }
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        // `begin ... end` without `rescue`/`ensure` is a `kwbegin` wrapper;
        // otherwise the statements sit in a `rescue`/`ensure`.
        if node.begin_keyword_loc().is_some()
            && node.rescue_clause().is_none()
            && node.ensure_clause().is_none()
        {
            self.0.scope = self.0.here;
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'pr>) {
        self.0.scope = self.0.here;
        ruby_prism::visit_parentheses_node(self, node);
    }
}
