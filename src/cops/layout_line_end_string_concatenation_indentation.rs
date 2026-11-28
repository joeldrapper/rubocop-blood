//! `Layout/LineEndStringConcatenationIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `dstr` that spans lines, whose children are all
//! `str`/`dstr` and none of which spans lines. In Prism terms:
//!
//! * Such a `dstr` is an `InterpolatedStringNode` without an opening (a
//!   concatenation of adjacent literals). A `dstr` with an opening (an
//!   interpolating or multi-line literal) has `begin` children or a
//!   multi-line `str` piece (Parser splits content after each newline, and
//!   a piece ending with a newline ends on the next line), so it never
//!   qualifies. Prism keeps the parts flat, as Parser does, and each part
//!   (a literal with its own opening) is one Parser child; a heredoc part's
//!   range is its opening, as in Parser.
//! * `always_indented?`: the Parser parent is `nil` (the lone statement of
//!   the program), `block` (the lone statement of a block or lambda body
//!   that is not a `numblock`/`itblock`), `begin` (one of two or more
//!   statements, or inside `(...)`/`#{...}`, but not directly in a
//!   `begin ... end` without `rescue`/`ensure`, which is a `kwbegin`),
//!   `def`/`defs` (the lone statement of a method body, endless ones
//!   included) or `if` (the condition, or the lone statement of a branch of
//!   `if`/`unless`/`elsif`/ternary).
//! * `base_column`: the column of the `pair` when the `dstr` is a hash
//!   key or value (Prism's `AssocNode`), else the first non-space
//!   character of the first part's line.
//!
//! Columns are character columns (`loc.column`). Upstream quirks kept: two
//! parts on one line are separate runs, so the second can be flagged
//! against its own column; the correction then removes nothing (the
//! characters before it are not blanks). Corrections are
//! `AlignmentCorrector.correct` on each part of the run, as `insert_before`
//! / `remove` calls on a corrector (none with tab indentation, leaving the
//! offense uncorrectable as upstream's empty corrector does).

use super::mixins::configurable_formatting::enforced_style;
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{BlockKind, block_kind, column, is_space, line_start_of, line0};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use ruby_prism::{InterpolatedStringNode, Node, Visit};

pub const COP_NAME: &str = "Layout/LineEndStringConcatenationIndentation";

const MSG_ALIGN: &str = "Align parts of a string concatenated with backslash.";
const MSG_INDENT: &str = "Indent the first part of a string concatenated with backslash.";

pub struct LineEndStringConcatenationIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&LineEndStringConcatenationIndentation),
    notes: "",
};

#[derive(Debug)]
pub struct Settings {
    /// `style == :aligned`.
    aligned: bool,
    /// `configured_indentation_width`.
    width: i64,
    indentation: Indentation,
    /// Parser emits `numblock` (target Ruby 2.7+) and `itblock` (3.4+).
    numblock: bool,
    itblock: bool,
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
fn configured_indentation_width(cop_config: &CopConfig, config: &Config) -> Result<i64, String> {
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) => return Ok(*i),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

impl super::NativeCop for LineEndStringConcatenationIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let aligned = enforced_style(cop_config)? == "aligned";
        let width = configured_indentation_width(cop_config, config)?;
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        let ruby = config.target_ruby_version();
        Ok(Box::new(Settings {
            aligned,
            width,
            // The width only matters for tab correction, which this cop
            // never asks for.
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
            numblock: ruby >= 2.7,
            itblock: ruby >= 3.4,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            strings: None,
            offenses: vec![],
            stack: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// What the cop asks of the `dstr`'s Parser parent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Parent {
    /// One of `PARENT_TYPES_FOR_INDENTED`.
    Indented,
    /// A `pair`, at this column.
    Pair(usize),
    Other,
}

/// One Parser child of the `dstr`: its range and column.
#[derive(Debug, Clone, Copy)]
struct Part {
    begin: usize,
    end: usize,
    column: usize,
}

struct Checker<'a, 'f, 'pr> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    /// Built on the first correction.
    strings: Option<StringRanges>,
    offenses: Vec<Offense>,
    /// The branch nodes entered, innermost last (the node itself on top
    /// while it is visited).
    stack: Vec<Node<'pr>>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

impl<'pr> Checker<'_, '_, 'pr> {
    /// Pushes a node visited as a typed child; whether it was pushed.
    fn enter_typed(&mut self, node: Node<'pr>) -> bool {
        let already = self.stack.last().is_some_and(|t| {
            std::mem::discriminant(t) == std::mem::discriminant(&node) && range(t) == range(&node)
        });
        if !already {
            self.stack.push(node);
        }
        !already
    }

    fn leave_typed(&mut self, pushed: bool) {
        if pushed {
            self.stack.pop();
        }
    }

    fn at(&self, i: usize) -> Option<&Node<'pr>> {
        self.stack.get(self.stack.len().checked_sub(i)?)
    }

    /// Whether a block or lambda with these parameters is a Parser `block`.
    fn plain_block(&self, params: Option<Node<'pr>>) -> bool {
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() => !self.cfg.numblock,
            Some(p) if p.as_it_parameters_node().is_some() => !self.cfg.itblock,
            _ => true,
        }
    }

    /// The Parser parent of the node on top of the stack.
    fn parent(&self) -> Parent {
        let Some(p) = self.at(2) else {
            return Parent::Indented;
        };
        if let Some(stmts) = p.as_statements_node() {
            let Some(owner) = self.at(3) else {
                return Parent::Other;
            };
            if let Some(b) = owner.as_begin_node()
                && b.rescue_clause().is_none()
                && b.ensure_clause().is_none()
            {
                // `kwbegin`.
                return Parent::Other;
            }
            if owner.as_parentheses_node().is_some()
                || owner.as_embedded_statements_node().is_some()
                || stmts.body().len() >= 2
            {
                return Parent::Indented;
            }
            let indented = if owner.as_program_node().is_some()
                || owner.as_if_node().is_some()
                || owner.as_unless_node().is_some()
                || owner.as_def_node().is_some()
            {
                true
            } else if owner.as_else_node().is_some() {
                self.at(4)
                    .is_some_and(|o| o.as_if_node().is_some() || o.as_unless_node().is_some())
            } else if let Some(b) = owner.as_block_node() {
                match block_kind(&b) {
                    BlockKind::Numblock => !self.cfg.numblock,
                    BlockKind::Itblock => !self.cfg.itblock,
                    BlockKind::Block => true,
                }
            } else if let Some(l) = owner.as_lambda_node() {
                self.plain_block(l.parameters())
            } else {
                false
            };
            return if indented {
                Parent::Indented
            } else {
                Parent::Other
            };
        }
        if p.as_if_node().is_some()
            || p.as_unless_node().is_some()
            || p.as_def_node().is_some()
            || p.as_parentheses_node().is_some()
        {
            return Parent::Indented;
        }
        if p.as_assoc_node().is_some() {
            return Parent::Pair(column(self.file.source, range(p).0));
        }
        Parent::Other
    }

    /// `on_dstr` for a concatenation.
    fn on_dstr(&mut self, node: &InterpolatedStringNode<'pr>) {
        if node.opening_loc().is_some() {
            return;
        }
        let src = self.file.source;
        let (begin, end) = range(&node.as_node());
        if line0(src, begin) == line0(src, end) {
            return;
        }
        let mut parts = vec![];
        for part in node.parts().iter() {
            // `type?(:str, :dstr)`: only literals with their own opening are
            // single Parser children.
            let (opening, is_str) = if let Some(s) = part.as_string_node() {
                (s.opening_loc(), true)
            } else if let Some(s) = part.as_interpolated_string_node() {
                (s.opening_loc(), true)
            } else {
                (None, false)
            };
            if !is_str {
                return;
            }
            let (b, e) = range(&part);
            let heredoc = opening.is_some_and(|o| o.as_slice().starts_with(b"<<"));
            // `none?(&:multiline?)`.
            if !heredoc && line0(src, b) != line0(src, e) {
                return;
            }
            parts.push(Part {
                begin: b,
                end: e,
                column: column(src, b),
            });
        }
        if parts.len() < 2 {
            return;
        }
        let parent = self.parent();
        if self.cfg.aligned && parent != Parent::Indented {
            let target = parts[0].column as i64;
            self.check_aligned(&parts, 1, target);
        } else {
            let target = self.indented_column(&parts, parent);
            // `check_indented`.
            let delta = target - parts[1].column as i64;
            if delta != 0 {
                self.register(&parts[1..2], delta, MSG_INDENT);
            }
            self.check_aligned(&parts, 2, target);
        }
    }

    fn check_aligned(&mut self, parts: &[Part], start: usize, target: i64) {
        let mut base = parts[start - 1].column as i64;
        let rest = &parts[start..];
        let mut i = 0;
        while i < rest.len() {
            // `chunk_while` on equal columns.
            let mut j = i + 1;
            while j < rest.len() && rest[j].column == rest[j - 1].column {
                j += 1;
            }
            let col = rest[i].column as i64;
            if col != base && col != target {
                self.register(&rest[i..j], target - col, MSG_ALIGN);
            }
            base = col;
            i = j;
        }
    }

    /// `indented_column`: `base_column(children[0]) + configured_indentation_width`.
    fn indented_column(&self, parts: &[Part], parent: Parent) -> i64 {
        let base = match parent {
            Parent::Pair(col) => col,
            _ => {
                // `source_line =~ /\S/`.
                let src = self.file.source;
                let start = line_start_of(src, parts[0].begin);
                src.raw[start..]
                    .iter()
                    .take_while(|&&b| is_space(b))
                    .count()
            }
        };
        base as i64 + self.cfg.width
    }

    /// `add_offense(run.first)`, correcting every part of the run by `delta`.
    fn register(&mut self, run: &[Part], delta: i64, message: &str) {
        let raw = &self.file.source.raw;
        let strings = self
            .strings
            .get_or_insert_with(|| StringRanges::new(raw, self.file.parse));
        let ind = self.cfg.indentation;
        let corrector = alignment_corrector::corrector(raw, |c| {
            for p in run {
                alignment_corrector::correct_into(
                    c, raw, strings, p.begin, p.end, delta, false, ind,
                )?;
            }
            Ok(())
        })
        .filter(|c| !c.is_empty());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin: run[0].begin,
            end: run[0].end,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.on_dstr(node);
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    // Typed children (`IfNode#statements`, `UnlessNode#else_clause`, ...)
    // are visited without `visit_branch_node_enter`: push them here unless
    // the generic path already did.
    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let pushed = self.enter_typed(node.as_node());
        ruby_prism::visit_statements_node(self, node);
        self.leave_typed(pushed);
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        let pushed = self.enter_typed(node.as_node());
        ruby_prism::visit_else_node(self, node);
        self.leave_typed(pushed);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let pushed = self.enter_typed(node.as_node());
        ruby_prism::visit_rescue_node(self, node);
        self.leave_typed(pushed);
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        let pushed = self.enter_typed(node.as_node());
        ruby_prism::visit_ensure_node(self, node);
        self.leave_typed(pushed);
    }
}
