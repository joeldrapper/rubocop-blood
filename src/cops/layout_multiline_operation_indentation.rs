//! `Layout/MultilineOperationIndentation`.
//!
//! Upstream (rubocop 1.92.3: the cop, `MultilineExpressionIndentation`,
//! `Alignment`, `AlignmentCorrector`) checks the right-hand operand of
//! every binary operator call (`on_send`: a `send` with a receiver and no
//! dot, not `[]`, not unary; its first argument) and of every `and` / `or`
//! that begins its line. It walks Parser nodes and their ancestors: the
//! Parser-shaped tree and the mixin's methods are in
//! [`crate::cops::mixins::multiline_expression_indentation`]; this file has
//! the cop's own methods. Nodes are inspected in Parser's pre-order, as
//! upstream's callbacks run.
//!
//! The correction is `AlignmentCorrector.correct` on the operand's range
//! (every string of the file is taboo, as for any range), made with the
//! same `insert_before` / `remove` calls.

use super::mixins::multiline_expression_indentation::{
    self as mei, ArgKind, Expr, Id, K, OPERATOR_METHODS, Rg, begins_line,
};
use super::nodes::Kind;
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::Node;
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/MultilineOperationIndentation";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Aligned,
    Indented,
}

/// The cop with its configuration read.
#[derive(Debug, Clone)]
struct Settings {
    style: Style,
    /// `configured_indentation_width`.
    width: i64,
    /// `Layout/IndentationWidth` `Width`.
    base_width: i64,
    /// `Layout/IndentationStyle: tabs`: `AlignmentCorrector` corrects
    /// nothing, so offenses are not correctable.
    tabs: bool,
    /// The target Ruby parses `_1` blocks as `numblock`.
    numblock: bool,
    /// The target Ruby parses `it` blocks as `itblock`.
    itblock: bool,
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineOperationIndentation),
    notes: "0 diffs: spec corpus (g01-g10, 51 offenses), edge cases (CRLF, BOM, multibyte, tabs, heredocs, =begin, guards, numblock/itblock), all 5 default repos (1,399) and 6 option variants; -a/-A acdiff 0 diffs incl. variants",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineOperationIndentation;

impl super::NativeCop for MultilineOperationIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::Aligned,
            Some(v) => match v.as_str() {
                Some("aligned") => Style::Aligned,
                Some("indented") => Style::Indented,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        // `validate_config` raises a ValidationError: leave it to upstream.
        if style == Style::Aligned
            && cop_config
                .get("IndentationWidth")
                .is_some_and(|v| v.truthy())
        {
            return Err("IndentationWidth with EnforcedStyle aligned".into());
        }
        let (width, base_width) = mei::indentation_widths(cop_config, config)?;
        let tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        let ruby = config.target_ruby_version();
        Ok(Box::new(Settings {
            style,
            width,
            base_width,
            tabs,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw[..];
        let root = file.parse.node();
        let mut pre = Precheck { src, found: false };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexTargetNode,
            Kind::AndNode,
            Kind::OrNode,
        ]) {
            pre.check(nodes.node(id));
            if pre.found {
                break;
            }
        }
        if !pre.found {
            return vec![];
        }
        let tree = mei::build(src, &root, self.numblock, self.itblock);
        let mut cop = Cop {
            x: Expr {
                t: &tree.nodes,
                src,
                idx: file.source.line_index(),
                width: self.width,
                base_width: self.base_width,
            },
            cfg: self,
            column_delta: 0,
        };
        let mut strings: Option<StringRanges> = None;
        let mut seen = HashSet::new();
        let mut offenses = vec![];
        for n in 0..tree.nodes.len() {
            let Some((lhs, rhs)) = cop.operands(n) else {
                continue;
            };
            // `check(range, node, lhs, rhs)`.
            let Some(range) = cop.offending_range(n, lhs, rhs, self.style) else {
                continue;
            };
            if !seen.insert(range) {
                continue;
            }
            let message = cop.message(n, lhs, rhs);
            // `autocorrect`: `AlignmentCorrector.correct(corrector,
            // processed_source, range, @column_delta)`.
            let strings = strings.get_or_insert_with(|| StringRanges::new(src, file.parse));
            let edits = alignment_corrector::correct_range(
                src,
                strings,
                range.0,
                range.1,
                cop.column_delta,
                false,
                Indentation {
                    using_tabs: self.tabs,
                    width: self.base_width,
                },
            );
            let mut corrector = Corrector::new(src.len());
            for e in edits {
                // Upstream inserts spaces with `insert_before` and removes
                // them with `remove`; the ranges never overlap.
                let _ = if e.begin == e.end {
                    corrector.insert_before(e.begin, e.end, e.replacement)
                } else {
                    corrector.remove(e.begin, e.end)
                };
            }
            // The rest of upstream's corrector block (`offending_range` with
            // `alternative_style`, for `--auto-gen-config`) only changes
            // `@column_delta`, which is set afresh for every node.
            let correctable = !corrector.is_empty();
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message,
                begin: range.0,
                end: range.1,
                correctable,
                corrector: correctable.then_some(corrector),
                ..Default::default()
            });
        }
        offenses
    }
}

// ---------------------------------------------------------------------------
// Quick check: is there any operand that begins its line?

struct Precheck<'a> {
    src: &'a [u8],
    found: bool,
}

impl Precheck<'_> {
    fn operand(&mut self, n: Option<Node<'_>>) {
        if let Some(n) = n
            && begins_line(self.src, n.location().start() as usize)
        {
            self.found = true;
        }
    }
}

impl Precheck<'_> {
    /// What the old walk's `visit_call_node`, `visit_index_target_node`,
    /// `visit_and_node` and `visit_or_node` checked.
    fn check(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            if node.receiver().is_some() && node.call_operator_loc().is_none() {
                self.operand(node.arguments().and_then(|a| a.arguments().iter().next()));
            }
        } else if let Some(node) = node.as_index_target_node() {
            self.operand(node.arguments().and_then(|a| a.arguments().iter().next()));
        } else if let Some(node) = node.as_and_node() {
            self.operand(Some(node.right()));
        } else if let Some(node) = node.as_or_node() {
            self.operand(Some(node.right()));
        }
    }
}

// ---------------------------------------------------------------------------
// The cop.

struct Cop<'a, 'pr> {
    /// The tree and the mixin's methods.
    x: Expr<'a, 'pr>,
    cfg: &'a Settings,
    /// `@column_delta`
    column_delta: i64,
}

impl<'a, 'pr> std::ops::Deref for Cop<'a, 'pr> {
    type Target = Expr<'a, 'pr>;
    fn deref(&self) -> &Expr<'a, 'pr> {
        &self.x
    }
}

impl Cop<'_, '_> {
    /// The `(lhs, rhs)` upstream's callbacks check for node `n`, if any:
    /// `on_send` (the mixin's, with this cop's `relevant_node?` and
    /// `right_hand_side`) and `on_and` / `on_or` (`check_and_or`).
    fn operands(&self, n: Id) -> Option<(Id, Rg)> {
        let node = &self.t[n];
        match node.kind {
            K::Send | K::Csend => {
                // `return if !node.receiver || node.method?(:[])`
                if node.name == b"[]" {
                    return None;
                }
                let recv = self.receiver(n)?;
                if !self.relevant_node(n) {
                    return None;
                }
                let lhs = self.left_hand_side(recv);
                // `right_hand_side`: `node.first_argument&.source_range`.
                let rhs = self.range(*self.args(n).first()?);
                Some((lhs, rhs))
            }
            K::And | K::Or => match node.children[..] {
                [lhs, rhs] => Some((lhs, self.range(rhs))),
                _ => None,
            },
            _ => None,
        }
    }

    /// `relevant_node?`: not a unary operation, no dot.
    fn relevant_node(&self, n: Id) -> bool {
        let node = &self.t[n];
        // `unary_operation?`: an operator method whose selector starts the
        // node.
        let unary = node.kind == K::Send
            && OPERATOR_METHODS.contains(&node.name)
            && node.selector.is_some_and(|s| s.0 == node.start);
        !unary && node.dot.is_none()
    }

    /// `offending_range(node, lhs, rhs, given_style)`: sets
    /// `@column_delta`.
    fn offending_range(&mut self, node: Id, lhs: Id, rhs: Rg, style: Style) -> Option<Rg> {
        if !self.begins_its_line(rhs) || self.not_for_this_cop(node) {
            return None;
        }
        let correct_column = if self.should_align(node, rhs, style) {
            self.col(self.t[node].start)
        } else {
            self.indentation(lhs) + self.correct_indentation(node)
        };
        self.column_delta = correct_column - self.col(rhs.0);
        (self.column_delta != 0).then_some(rhs)
    }

    /// `should_align?(node, rhs, given_style)`.
    fn should_align(&self, node: Id, rhs: Rg, style: Style) -> bool {
        let assignment_node = self.part_of_assignment_rhs(node, rhs);
        if let Some(a) = assignment_node {
            // `CheckAssignment.extract_rhs`.
            if self
                .assignment_rhs(a)
                .is_some_and(|r| self.begins_its_line(self.range(r)))
            {
                return true;
            }
        }
        if style != Style::Aligned {
            return false;
        }
        if self.kw_node_with_special_indentation(node).is_some() || assignment_node.is_some() {
            return true;
        }
        // `node.respond_to?(:def_modifier?) && !node.def_modifier?`: only a
        // found `send` responds.
        self.argument_in_method_call(node, ArgKind::WithOrWithoutParentheses)
            .is_some_and(|s| !self.def_modifier(s))
    }

    /// `MethodDispatchNode#def_modifier?`: a receiverless `send` whose first
    /// argument is a `def`/`defs`, or another such `send`.
    fn def_modifier(&self, n: Id) -> bool {
        let node = &self.t[n];
        if node.kind != K::Send || node.has_recv {
            return false;
        }
        match self.args(n).first() {
            Some(&arg) if self.kind(arg) == K::Def => true,
            Some(&arg) => self.def_modifier(arg),
            None => false,
        }
    }

    /// `message(node, lhs, rhs)`.
    fn message(&self, node: Id, lhs: Id, rhs: Rg) -> String {
        let what = self.operation_description(node, rhs);
        if self.should_align(node, rhs, self.cfg.style) {
            format!("Align the operands of {what} spanning multiple lines.")
        } else {
            let used = self.col(rhs.0) - self.indentation(lhs);
            format!(
                "Use {} (not {used}) spaces for indenting {what} spanning multiple lines.",
                self.correct_indentation(node)
            )
        }
    }
}
