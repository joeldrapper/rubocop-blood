//! `Layout/ArrayAlignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `array` with two or more children whose parent is
//! not a `masgn`. In Prism terms those are:
//!
//! * an `ArrayNode` (bracketed, `%w`/`%i` and friends, or the bare
//!   right-hand side of `a = 1, 2`), skipped when it is the value of a
//!   `MultiWriteNode`;
//! * the exception list of a `RescueNode` (`rescue A, B`), which Parser
//!   wraps in an `array` under the `resbody`.
//!
//! The Parser parent of a bare `ArrayNode` (its line is the fixed style's
//! anchor) is the nearest enclosing branch node the visitor enters: an
//! `ArgumentsNode` (`a.b = 1, 2`) is visited as a typed child and so never
//! enters the stack, leaving the `CallNode` (Parser's `send`) on top.
//!
//! The cop keeps the file's offenses: an element inside an earlier offense
//! is reported without a correction, so arrays are inspected in Parser's
//! pre-order (an array before its elements). Corrections are
//! `AlignmentCorrector`'s `insert_before`/`remove` calls, as a corrector.

use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, display_column, is_space, line_start_of, line0};
use crate::config::Value;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/ArrayAlignment";

const ALIGN_ELEMENTS_MSG: &str =
    "Align the elements of an array literal if they span more than one line.";
const FIXED_INDENT_MSG: &str =
    "Use one level of indentation for elements following the first line of a multi-line array.";

pub struct ArrayAlignment;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArrayAlignment),
    notes: "Verified 0 diffs: spec corpus (21), corpus src+default own config (1073), src under with_fixed_indentation (default width, IndentationWidth 4, Layout/IndentationWidth 3 + tabs), with_first_element + IndentationWidth 4 + tabs, Prism 3.4 both styles; adversarial (CRLF, multibyte, binary, heredocs, &., it/_1, directives, nesting, rescue lists, unbracketed rhs) at 2.7/3.0/3.3/3.4; -a/-A identical on spec, adversarial, sinatra and mastodon. Non-integer widths go to the bridge.",
};

#[derive(Debug)]
pub struct Settings {
    /// `EnforcedStyle: with_fixed_indentation`.
    fixed: bool,
    /// `configured_indentation_width`.
    width: i64,
    indentation: Indentation,
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
fn configured_indentation_width(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<i64, String> {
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

impl super::NativeCop for ArrayAlignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `fixed_indentation?` compares with `with_fixed_indentation`; any
        // other value behaves as `with_first_element`.
        let fixed = matches!(
            cop_config.get("EnforcedStyle"),
            Some(Value::Str(s)) if s == "with_fixed_indentation"
        );
        // Only the fixed style reads the width.
        let width = if fixed {
            configured_indentation_width(cop_config, config)?
        } else {
            0
        };
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        Ok(Box::new(Settings {
            fixed,
            width,
            // The width only matters for tab correction, which this cop
            // never asks for.
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
        }))
    }

    /// `bench/difftest.rb --autocorrect a` and `A`: 0 diffs.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            strings: StringRanges::new(&file.source.raw, file.parse),
            offenses: vec![],
            seen: HashSet::new(),
            stack: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f, 'pr> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    strings: StringRanges,
    /// `@current_offenses`.
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    /// The branch nodes entered, innermost last (the array itself on top
    /// while it is visited).
    stack: Vec<Node<'pr>>,
}

impl<'pr> Checker<'_, '_, 'pr> {
    /// `on_array` with the array's children and the start of the line
    /// `target_method_lineno` names.
    fn on_array(&mut self, children: &[Node<'pr>], anchor: usize) {
        if children.len() < 2 {
            return;
        }
        let items: Vec<(usize, usize)> = children
            .iter()
            .map(alignment_corrector::node_range)
            .collect();
        let base = self.base_column(items[0].0, anchor);
        self.check_alignment(&items, base);
    }

    fn base_column(&self, first: usize, anchor: usize) -> i64 {
        let src = self.file.source;
        if self.cfg.fixed {
            // `/\S.*/.match(line).begin(0)`: the indentation of the line.
            let start = line_start_of(src, anchor);
            let indentation = src.raw[start..]
                .iter()
                .take_while(|&&b| is_space(b))
                .count();
            indentation as i64 + self.cfg.width
        } else {
            display_column(src, first) as i64
        }
    }

    /// `check_alignment` with `each_bad_alignment`.
    fn check_alignment(&mut self, items: &[(usize, usize)], base: i64) {
        let src = self.file.source;
        let mut prev_line: i64 = -1;
        for &(begin, end) in items {
            let line = line0(src, begin) as i64;
            if line > prev_line && begins_its_line(src, begin) {
                let delta = base - display_column(src, begin) as i64;
                if delta != 0 {
                    self.register(begin, end, delta);
                }
            }
            prev_line = line;
        }
    }

    fn register(&mut self, begin: usize, end: usize, delta: i64) {
        let within_earlier = self
            .offenses
            .iter()
            .any(|o| begin >= o.begin && end <= o.end);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let raw = &self.file.source.raw;
        let edits = if within_earlier {
            vec![]
        } else {
            alignment_corrector::correct(
                raw,
                &self.strings,
                begin,
                end,
                delta,
                false,
                self.cfg.indentation,
            )
        };
        // `autocorrect_line`: an empty range is `insert_before`, anything
        // else `remove`.
        let corrector = (!edits.is_empty()).then(|| {
            let mut c = Corrector::new(raw.len());
            for e in &edits {
                // One edit per line: these never clobber.
                let _ = if e.begin == e.end {
                    c.insert_before(e.begin, e.end, e.replacement.clone())
                } else {
                    c.remove(e.begin, e.end)
                };
            }
            c
        });
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: if self.cfg.fixed {
                FIXED_INDENT_MSG
            } else {
                ALIGN_ELEMENTS_MSG
            }
            .to_string(),
            begin,
            end,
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

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        let parent = self.stack.len().checked_sub(2).map(|i| &self.stack[i]);
        let masgn = parent.is_some_and(|p| p.as_multi_write_node().is_some());
        if !masgn {
            // `target_method_lineno`: the array's line when bracketed,
            // else its parent's.
            let anchor = match (node.opening_loc(), parent) {
                (Some(_), _) | (None, None) => node.location().start(),
                (None, Some(p)) => p.location().start(),
            } as usize;
            let children: Vec<Node<'pr>> = node.elements().iter().collect();
            self.on_array(&children, anchor);
        }
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        // The `resbody`'s `array`; its parent's line is the `rescue`'s.
        let children: Vec<Node<'pr>> = node.exceptions().iter().collect();
        self.on_array(&children, node.location().start() as usize);
        ruby_prism::visit_rescue_node(self, node);
    }
}
