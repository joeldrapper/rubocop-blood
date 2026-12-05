//! `Layout/ParameterAlignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `def`/`defs`, both a Prism `DefNode`. Parser's
//! `node.arguments` are the children of its `args` node in source order;
//! Prism splits them over `ParametersNode`'s fields (requireds, optionals,
//! rest, posts, keywords, keyword rest, block), so they are gathered and
//! sorted by position. Each Parser argument's expression is its Prism
//! node's location: `a`, `a = 1`, `*a`/`*`, `a:`, `a: 1`, `**a`/`**`,
//! `**nil` (`kwnilarg`), `&b`/`&` and `...` (`forward_arg`).
//!
//! The cop keeps the file's offenses: a parameter inside an earlier offense
//! (a `def` in a default value) is reported without a correction, so defs
//! are inspected in Parser's pre-order.

use super::mixins::alignment::{
    configured_indentation_width, each_bad_alignment, line_indentation, using_tabs,
};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::display_column;
use crate::config::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/ParameterAlignment";

const ALIGN_PARAMS_MSG: &str =
    "Align the parameters of a method definition if they span more than one line.";
const FIXED_INDENT_MSG: &str = "Use one level of indentation for parameters following the first line of a multi-line method definition.";

pub struct ParameterAlignment;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ParameterAlignment),
    notes: "0 diffs incl. -a/-A: spec corpus (g01-g05), 5 default repos, edge + 2.4k generated defs; both styles, IndentationWidth (cop 4, Layout/IndentationWidth 3), tabs (~34k offenses)",
};

#[derive(Debug)]
pub struct Settings {
    /// `fixed_indentation?`.
    fixed: bool,
    /// `configured_indentation_width`.
    width: i64,
    indentation: Indentation,
}

impl super::NativeCop for ParameterAlignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['EnforcedStyle'] == 'with_fixed_indentation'`: any
        // other value is `with_first_parameter`.
        let fixed = matches!(
            cop_config.get("EnforcedStyle"),
            Some(Value::Str(s)) if s == "with_fixed_indentation"
        );
        // Only `base_column` reads the width, and only for the fixed style.
        let width = if fixed {
            configured_indentation_width(cop_config, config)?
        } else {
            0
        };
        Ok(Box::new(Settings {
            fixed,
            width,
            // The width only matters for tab correction, which this cop
            // never asks for.
            indentation: Indentation {
                using_tabs: using_tabs(config),
                width: 2,
            },
        }))
    }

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
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// Parser's `args` children of a def's parameters, in source order.
fn arguments(params: &ruby_prism::ParametersNode<'_>) -> Vec<(usize, usize)> {
    let mut nodes: Vec<Node<'_>> = params.requireds().iter().collect();
    nodes.extend(params.optionals().iter());
    nodes.extend(params.rest());
    nodes.extend(params.posts().iter());
    nodes.extend(params.keywords().iter());
    nodes.extend(params.keyword_rest());
    nodes.extend(params.block());
    let mut ranges: Vec<(usize, usize)> =
        nodes.iter().map(alignment_corrector::node_range).collect();
    ranges.sort_unstable();
    ranges
}

struct Checker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    strings: StringRanges,
    /// `@current_offenses`.
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_, '_> {
    /// `on_def` / `on_defs`.
    fn on_def(&mut self, node: &ruby_prism::DefNode<'_>) {
        let Some(params) = node.parameters() else {
            return;
        };
        let args = arguments(&params);
        if args.len() < 2 {
            return;
        }
        let base = self.base_column(node, args[0].0);
        self.check_alignment(&args, base);
    }

    /// `base_column`: one indentation width past the indentation of the
    /// `def` keyword's line (`target_method_lineno`), or the display column
    /// of the first parameter.
    fn base_column(&self, node: &ruby_prism::DefNode<'_>, first: usize) -> i64 {
        let src = self.file.source;
        if self.cfg.fixed {
            let keyword = node.def_keyword_loc().start() as usize;
            line_indentation(src, keyword) as i64 + self.cfg.width
        } else {
            display_column(src, first) as i64
        }
    }

    /// `check_alignment` with `each_bad_alignment`.
    fn check_alignment(&mut self, items: &[(usize, usize)], base: i64) {
        let src = self.file.source;
        each_bad_alignment(src, items, base, |begin, end, delta| {
            self.register(begin, end, delta)
        });
    }

    /// `check_alignment`'s `@current_offenses` test, then `register_offense`
    /// with `autocorrect` (`AlignmentCorrector.correct`, or nothing for a
    /// parameter inside an earlier offense).
    fn register(&mut self, begin: usize, end: usize, delta: i64) {
        let within_earlier = self
            .offenses
            .iter()
            .any(|o| begin >= o.begin && end <= o.end);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let (edits, corrector) = if within_earlier {
            (vec![], None)
        } else {
            let src = &self.file.source.raw;
            let edits = alignment_corrector::correct(
                src,
                &self.strings,
                begin,
                end,
                delta,
                false,
                self.cfg.indentation,
            );
            let corrector = alignment_corrector::corrector(src, |c| {
                alignment_corrector::correct_into(
                    c,
                    src,
                    &self.strings,
                    begin,
                    end,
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
            message: if self.cfg.fixed {
                FIXED_INDENT_MSG
            } else {
                ALIGN_PARAMS_MSG
            }
            .to_string(),
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}
