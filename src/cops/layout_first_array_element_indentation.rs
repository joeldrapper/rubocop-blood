//! `Layout/FirstArrayElementIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `MultilineElementIndentation`,
//! `Alignment`, `AlignmentCorrector`) checks the first element and the
//! closing bracket of every bracketed array (`[...]`, `%w[...]` and
//! friends) whose first element is not on the bracket's line:
//!
//! * `on_send`/`on_csend`: every bracketed array among the call's Parser
//!   arguments and their descendants (not looking inside a Parser `send`)
//!   whose opening is on the line of the call's `(` is checked against that
//!   parenthesis, then ignored;
//! * `on_array`: every other bracketed array, without a parenthesis.
//!
//! Either check is skipped when an enabled `Layout/ArrayAlignment` is
//! `with_fixed_indentation` (`autocorrect_incompatible_with_other_cops?`):
//! always unless the style is `consistent`, and then only for an array of
//! two or more elements measured from its parent hash key. A skipped
//! argument array is still ignored.
//!
//! Unlike the hash cop, the first element need not begin its line. Its
//! correction shifts the element's lines, leaving strings inside the
//! element alone; the right bracket's is a range, for which upstream leaves
//! alone anything inside *any* string of the file (`source_string_ranges`).
//! The shared parts are in [`super::mixins::multiline_element_indentation`].

use super::mixins::multiline_element_indentation::{
    IndentBase, Literal, ParentPair, Style, check_first, configured_indentation_width,
    each_argument_node, indent_base, parent_pairs,
};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{column, is_space, line_start_of, line0};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArrayNode, CallNode, Node, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/FirstArrayElementIndentation";

pub struct FirstArrayElementIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FirstArrayElementIndentation),
    notes: "0 offense or edit diffs against RuboCop 1.92.3 in plain, -a and -A runs across all 10 corpus variants and option tests. 56 spec examples, 699 corpus offenses, 12 edge configs covering all three styles, fixed array alignment, tabs and widths 0/4/7.",
};

#[derive(Debug)]
pub struct Settings {
    style: Style,
    /// `configured_indentation_width`.
    width: i64,
    /// `enforce_first_argument_with_fixed_indentation?` (`Layout/ArrayAlignment`).
    fixed_arrays: bool,
    indentation: Indentation,
}

fn is_str(v: Option<&Value>, s: &str) -> bool {
    matches!(v, Some(Value::Str(x)) if x == s)
}

impl super::NativeCop for FirstArrayElementIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "special_inside_parentheses" => {
                Style::SpecialInsideParentheses
            }
            Some(Value::Str(s)) if s == "consistent" => Style::Consistent,
            Some(Value::Str(s)) if s == "align_brackets" => Style::AlignBrackets,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let width = configured_indentation_width(cop_config, config)?;
        // `config.for_enabled_cop('Layout/ArrayAlignment')['EnforcedStyle']`.
        let fixed_arrays = config.cop_enabled_in_config("Layout/ArrayAlignment")
            && is_str(
                config
                    .for_cop("Layout/ArrayAlignment")
                    .and_then(|c| c.get("EnforcedStyle")),
                "with_fixed_indentation",
            );
        let using_tabs = is_str(
            config
                .for_cop("Layout/IndentationStyle")
                .and_then(|c| c.get("EnforcedStyle")),
            "tabs",
        );
        Ok(Box::new(Settings {
            style,
            width,
            fixed_arrays,
            // Tab correction is never asked for, so its width is unused.
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            parents: parent_pairs(file.source, file.parse, Literal::Array),
            strings: StringRanges::new(&file.source.raw, file.parse),
            ignored: HashSet::new(),
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    parents: HashMap<usize, ParentPair>,
    strings: StringRanges,
    /// `ignored_nodes` (array starts).
    ignored: HashSet<usize>,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

impl<'pr> Checker<'_, '_> {
    fn src(&self) -> &SourceFile {
        self.file.source
    }

    fn line(&self, byte: usize) -> usize {
        line0(self.src(), byte)
    }

    /// `on_send`.
    fn on_send(&mut self, call: &CallNode<'pr>) {
        let Some((paren, arrays)) = each_argument_node(self.src(), call, Literal::Array) else {
            return;
        };
        for a in arrays {
            let array = a.as_array_node().expect("an array");
            if !self.incompatible_with_other_cops(&array, Some(paren)) {
                self.check(&array, Some(paren));
            }
            self.ignored.insert(array.location().start() as usize);
        }
    }

    /// `on_array`.
    fn on_array(&mut self, array: &ArrayNode<'pr>) {
        if array.opening_loc().is_none() || self.incompatible_with_other_cops(array, None) {
            return;
        }
        self.check(array, None);
    }

    /// `autocorrect_incompatible_with_other_cops?(array_node, left_parenthesis)`.
    fn incompatible_with_other_cops(
        &self,
        array: &ArrayNode<'pr>,
        left_paren: Option<usize>,
    ) -> bool {
        if !self.cfg.fixed_arrays {
            return false;
        }
        if self.cfg.style != Style::Consistent {
            return true;
        }
        // `Layout/ArrayAlignment` does not align single-element arrays.
        if array.elements().len() < 2 {
            return false;
        }
        let left_bracket = array.opening_loc().expect("a bracket").start() as usize;
        let (_, ty) = indent_base(
            self.src(),
            self.cfg.style,
            left_bracket,
            true,
            self.parents.get(&(array.location().start() as usize)),
            left_paren,
        );
        ty != IndentBase::StartOfLine
    }

    fn check(&mut self, array: &ArrayNode<'pr>, left_paren: Option<usize>) {
        let start = array.location().start() as usize;
        if self.ignored.contains(&start) {
            return;
        }
        let (Some(open), Some(close)) = (array.opening_loc(), array.closing_loc()) else {
            return;
        };
        let left_bracket = open.start() as usize;
        let first: Option<Node<'pr>> = array.elements().iter().next();
        if let Some(first) = &first {
            let (begin, end) = (
                first.location().start() as usize,
                first.location().end() as usize,
            );
            if self.line(begin) == self.line(left_bracket) {
                return;
            }
            self.check_first_element(start, begin, end, left_bracket, left_paren);
        }
        let right_bracket = close.start() as usize;
        self.check_right_bracket(
            start,
            right_bracket,
            first.is_some(),
            left_bracket,
            left_paren,
        );
    }

    /// `check_first(first_elem, left_bracket, left_parenthesis, 0)`.
    fn check_first_element(
        &mut self,
        array_start: usize,
        begin: usize,
        end: usize,
        left_bracket: usize,
        left_paren: Option<usize>,
    ) {
        let (delta, ty) = check_first(
            self.src(),
            self.cfg.style,
            self.cfg.width,
            begin,
            left_bracket,
            self.parents.get(&array_start),
            left_paren,
            0,
        );
        if delta == 0 {
            return;
        }
        let message = format!(
            "Use {} spaces for indentation in an array, relative to {}.",
            self.cfg.width,
            base_description(ty)
        );
        if !self.seen.insert((begin, end)) {
            return;
        }
        let correction = self.correct(begin, end, delta, false);
        self.push(begin, end, message, correction);
    }

    fn check_right_bracket(
        &mut self,
        array_start: usize,
        right_bracket: usize,
        has_first: bool,
        left_bracket: usize,
        left_paren: Option<usize>,
    ) {
        // If the right bracket is on the same line as the last value, accept.
        let start = line_start_of(self.src(), right_bracket);
        if self.src().raw[start..right_bracket]
            .iter()
            .any(|&b| !is_space(b))
        {
            return;
        }
        let (expected, ty) = indent_base(
            self.src(),
            self.cfg.style,
            left_bracket,
            has_first,
            self.parents.get(&array_start),
            left_paren,
        );
        let delta = expected - column(self.src(), right_bracket) as i64;
        if delta == 0 {
            return;
        }
        let (begin, end) = (right_bracket, right_bracket + 1);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let correction = self.correct(begin, end, delta, true);
        self.push(
            begin,
            end,
            message_for_right_bracket(ty).to_string(),
            correction,
        );
    }

    /// `AlignmentCorrector.correct(corrector, processed_source, node,
    /// @column_delta)`, as edits and as upstream's corrector calls. For the
    /// right bracket's `Parser::Source::Range` (`range`) the taboo ranges
    /// are those of every string in the file.
    fn correct(
        &self,
        begin: usize,
        end: usize,
        delta: i64,
        range: bool,
    ) -> (Vec<Edit>, Option<Corrector>) {
        let (src, strings, ind) = (&self.src().raw, &self.strings, self.cfg.indentation);
        if range {
            (
                alignment_corrector::correct_range(src, strings, begin, end, delta, false, ind),
                alignment_corrector::corrector(src, |c| {
                    alignment_corrector::correct_range_into(
                        c, src, strings, begin, end, delta, false, ind,
                    )
                }),
            )
        } else {
            (
                alignment_corrector::correct(src, strings, begin, end, delta, false, ind),
                alignment_corrector::corrector(src, |c| {
                    alignment_corrector::correct_into(
                        c, src, strings, begin, end, delta, false, ind,
                    )
                }),
            )
        }
    }

    fn push(
        &mut self,
        begin: usize,
        end: usize,
        message: String,
        (edits, corrector): (Vec<Edit>, Option<Corrector>),
    ) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }
}

/// `base_description(indent_base_type)`.
fn base_description(ty: IndentBase) -> &'static str {
    match ty {
        IndentBase::LeftBraceOrBracket => "the position of the opening bracket",
        IndentBase::FirstColumnAfterLeftParenthesis => {
            "the first position after the preceding left parenthesis"
        }
        IndentBase::ParentHashKey => "the parent hash key",
        IndentBase::StartOfLine => "the start of the line where the left square bracket is",
    }
}

/// `message_for_right_bracket(indent_base_type)`.
fn message_for_right_bracket(ty: IndentBase) -> &'static str {
    match ty {
        IndentBase::LeftBraceOrBracket => "Indent the right bracket the same as the left bracket.",
        IndentBase::FirstColumnAfterLeftParenthesis => {
            "Indent the right bracket the same as the first position after the preceding left parenthesis."
        }
        IndentBase::ParentHashKey => "Indent the right bracket the same as the parent hash key.",
        IndentBase::StartOfLine => {
            "Indent the right bracket the same as the start of the line where the left bracket is."
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        self.on_array(node);
        ruby_prism::visit_array_node(self, node);
    }
}
