//! `Layout/FirstHashElementIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `MultilineElementIndentation`,
//! `Alignment`, `HashAlignmentStyles::SeparatorAlignment`,
//! `AlignmentCorrector`) checks the first pair and the closing brace of
//! every braced hash whose first pair is not on the brace's line:
//!
//! * `on_send`/`on_csend`, unless an enabled `Layout/ArgumentAlignment` is
//!   `with_fixed_indentation`: every braced hash among the call's Parser
//!   arguments and their descendants (not looking inside a Parser `send`)
//!   whose `{` is on the line of the call's `(` is checked against that
//!   parenthesis, then ignored;
//! * `on_hash`: every other braced hash, without a parenthesis.
//!
//! Only Prism `CallNode`s opened by `(` have a Parser `loc.begin` and
//! arguments (`a[i]` is an index `send` without one). The pair correction
//! moves the pair's lines, leaving strings inside the pair alone; the right
//! brace and a pair's first line alone (when its value starts on a later
//! line) are ranges, for which upstream leaves alone anything inside *any*
//! string of the file (`source_string_ranges`).
//!
//! The `MultilineElementIndentation` parts live in
//! [`super::mixins::multiline_element_indentation`], shared with
//! `Layout/FirstArrayElementIndentation`.

use super::mixins::multiline_element_indentation::{
    IndentBase, Literal, ParentPair, Style, check_first, configured_indentation_width,
    each_argument_node, indent_base, parent_pairs,
};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, column, is_space, line_end_of, line_start_of, line0};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, HashNode, Node, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/FirstHashElementIndentation";

pub struct FirstHashElementIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&FirstHashElementIndentation),
    notes: "0 diffs incl. edits: spec corpus (g01-g24, 45 offenses), 8 edge configs (1203 offenses) and all 10 corpus variants (952 offenses, -a/-A 0 correction diffs); native autocorrect via the shared MultilineElementIndentation mixin",
};

#[derive(Debug)]
pub struct Settings {
    style: Style,
    /// `configured_indentation_width`.
    width: i64,
    /// `enforce_first_argument_with_fixed_indentation?`.
    fixed_arguments: bool,
    /// `Layout/HashAlignment` `EnforcedColonStyle == 'separator'`.
    colon_separator: bool,
    /// `Layout/HashAlignment` `EnforcedHashRocketStyle == 'separator'`.
    rocket_separator: bool,
    indentation: Indentation,
}

fn is_str(v: Option<&Value>, s: &str) -> bool {
    matches!(v, Some(Value::Str(x)) if x == s)
}

impl super::NativeCop for FirstHashElementIndentation {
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
            Some(Value::Str(s)) if s == "align_braces" => Style::AlignBrackets,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let width = configured_indentation_width(cop_config, config)?;
        // `config.for_enabled_cop('Layout/ArgumentAlignment')['EnforcedStyle']`.
        let fixed_arguments = config.cop_enabled_in_config("Layout/ArgumentAlignment")
            && is_str(
                config
                    .for_cop("Layout/ArgumentAlignment")
                    .and_then(|c| c.get("EnforcedStyle")),
                "with_fixed_indentation",
            );
        let ha = config.for_cop("Layout/HashAlignment");
        let separator = |key: &str| is_str(ha.and_then(|c| c.get(key)), "separator");
        let using_tabs = is_str(
            config
                .for_cop("Layout/IndentationStyle")
                .and_then(|c| c.get("EnforcedStyle")),
            "tabs",
        );
        Ok(Box::new(Settings {
            style,
            width,
            fixed_arguments,
            colon_separator: separator("EnforcedColonStyle"),
            rocket_separator: separator("EnforcedHashRocketStyle"),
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
            parents: parent_pairs(file.source, file.parse, Literal::Hash),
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
    /// `ignored_nodes` (hash starts).
    ignored: HashSet<usize>,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

/// One `pair` as the cop reads it.
struct Pair {
    begin: usize,
    end: usize,
    key_begin: usize,
    /// The key's Parser range end (a label's colon is not part of it).
    key_end: usize,
    value_begin: usize,
    /// `loc.operator.is?('=>')`.
    hash_rocket: bool,
}

fn pair_of(node: &Node<'_>) -> Option<Pair> {
    let a = node.as_assoc_node()?;
    let loc = a.location();
    let key = a.key().location();
    let hash_rocket = a.operator_loc().is_some_and(|o| o.as_slice() == b"=>");
    let mut key_end = key.end() as usize;
    // `a: 1` and `"a": 1`: Prism's key holds the colon, Parser's does not.
    if !hash_rocket && key_end > key.start() as usize {
        key_end -= 1;
    }
    Some(Pair {
        begin: loc.start() as usize,
        end: loc.end() as usize,
        key_begin: key.start() as usize,
        key_end,
        value_begin: a.value().location().start() as usize,
        hash_rocket,
    })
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
        if self.cfg.fixed_arguments {
            return;
        }
        let Some((paren, hashes)) = each_argument_node(self.src(), call, Literal::Hash) else {
            return;
        };
        for h in hashes {
            let hash = h.as_hash_node().expect("a hash");
            self.check(&hash, Some(paren));
            self.ignored.insert(hash.location().start() as usize);
        }
    }

    fn check(&mut self, hash: &HashNode<'pr>, left_paren: Option<usize>) {
        let start = hash.location().start() as usize;
        if self.ignored.contains(&start) {
            return;
        }
        let left_brace = hash.opening_loc().start() as usize;
        let elements: Vec<Node<'pr>> = hash.elements().iter().collect();
        let first_pair = elements.iter().find_map(pair_of);
        if let Some(fp) = &first_pair {
            if self.line(fp.begin) == self.line(left_brace) {
                return;
            }
            self.check_first_pair(start, &elements, fp, left_brace, left_paren);
        }
        let right_brace = hash.closing_loc().start() as usize;
        self.check_right_brace(
            start,
            right_brace,
            first_pair.is_some(),
            left_brace,
            left_paren,
        );
    }

    fn check_first_pair(
        &mut self,
        hash_start: usize,
        elements: &[Node<'pr>],
        first_pair: &Pair,
        left_brace: usize,
        left_paren: Option<usize>,
    ) {
        if !begins_its_line(self.src(), first_pair.begin) {
            return;
        }
        let offset = if self.separator_aligned(elements, first_pair) {
            self.longest_key_offset(elements)
        } else {
            0
        };
        let (delta, ty) = check_first(
            self.src(),
            self.cfg.style,
            self.cfg.width,
            first_pair.begin,
            left_brace,
            self.parents.get(&hash_start),
            left_paren,
            offset,
        );
        if delta == 0 {
            return;
        }
        let message = format!(
            "Use {} spaces for indentation in a hash, relative to {}.",
            self.cfg.width,
            base_description(ty)
        );
        let (begin, end) = (first_pair.begin, first_pair.end);
        if !self.seen.insert((begin, end)) {
            return;
        }
        // `autocorrect`: the whole pair, or only its first line when the
        // value starts on a later line than the key.
        let correction = if self.line(first_pair.value_begin) <= self.line(first_pair.key_begin) {
            self.correct(begin, end, delta, false)
        } else {
            let line_begin = line_start_of(self.src(), begin);
            let line_end = line_end_of(&self.src().raw, line_begin);
            self.correct(line_begin, line_end, delta, true)
        };
        self.push(begin, end, message, correction);
    }

    /// `separator_aligned?(hash_node, first_pair)`.
    fn separator_aligned(&self, elements: &[Node<'pr>], first_pair: &Pair) -> bool {
        let separator = if first_pair.hash_rocket {
            self.cfg.rocket_separator
        } else {
            self.cfg.colon_separator
        };
        separator && self.checkable_layout(elements)
    }

    /// `ValueAlignment#checkable_layout?`.
    fn checkable_layout(&self, elements: &[Node<'pr>]) -> bool {
        let src = self.src();
        let pairs: Vec<Pair> = elements.iter().filter_map(pair_of).collect();
        let first_line = |b: usize| line0(src, b);
        let last_line = |e: usize| line0(src, e);
        // `pairs_on_same_line?` (`HashElementNode#same_line?`).
        let same_line = pairs.windows(2).any(|w| {
            last_line(w[0].end) == first_line(w[1].begin)
                || first_line(w[0].begin) == last_line(w[1].end)
        });
        if same_line {
            return false;
        }
        // `mixed_delimiters?`.
        if pairs.iter().any(|p| p.hash_rocket) && pairs.iter().any(|p| !p.hash_rocket) {
            return false;
        }
        // `alignable_values?`.
        let first = &pairs[0];
        if src.raw[first.begin..first.end].last() == Some(&b':') {
            return false;
        }
        if pairs
            .iter()
            .any(|p| last_line(p.key_end) != first_line(p.value_begin))
        {
            return false;
        }
        // `pair_after_kwsplat_on_same_line?`.
        !elements.windows(2).any(|w| {
            let cur = w[1].location();
            w[1].as_assoc_node().is_some()
                && cur.start() as usize != first.begin
                && last_line(w[0].location().end() as usize) == first_line(cur.start() as usize)
        })
    }

    /// `check_based_on_longest_key`'s offset.
    fn longest_key_offset(&self, elements: &[Node<'pr>]) -> i64 {
        let src = self.src();
        let idx = src.line_index();
        let keys: Vec<(bool, i64)> = elements
            .iter()
            .filter_map(pair_of)
            .map(|p| {
                let single = line0(src, p.key_begin) == line0(src, p.key_end);
                let len = (idx.char_offset(p.key_end) - idx.char_offset(p.key_begin)) as i64;
                (single, len)
            })
            .collect();
        let (first_single, first_len) = keys[0];
        if !first_single {
            return 0;
        }
        let max = keys.iter().filter(|k| k.0).map(|k| k.1).max().unwrap_or(0);
        max - first_len
    }

    fn check_right_brace(
        &mut self,
        hash_start: usize,
        right_brace: usize,
        has_first: bool,
        left_brace: usize,
        left_paren: Option<usize>,
    ) {
        // A right brace on the line of the last value is accepted.
        let start = line_start_of(self.src(), right_brace);
        if self.src().raw[start..right_brace]
            .iter()
            .any(|&b| !is_space(b))
        {
            return;
        }
        let (expected, ty) = indent_base(
            self.src(),
            self.cfg.style,
            left_brace,
            has_first,
            self.parents.get(&hash_start),
            left_paren,
        );
        let delta = expected - column(self.src(), right_brace) as i64;
        if delta == 0 {
            return;
        }
        let (begin, end) = (right_brace, right_brace + 1);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let correction = self.correct(begin, end, delta, true);
        self.push(
            begin,
            end,
            message_for_right_brace(ty).to_string(),
            correction,
        );
    }

    /// `AlignmentCorrector.correct(corrector, processed_source, line_range,
    /// @column_delta)`, as edits and as upstream's corrector calls. For a
    /// `Parser::Source::Range` (`range`: the right brace, or a pair's first
    /// line) the taboo ranges are those of every string in the file.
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
        IndentBase::LeftBraceOrBracket => "the position of the opening brace",
        IndentBase::FirstColumnAfterLeftParenthesis => {
            "the first position after the preceding left parenthesis"
        }
        IndentBase::ParentHashKey => "the parent hash key",
        IndentBase::StartOfLine => "the start of the line where the left curly brace is",
    }
}

/// `message_for_right_brace(indent_base_type)`.
fn message_for_right_brace(ty: IndentBase) -> &'static str {
    match ty {
        IndentBase::LeftBraceOrBracket => "Indent the right brace the same as the left brace.",
        IndentBase::FirstColumnAfterLeftParenthesis => {
            "Indent the right brace the same as the first position after the preceding left parenthesis."
        }
        IndentBase::ParentHashKey => "Indent the right brace the same as the parent hash key.",
        IndentBase::StartOfLine => {
            "Indent the right brace the same as the start of the line where the left brace is."
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        // `on_hash`: a Prism hash always has its braces.
        self.check(node, None);
        ruby_prism::visit_hash_node(self, node);
    }
}
