//! Upstream's `FirstElementLineBreak` mixin
//! (`lib/rubocop/cop/mixin/first_element_line_break.rb`), shared by
//! `Layout/FirstArrayElementLineBreak`, `Layout/FirstHashElementLineBreak`,
//! `Layout/FirstMethodArgumentLineBreak` and
//! `Layout/FirstMethodParameterLineBreak`.
//!
//! # API
//!
//! A cop builds one [`FirstElementLineBreak`] per file with its name and
//! message, calls one of the two checks for every node its upstream
//! callback checks, and returns [`FirstElementLineBreak::into_offenses`]:
//!
//! - [`FirstElementLineBreak::check_children_line_break`]`(start, children,
//!   ignore_last)` is `check_children_line_break(node, children, start =
//!   node, ignore_last:)`. `start` is the byte offset of the node whose
//!   first line counts (upstream's `start`, which every caller leaves as
//!   `node`): `on_array` and `on_hash` pass the collection's start.
//! - [`FirstElementLineBreak::check_method_line_break`]`(node, children,
//!   ignore_last)` is `check_method_line_break(node, children,
//!   ignore_last:)`: the same check, only when the call or definition
//!   starting at byte `node` uses parentheses ([`method_uses_parens`]).
//!   `on_send`/`on_csend`/`on_super` and `on_def`/`on_defs` use it.
//!
//! `ignore_last` is the cop's `AllowMultilineFinalElement`
//! (`!!cop_config['AllowMultilineFinalElement']`). Cop-specific guards
//! (`AllowImplicitArrayLiterals`, `AllowedMethods`, a hash's `loc.begin`)
//! stay in the cops; [`line_prefix_ends_with`] is the regexp test both
//! `method_uses_parens?` and `FirstArrayElementLineBreak#assignment_on_same_line?`
//! make.
//!
//! `children` are the byte ranges (`(begin, end)` into `SourceFile::raw`)
//! of the Parser children upstream passes, in upstream's order; [`spans`]
//! makes them from Prism nodes. The cop must reproduce Parser's list, which
//! is not always one Prism field: a method call's arguments end with its
//! `&block` (a Parser `block_pass`, which Prism keeps apart as
//! `CallNode#block`), and when the last one is a brace-less hash it is
//! replaced by its pairs (`args.concat(args.pop.children)`); a `def`'s
//! parameters are Prism's `ParametersNode` groups merged back into source
//! order.
//!
//! The offense is the first element by line (`first_by_line`), with
//! upstream's correction `EmptyLineCorrector.insert_before(corrector, min)`:
//! a `"\n"` inserted before the element (a [`Corrector`] `insert_before`,
//! so it combines with other cops' insertions at the same position). A
//! second offense at a range already reported is dropped, as
//! `Cop::Base#add_offense` does.
//!
//! # Lines
//!
//! `first_line`/`last_line` are the lines of a range's start and end
//! offsets (Parser's `Range#last_line` is the line of `end_pos`); a
//! heredoc's range is its opener (`<<~X`) in both Parser and Prism, so its
//! body never counts.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::Node;
use std::collections::HashSet;

use super::super::util;

/// The byte ranges of `nodes`, as the `children` of the checks.
pub fn spans<'pr, 'n>(nodes: impl IntoIterator<Item = &'n Node<'pr>>) -> Vec<(usize, usize)>
where
    'pr: 'n,
{
    nodes
        .into_iter()
        .map(|n| {
            let l = n.location();
            (l.start() as usize, l.end() as usize)
        })
        .collect()
}

/// `node.source_range.source_line[0...limit.loc.column]` matches
/// `/\s*<ch>\s*$/`: the text of the line holding byte `node`, cut at the
/// character column of byte `limit` (which may be on another, longer or
/// shorter, line), ends with `ch` followed only by whitespace (Ruby's `\s`).
pub fn line_prefix_ends_with(src: &SourceFile, node: usize, limit: usize, ch: char) -> bool {
    let line = src.line_text(util::line0(src, node));
    let column = util::column(src, limit);
    let prefix: String = line.chars().take(column).collect();
    prefix
        .trim_end_matches(|c: char| c.is_ascii() && util::is_space(c as u8))
        .ends_with(ch)
}

/// `method_uses_parens?(node, limit)`: the call or definition starting at
/// byte `node` has an opening parenthesis right before the column of its
/// first child (starting at byte `limit`).
pub fn method_uses_parens(src: &SourceFile, node: usize, limit: usize) -> bool {
    line_prefix_ends_with(src, node, limit, '(')
}

/// The mixin's state for one cop and one file.
pub struct FirstElementLineBreak<'a> {
    cop_name: &'static str,
    message: &'static str,
    src: &'a SourceFile,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

impl<'a> FirstElementLineBreak<'a> {
    pub fn new(
        cop_name: &'static str,
        message: &'static str,
        src: &'a SourceFile,
    ) -> FirstElementLineBreak<'a> {
        FirstElementLineBreak {
            cop_name,
            message,
            src,
            offenses: vec![],
            seen: HashSet::new(),
        }
    }

    /// The offenses added so far.
    pub fn into_offenses(self) -> Vec<Offense> {
        self.offenses
    }

    /// `check_method_line_break(node, children, ignore_last:)`, for the call
    /// or definition starting at byte `node`.
    pub fn check_method_line_break(
        &mut self,
        node: usize,
        children: &[(usize, usize)],
        ignore_last: bool,
    ) {
        let Some(&(first, _)) = children.first() else {
            return;
        };
        if !method_uses_parens(self.src, node, first) {
            return;
        }
        self.check_children_line_break(node, children, ignore_last);
    }

    /// `check_children_line_break(node, children, start = node,
    /// ignore_last:)`; `start` is the byte offset of upstream's `start`.
    pub fn check_children_line_break(
        &mut self,
        start: usize,
        children: &[(usize, usize)],
        ignore_last: bool,
    ) {
        // first_by_line(children): `min_by` keeps the first of equal lines,
        // as `min_by_key` does.
        let Some(&min) = children.iter().min_by_key(|&&(b, _)| self.line(b)) else {
            return;
        };
        let line = self.line(start);
        if line != self.line(min.0) {
            return;
        }
        if Some(line) == self.last_line(children, ignore_last) {
            return;
        }
        self.add_offense(min);
    }

    /// `last_line(nodes, ignore_last:)`: the last line of any child, or the
    /// last first line with `ignore_last` (so a multi-line final element
    /// does not count).
    fn last_line(&self, children: &[(usize, usize)], ignore_last: bool) -> Option<usize> {
        children
            .iter()
            .map(|&(b, e)| self.line(if ignore_last { b } else { e }))
            .max()
    }

    /// `add_offense(min) { |corrector| EmptyLineCorrector.insert_before(corrector, min) }`.
    fn add_offense(&mut self, (begin, end): (usize, usize)) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        let mut corrector = Corrector::new(self.src.raw.len());
        // A node's range is always within the source.
        let _ = corrector.insert_before(begin, end, b"\n".to_vec());
        self.offenses.push(Offense {
            cop_name: self.cop_name.to_string(),
            severity: Severity::Convention,
            message: self.message.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }

    /// The 0-based line of byte `byte`.
    fn line(&self, byte: usize) -> usize {
        util::line0(self.src, byte)
    }
}
