//! Upstream's `MultilineElementLineBreaks` mixin
//! (`lib/rubocop/cop/mixin/multiline_element_line_breaks.rb`), shared by
//! `Layout/MultilineArrayLineBreaks`, `Layout/MultilineHashKeyLineBreaks`,
//! `Layout/MultilineMethodArgumentLineBreaks` and
//! `Layout/MultilineMethodParameterLineBreaks`.
//!
//! # API
//!
//! A cop builds one [`ElementLineBreaks`] per file with its name and
//! message, calls [`ElementLineBreaks::check_line_breaks`] once for every
//! node upstream's callback passes to `check_line_breaks`, and returns
//! [`ElementLineBreaks::into_offenses`]. The cop only supplies the element
//! list: `children` must be the Prism nodes whose ranges are the Parser
//! children upstream passes (`node.children`, `node.pairs`,
//! `node.arguments`, ...), in source order. Each element is used for its
//! location (first and last line, offense range) and its subtree (heredocs
//! opened in it).
//!
//! Every offense is the element's range, with upstream's correction
//! `EmptyLineCorrector.insert_before(corrector, child)`: a `"\n"` inserted
//! before the element (a [`Corrector`] `insert_before`, not a replacement,
//! so it combines with other cops' insertions at the same position).
//!
//! # Lines
//!
//! `first_line`/`last_line` are the lines of the element's start and end
//! offsets (Parser's `Range#last_line` is the line of `end_pos`), and a
//! heredoc's line is the line of its opener (`<<~X`), which is the whole
//! location of a heredoc in both Parser and Prism.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    InterpolatedStringNode, InterpolatedXStringNode, Location, Node, StringNode, Visit, XStringNode,
};
use std::collections::HashSet;

/// The mixin's state for one cop and one file.
pub struct ElementLineBreaks<'a> {
    cop_name: &'static str,
    message: &'static str,
    src: &'a SourceFile,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

impl<'a> ElementLineBreaks<'a> {
    pub fn new(
        cop_name: &'static str,
        message: &'static str,
        src: &'a SourceFile,
    ) -> ElementLineBreaks<'a> {
        ElementLineBreaks {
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

    /// `check_line_breaks(_node, children, ignore_last:)`.
    pub fn check_line_breaks(&mut self, children: &[Node<'_>], ignore_last: bool) {
        if self.all_on_same_line(children, ignore_last) {
            return;
        }

        // Lines on which a heredoc opens in `children[..heredocs_upto]`,
        // gathered only once an element needs `heredoc_opened_before?`.
        let mut heredoc_lines: HashSet<usize> = HashSet::new();
        let mut heredocs_upto = 0;

        let mut last_seen_line: Option<usize> = None;
        for (index, child) in children.iter().enumerate() {
            let first_line = self.first_line(child);
            if last_seen_line.is_some_and(|l| l >= first_line) {
                // heredoc_opened_before?(children.first(index), child)
                for previous in &children[heredocs_upto..index] {
                    let mut v = Heredocs {
                        src: self.src,
                        lines: &mut heredoc_lines,
                    };
                    v.visit(previous);
                }
                heredocs_upto = index;
                if heredoc_lines.contains(&first_line) {
                    continue;
                }

                self.add_offense(child);
            } else {
                last_seen_line = Some(self.last_line(child));
            }
        }
    }

    /// `all_on_same_line?(nodes, ignore_last:)`.
    fn all_on_same_line(&self, nodes: &[Node<'_>], ignore_last: bool) -> bool {
        let (Some(first), Some(last)) = (nodes.first(), nodes.last()) else {
            return true;
        };
        if ignore_last {
            // same_line?(nodes.first, nodes.last)
            return self.first_line(first) == self.first_line(last);
        }
        self.first_line(first) == self.last_line(last)
    }

    /// `add_offense(child) { |corrector| EmptyLineCorrector.insert_before(corrector, child) }`.
    fn add_offense(&mut self, child: &Node<'_>) {
        let l = child.location();
        let (begin, end) = (l.start() as usize, l.end() as usize);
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

    /// `node.first_line`.
    fn first_line(&self, node: &Node<'_>) -> usize {
        super::super::util::line0(self.src, node.location().start() as usize)
    }

    /// `node.last_line`.
    fn last_line(&self, node: &Node<'_>) -> usize {
        super::super::util::line0(self.src, node.location().end() as usize)
    }
}

/// `previous.each_node(:any_str).any? { |str| str.heredoc? && ... }`: the
/// lines of every heredoc (`str`, `dstr` or `xstr` with a heredoc map) in a
/// subtree, the subtree's root included.
struct Heredocs<'s, 'h> {
    src: &'s SourceFile,
    lines: &'h mut HashSet<usize>,
}

impl Heredocs<'_, '_> {
    fn add(&mut self, opening: Option<Location<'_>>, start: usize) {
        if opening.is_some_and(|o| o.as_slice().starts_with(b"<<")) {
            self.lines
                .insert(super::super::util::line0(self.src, start));
        }
    }
}

impl<'pr> Visit<'pr> for Heredocs<'_, '_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.add(node.opening_loc(), node.location().start() as usize);
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.add(node.opening_loc(), node.location().start() as usize);
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &XStringNode<'pr>) {
        self.add(Some(node.opening_loc()), node.location().start() as usize);
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(&mut self, node: &InterpolatedXStringNode<'pr>) {
        self.add(Some(node.opening_loc()), node.location().start() as usize);
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}
