//! `Layout/ClosingParenthesisIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks the `)` of every `send`/`csend` with
//! parentheses, every parenthesised `begin` and every `def`/`defs` argument
//! list, when the `)` begins its line. The Parser nodes, from Prism:
//!
//! * `send`: a `CallNode` whose opening is `(` (`a[1]` has no `begin` in
//!   Parser); its elements are the arguments plus a `&blk`. `not(a)` is a
//!   `send` with parentheses and no arguments.
//! * `begin`: a `ParenthesesNode` (also a parenthesised pattern), except a
//!   `def (expr).name` receiver, which Parser keeps without parentheses;
//!   an `EmbeddedStatementsNode` (`#{` .. `}`); a `PinnedExpressionNode`
//!   (`^(expr)`, whose `begin` holds the expression).
//! * `args`: a `DefNode`'s parentheses and parameters, in source order.
//!
//! The correction is `AlignmentCorrector.correct` on the `)` range (not a
//! node), so every string of the file is taboo, not just the node's own.

use super::nodes::{Kind, NodeIndex};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, column, is_space, line0};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node, ParseResult};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/ClosingParenthesisIndentation";

const MSG_ALIGN: &str = "Align `)` with `(`.";

pub struct ClosingParenthesisIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ClosingParenthesisIndentation),
    notes: "Verified 0 diffs vs 1.92.3: spec corpus (17), corpus own config (3), stress IndentationWidth 4/1/0, Layout/IndentationWidth Width 3/5/8, IndentationStyle tabs (~48.4k offenses each on src), Prism 3.4, mutated-indent repos (~2k), adversarial (CRLF, BOM, binary, heredocs, interpolation, pins, &., _1/it, directives, Ruby 2.7-3.4); -a/-A identical; non-integer IndentationWidth goes to the bridge",
};

#[derive(Debug)]
struct Config {
    /// `Alignment#configured_indentation_width`.
    width: i64,
    /// `Layout/IndentationStyle: EnforcedStyle: tabs`: the corrector makes
    /// no edits (tab correction is off for this cop).
    using_tabs: bool,
}

impl super::NativeCop for ClosingParenthesisIndentation {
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
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.get("EnforcedStyle"))
            .is_some_and(|v| matches!(v, crate::config::Value::Str(s) if s == "tabs"));
        Ok(Box::new(Config { width, using_tabs }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check_file(self, file.source, file.parse, file.nodes())
    }
}

fn check_file(
    cfg: &Config,
    source: &SourceFile,
    parse: &ParseResult<'_>,
    nodes: &NodeIndex<'_>,
) -> Vec<Offense> {
    let mut v = Checker {
        cfg,
        source,
        parse,
        strings: None,
        skip_paren: None,
        seen: HashSet::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        Kind::CallNode,
        Kind::ParenthesesNode,
        Kind::EmbeddedStatementsNode,
        Kind::PinnedExpressionNode,
        Kind::DefNode,
    ]) {
        let n = nodes.node(id);
        if let Some(node) = n.as_call_node() {
            v.call_node(&node);
        } else if let Some(node) = n.as_parentheses_node() {
            v.parentheses_node(&node);
        } else if let Some(node) = n.as_embedded_statements_node() {
            v.embedded_statements_node(&node);
        } else if let Some(node) = n.as_pinned_expression_node() {
            v.pinned_expression_node(&node);
        } else if let Some(node) = n.as_def_node() {
            v.def_node(&node);
        }
    }
    v.offenses
}

/// An element's start (for its line and column) and, for a hash, its
/// children's starts (`all_elements_aligned?` looks inside a first hash).
struct Element {
    start: usize,
    hash_children: Option<Vec<usize>>,
}

fn element(node: &Node<'_>) -> Element {
    let hash_children = if let Some(h) = node.as_hash_node() {
        Some(h.elements().iter().map(|e| start(&e)).collect())
    } else {
        node.as_keyword_hash_node()
            .map(|h| h.elements().iter().map(|e| start(&e)).collect())
    };
    Element {
        start: start(node),
        hash_children,
    }
}

fn start(node: &Node<'_>) -> usize {
    node.location().start() as usize
}

struct Checker<'a, 'p> {
    cfg: &'a Config,
    source: &'a SourceFile,
    parse: &'a ParseResult<'p>,
    /// The file's string ranges, built on the first correction.
    strings: Option<StringRanges>,
    /// The start of a `def (expr).name` receiver's parentheses.
    skip_paren: Option<usize>,
    seen: HashSet<usize>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn src(&self) -> &[u8] {
        &self.source.raw
    }

    fn col(&self, byte: usize) -> i64 {
        column(self.source, byte) as i64
    }

    fn line(&self, byte: usize) -> usize {
        line0(self.source, byte)
    }

    /// `processed_source.line_indentation(line)`: the leading `\s` of the
    /// line holding `byte`.
    fn line_indentation(&self, byte: usize) -> i64 {
        let idx = self.source.line_index();
        let s = idx.line_start(idx.line_of(byte));
        self.src()[s..]
            .iter()
            .take_while(|&&b| is_space(b) && b != b'\n')
            .count() as i64
    }

    /// `check(node, elements)`: `left`/`right` are the parentheses, `node`
    /// the Parser node's start (for `check_for_no_elements`).
    fn check(&mut self, node: usize, left: usize, right: usize, elements: &[Element]) {
        if !begins_its_line(self.source, right) {
            return;
        }
        let left_col = self.col(left);
        let right_col = self.col(right);
        let correct = if elements.is_empty() {
            // `correct_column_candidates`.
            let candidates = [self.line_indentation(left), left_col, self.col(node)];
            if candidates.contains(&right_col) {
                return;
            }
            candidates[0]
        } else {
            let c = self.expected_column(left, left_col, elements);
            if c == right_col {
                return;
            }
            c
        };
        let delta = correct - right_col;
        let message = if correct == left_col {
            MSG_ALIGN.to_string()
        } else {
            format!("Indent `)` to column {correct} (not {right_col})")
        };
        if !self.seen.insert(right) {
            return;
        }
        let strings = self
            .strings
            .get_or_insert_with(|| StringRanges::new(&self.source.raw, self.parse));
        let ind = Indentation {
            using_tabs: self.cfg.using_tabs,
            width: 2,
        };
        let src = &self.source.raw;
        let edits =
            alignment_corrector::correct_range(src, strings, right, right + 1, delta, false, ind);
        let corrector = alignment_corrector::corrector(src, |c| {
            alignment_corrector::correct_range_into(
                c,
                src,
                strings,
                right,
                right + 1,
                delta,
                false,
                ind,
            )
        });
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: right,
            end: right + 1,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }

    fn expected_column(&self, left: usize, left_col: i64, elements: &[Element]) -> i64 {
        let first = &elements[0];
        if self.line(first.start) > self.line(left) {
            let indent = self.line_indentation(first.start) - self.cfg.width;
            indent.max(0)
        } else if self.all_elements_aligned(elements) {
            left_col
        } else {
            self.line_indentation(first.start)
        }
    }

    fn all_elements_aligned(&self, elements: &[Element]) -> bool {
        let starts: Vec<usize> = match &elements[0].hash_children {
            Some(children) => children.clone(),
            None => elements.iter().map(|e| e.start).collect(),
        };
        let mut cols: Vec<i64> = starts.iter().map(|&s| self.col(s)).collect();
        cols.sort_unstable();
        cols.dedup();
        cols.len() == 1
    }

    fn check_locs(
        &mut self,
        node: usize,
        left: Location<'_>,
        right: Location<'_>,
        elements: &[Element],
    ) {
        self.check(
            node,
            left.start() as usize,
            right.start() as usize,
            elements,
        );
    }
}

impl Checker<'_, '_> {
    fn call_node(&mut self, node: &ruby_prism::CallNode<'_>) {
        if let (Some(open), Some(close)) = (node.opening_loc(), node.closing_loc())
            && open.as_slice() == b"("
        {
            let mut elements: Vec<Element> = node
                .arguments()
                .map(|a| a.arguments().iter().map(|e| element(&e)).collect())
                .unwrap_or_default();
            if let Some(b) = node.block()
                && b.as_block_argument_node().is_some()
            {
                elements.push(element(&b));
            }
            self.check_locs(start(&node.as_node()), open, close, &elements);
        }
    }

    fn parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'_>) {
        let s = node.location().start() as usize;
        if self.skip_paren != Some(s) {
            let elements: Vec<Element> = match node.body() {
                None => vec![],
                Some(b) => match b.as_statements_node() {
                    Some(st) => st.body().iter().map(|e| element(&e)).collect(),
                    None => vec![element(&b)],
                },
            };
            self.check_locs(s, node.opening_loc(), node.closing_loc(), &elements);
        }
    }

    fn embedded_statements_node(&mut self, node: &ruby_prism::EmbeddedStatementsNode<'_>) {
        let elements: Vec<Element> = node
            .statements()
            .map(|st| st.body().iter().map(|e| element(&e)).collect())
            .unwrap_or_default();
        self.check_locs(
            node.location().start() as usize,
            node.opening_loc(),
            node.closing_loc(),
            &elements,
        );
    }

    fn pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'_>) {
        let lparen = node.lparen_loc();
        let elements = [element(&node.expression())];
        self.check_locs(
            lparen.start() as usize,
            lparen,
            node.rparen_loc(),
            &elements,
        );
    }

    fn def_node<'pr>(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if let Some(r) = node.receiver()
            && r.as_parentheses_node().is_some()
        {
            self.skip_paren = Some(start(&r));
        }
        if let (Some(open), Some(close)) = (node.lparen_loc(), node.rparen_loc()) {
            let mut params: Vec<Node<'pr>> = vec![];
            if let Some(p) = node.parameters() {
                params.extend(p.requireds().iter());
                params.extend(p.optionals().iter());
                params.extend(p.rest());
                params.extend(p.posts().iter());
                params.extend(p.keywords().iter());
                params.extend(p.keyword_rest());
                params.extend(p.block());
            }
            params.sort_by_key(start);
            let elements: Vec<Element> = params.iter().map(element).collect();
            // The `args` node starts at its `(`.
            self.check_locs(open.start() as usize, open, close, &elements);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    type Found = (String, usize, Vec<(usize, usize, Vec<u8>)>);

    fn run(src: &str, using_tabs: bool) -> Vec<Found> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let cfg = Config {
            width: 2,
            using_tabs,
        };
        let mut v: Vec<_> = check_file(&cfg, &file, &parse, &NodeIndex::build(&parse.node()))
            .into_iter()
            .map(|o| {
                assert_eq!(o.correctable, !o.edits.is_empty());
                (
                    o.message,
                    o.begin,
                    o.edits
                        .into_iter()
                        .map(|e| (e.begin, e.end, e.replacement))
                        .collect(),
                )
            })
            .collect();
        v.sort_by_key(|o| o.1);
        v
    }

    #[test]
    fn outdents_and_aligns() {
        let src = "some_method(\n  a\n  )\n";
        assert_eq!(
            run(src, false),
            vec![(
                "Indent `)` to column 0 (not 2)".to_string(),
                19,
                vec![(17, 19, vec![])]
            )]
        );
        let src = "some_method(a,\n            b\n  )\n";
        assert_eq!(
            run(src, false),
            vec![(MSG_ALIGN.to_string(), 31, vec![(31, 31, vec![b' '; 9])])]
        );
        assert!(run("some_method(a,\n            b\n           )\n", false).is_empty());
    }

    #[test]
    fn no_elements_and_tabs() {
        // `not(a)` has parentheses and no arguments in Parser.
        let src = "x = not(a\n )\n";
        assert_eq!(run(src, false)[0].0, "Indent `)` to column 0 (not 1)");
        assert!(run("foo(\n)\n", false).is_empty());
        let r = run("foo(\n  a\n  )\n", true);
        assert_eq!(r.len(), 1);
        assert!(r[0].2.is_empty());
    }

    #[test]
    fn inside_strings_is_taboo() {
        let src = "x = \"#{foo(\n  a\n  )}\"\n";
        let r = run(src, false);
        assert_eq!(r.len(), 1);
        assert!(r[0].2.is_empty());
        // A `def (expr).name` receiver is not a `begin` in Parser.
        assert!(run("def (a\n  ).b; end\n", false).is_empty());
    }
}
