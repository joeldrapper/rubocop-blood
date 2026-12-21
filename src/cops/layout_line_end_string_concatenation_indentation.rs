//! `Layout/LineEndStringConcatenationIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `dstr` that spans lines and whose children are all
//! single-line `str`/`dstr` nodes. Parser builds such a `dstr` only for
//! adjacent string literals (`'a' \` newline `'b'`): a literal spanning
//! lines is a `dstr` of one `str` per line, but every piece but the last
//! ends with its line break, so it is multiline, and a heredoc's range is
//! its opener, so it never spans lines. In Prism the adjacent literals are
//! an `InterpolatedStringNode` without an opening whose parts are the
//! literals (`StringNode`s and `InterpolatedStringNode`s with an opening,
//! one part per literal, flat as Parser's `dstr` children are).
//!
//! The cop also asks for the `dstr`'s Parser parent: whether it is one of
//! `PARENT_TYPES_FOR_INDENTED` (`nil`, `block`, `begin`, `def`, `defs`,
//! `if`), or a `pair` (whose column `base_column` takes). [`Checker::parent`]
//! derives it from the Prism ancestors.
//!
//! Positions: `loc.column` is a character column ([`column`]); corrections
//! are `AlignmentCorrector.correct` on each child, made call by call.

use super::mixins::multiline_expression_indentation::indentation_widths;
use super::nodes::{Id, Kind, NodeIndex};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{column, is_space, line_start_of};
use crate::config::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::Node;

pub const COP_NAME: &str = "Layout/LineEndStringConcatenationIndentation";

const MSG_ALIGN: &str = "Align parts of a string concatenated with backslash.";
const MSG_INDENT: &str = "Indent the first part of a string concatenated with backslash.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&LineEndStringConcatenationIndentation),
    notes: "0 diffs incl. -a/-A: spec corpus (g01-g08, 31 offenses), 5 default repos (479), aligned/indented x IndentationWidth 4/Width 3/tabs on 3 repos (~2.5k), edge cases (parents, numblock/itblock, CRLF, BOM, tabs, heredocs, multibyte)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct LineEndStringConcatenationIndentation;

struct Settings {
    /// `style == :aligned`.
    aligned: bool,
    /// `configured_indentation_width`.
    width: i64,
    indentation: Indentation,
    /// The target Ruby parses `_1` blocks as `numblock`.
    numblock: bool,
    /// The target Ruby parses `it` blocks as `itblock`.
    itblock: bool,
}

impl super::NativeCop for LineEndStringConcatenationIndentation {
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
        let aligned = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "aligned" => true,
            Some(Value::Str(s)) if s == "indented" => false,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let (width, _) = indentation_widths(cop_config, config)?;
        // `Alignment#using_tabs?`: `AlignmentCorrector` then corrects
        // nothing (this cop never passes `tab_indentation: true`).
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        let ruby = config.target_ruby_version();
        Ok(Box::new(Settings {
            aligned,
            width,
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            strings: std::cell::OnceCell::new(),
            stack: vec![],
            offenses: vec![],
        };
        let nodes = file.nodes();
        for (id, node) in nodes.of(Kind::InterpolatedStringNode) {
            // The old walk checked it in the enter hook.
            if nodes.entered(id) {
                v.on_dstr(
                    nodes,
                    id,
                    &node.as_interpolated_string_node().expect("dstr"),
                );
            }
        }
        v.offenses
    }
}

/// What the cop needs of the `dstr`'s Parser parent.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Parent {
    /// One of `PARENT_TYPES_FOR_INDENTED`.
    Indented,
    /// A `pair` starting at this byte.
    Pair(usize),
    Other,
}

struct Checker<'a, 'f, 'pr> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    /// Built on the first offense.
    strings: std::cell::OnceCell<StringRanges>,
    /// The Prism ancestors of the node being checked, as the old walk's
    /// stack held them ([`Checker::fill_stack`]).
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
}

/// A child of the `dstr`: its range.
type Child = (usize, usize);

impl<'pr> Checker<'_, '_, 'pr> {
    fn col(&self, pos: usize) -> i64 {
        column(self.file.source, pos) as i64
    }

    fn line(&self, pos: usize) -> usize {
        self.file.source.line_index().line_of(pos)
    }

    /// `multiline?` of a range (`last_line > first_line`, the last line
    /// being the line of `end_pos`).
    fn multiline(&self, (b, e): Child) -> bool {
        self.line(e) > self.line(b)
    }

    /// `on_dstr`, for a Prism node that is a Parser `dstr` of adjacent
    /// literals.
    fn on_dstr(
        &mut self,
        nodes: &NodeIndex<'pr>,
        id: Id,
        node: &ruby_prism::InterpolatedStringNode<'pr>,
    ) {
        let Some(children) = self.strings_concatenated_with_backslash(node) else {
            return;
        };
        self.fill_stack(nodes, id);
        if self.cfg.aligned && !self.always_indented() {
            let target = self.col(children[0].0);
            self.check_aligned(&children, 1, target);
        } else {
            let parent = self.parent();
            self.check_indented(&children, parent);
            let target = self.indented_column(&children, parent);
            self.check_aligned(&children, 2, target);
        }
    }

    /// The old walk's stack at node `id`, root first: the branch nodes it
    /// entered through the hook (but for the kinds below), plus the
    /// statements, `else`, `rescue`, `ensure` and block nodes, which their
    /// own `visit_*` pushed however they were reached.
    fn fill_stack(&mut self, nodes: &NodeIndex<'pr>, id: Id) {
        self.stack.clear();
        self.stack.extend(
            nodes
                .ancestors(id)
                .filter(|&a| {
                    matches!(
                        nodes.kind(a),
                        Kind::StatementsNode
                            | Kind::ElseNode
                            | Kind::RescueNode
                            | Kind::EnsureNode
                            | Kind::BlockNode
                    ) || nodes.entered(a)
                })
                .map(|a| dup(nodes.node(a))),
        );
        self.stack.reverse();
    }

    /// `strings_concatenated_with_backslash?`: the children when the node is
    /// multiline, all of them are string literals (`str`/`dstr`) and none
    /// is multiline.
    fn strings_concatenated_with_backslash(
        &self,
        node: &ruby_prism::InterpolatedStringNode<'pr>,
    ) -> Option<Vec<Child>> {
        if node.opening_loc().is_some() {
            // One literal: Parser's `dstr` of its parts has a `begin` (an
            // interpolation) or a multiline piece, if it is a `dstr` at all.
            return None;
        }
        let loc = node.location();
        if !self.multiline((loc.start() as usize, loc.end() as usize)) {
            return None;
        }
        let mut children = vec![];
        for part in &node.parts() {
            let literal = match &part {
                Node::StringNode { .. } => part.as_string_node()?.opening_loc().is_some(),
                Node::InterpolatedStringNode { .. } => {
                    part.as_interpolated_string_node()?.opening_loc().is_some()
                }
                _ => false,
            };
            if !literal {
                return None;
            }
            let r = alignment_corrector::node_range(&part);
            if self.multiline(r) {
                return None;
            }
            children.push(r);
        }
        (!children.is_empty()).then_some(children)
    }

    /// `always_indented?`: `PARENT_TYPES_FOR_INDENTED.include?(parent&.type)`.
    fn always_indented(&self) -> bool {
        self.parent() == Parent::Indented
    }

    /// The Parser parent of the node being visited (the top of the stack is
    /// its Prism parent).
    fn parent(&self) -> Parent {
        let n = self.stack.len();
        let Some(p) = self.stack.last() else {
            return Parent::Indented;
        };
        let up = |i: usize| n.checked_sub(i + 1).map(|i| &self.stack[i]);
        match p {
            Node::StatementsNode { .. } => {
                let count = p.as_statements_node().map_or(0, |s| s.body().len());
                let Some(owner) = up(1) else {
                    return Parent::Indented;
                };
                if count > 1 {
                    // Several statements are a `begin`, except directly in a
                    // `begin ... end` without `rescue`/`ensure` (`kwbegin`).
                    return match owner.as_begin_node() {
                        Some(b) if b.rescue_clause().is_none() && b.ensure_clause().is_none() => {
                            Parent::Other
                        }
                        _ => Parent::Indented,
                    };
                }
                match owner {
                    // `nil` (the root), `def`/`defs`, `if`, `begin`.
                    Node::ProgramNode { .. }
                    | Node::DefNode { .. }
                    | Node::IfNode { .. }
                    | Node::UnlessNode { .. }
                    | Node::ParenthesesNode { .. }
                    | Node::EmbeddedStatementsNode { .. } => Parent::Indented,
                    Node::BlockNode { .. } => {
                        self.block_parent(owner.as_block_node().and_then(|b| b.parameters()))
                    }
                    Node::LambdaNode { .. } => {
                        self.block_parent(owner.as_lambda_node().and_then(|b| b.parameters()))
                    }
                    // The `else` of an `if`/`unless` (or a ternary) is the
                    // `if`; of a `case` or `rescue`, those.
                    Node::ElseNode { .. } => match up(2) {
                        Some(Node::IfNode { .. } | Node::UnlessNode { .. }) => Parent::Indented,
                        _ => Parent::Other,
                    },
                    _ => Parent::Other,
                }
            }
            // The condition of an `if`, unless it is an `in` guard
            // (`if_guard`/`unless_guard`).
            Node::IfNode { .. } | Node::UnlessNode { .. } => match up(1) {
                Some(Node::InNode { .. }) => {
                    let guard = up(1)
                        .and_then(|i| i.as_in_node())
                        .is_some_and(|i| i.pattern().location().start() == p.location().start());
                    if guard {
                        Parent::Other
                    } else {
                        Parent::Indented
                    }
                }
                _ => Parent::Indented,
            },
            Node::ParenthesesNode { .. } => Parent::Indented,
            Node::AssocNode { .. } => Parent::Pair(p.location().start() as usize),
            _ => Parent::Other,
        }
    }

    /// A block's type: `numblock`/`itblock` (not indented) when the target
    /// Ruby has them, otherwise `block`.
    fn block_parent(&self, params: Option<Node<'pr>>) -> Parent {
        match params {
            Some(Node::NumberedParametersNode { .. }) if self.cfg.numblock => Parent::Other,
            Some(Node::ItParametersNode { .. }) if self.cfg.itblock => Parent::Other,
            _ => Parent::Indented,
        }
    }

    /// `check_aligned`.
    fn check_aligned(&mut self, children: &[Child], start_index: usize, target_column: i64) {
        let mut base_column = self.col(children[start_index - 1].0);
        // `same_column_runs`.
        let rest = &children[start_index..];
        let mut i = 0;
        while i < rest.len() {
            let column = self.col(rest[i].0);
            let mut j = i + 1;
            while j < rest.len() && self.col(rest[j].0) == self.col(rest[j - 1].0) {
                j += 1;
            }
            if column != base_column && column != target_column {
                self.register(&rest[i..j], MSG_ALIGN, target_column - column);
            }
            base_column = column;
            i = j;
        }
    }

    /// `check_indented`.
    fn check_indented(&mut self, children: &[Child], parent: Parent) {
        let delta = self.indented_column(children, parent) - self.col(children[1].0);
        if delta != 0 {
            self.register(&children[1..2], MSG_INDENT, delta);
        }
    }

    /// `indented_column`.
    fn indented_column(&self, children: &[Child], parent: Parent) -> i64 {
        self.base_column(children[0], parent) + self.cfg.width
    }

    /// `base_column`: the `pair`'s column, or that of the first non-space
    /// character of the child's line (`source_line =~ /\S/`).
    fn base_column(&self, child: Child, parent: Parent) -> i64 {
        if let Parent::Pair(start) = parent {
            return self.col(start);
        }
        let src = self.file.source;
        let start = line_start_of(src, child.0);
        let first = start
            + src.raw[start..]
                .iter()
                .take_while(|&&b| is_space(b) && b != b'\n')
                .count();
        self.col(first)
    }

    /// `register_misaligned_run` / `add_offense_and_correction`: an offense
    /// at the run's first child, whose correction is `AlignmentCorrector`
    /// on each child of the run.
    fn register(&mut self, run: &[Child], message: &str, delta: i64) {
        let src = &self.file.source.raw;
        let strings = self
            .strings
            .get_or_init(|| StringRanges::new(src, self.file.parse));
        let ind = self.cfg.indentation;
        let mut edits = vec![];
        for &(b, e) in run {
            edits.extend(alignment_corrector::correct(
                src, strings, b, e, delta, false, ind,
            ));
        }
        let corrector = if edits.is_empty() {
            None
        } else {
            alignment_corrector::corrector(src, |c| {
                run.iter().try_for_each(|&(b, e)| {
                    alignment_corrector::correct_into(c, src, strings, b, e, delta, false, ind)
                })
            })
        };
        let (begin, end) = run[0];
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }
}

/// A copy of a Prism node handle (Prism nodes are pointers into the parse
/// result without `Drop`, but not `Clone`).
fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the parse
    // result's lifetime and has no `Drop`; a bitwise copy is another handle.
    unsafe { std::ptr::read(n) }
}
