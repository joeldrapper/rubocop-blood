//! `Layout/BlockAlignment`, on Parser-shaped ancestor frames built from
//! Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment#using_tabs?`, `RangeHelp`,
//! `Util#begins_its_line?`/`#same_line?`) checks every `block`, `numblock`
//! and `itblock` (all three alike, so the target Ruby's block flavour does
//! not matter) by walking the block's ancestors. The walk here keeps, for
//! the current position in the tree, a stack of the Parser ancestors with
//! what the cop reads from them: the expression range (its first line and
//! column, the first line of its source) and whether it is one of
//! `block_end_align_target?`'s parent kinds. The Parser shape it follows:
//!
//! * a call with a literal block (and `super`/`zsuper` with one, and
//!   `-> {}`) is a `block` whose `send` child (the call without the block,
//!   [`send_range`]) holds the receiver and the arguments, while the
//!   parameters and the body are children of the `block` itself;
//! * several statements are a `begin` (first to last statement), except
//!   directly in `(...)`, `#{...}` and a plain `begin ... end` (`kwbegin`),
//!   which are themselves the `begin`/`kwbegin`;
//! * `rescue`/`ensure` bodies are `(ensure (rescue body resbody... else)
//!   ensure_body)`, with the `resbody` clauses as siblings, and `a rescue b`
//!   is `(rescue a (resbody nil nil b) nil)`;
//! * an attribute or index assignment (`a.b = c`, `a[i] = c`) is a send
//!   that is `assignment?` (`setter_method?`); the targets of `a.b, c = d`
//!   and `a.b += c` are sends that are not;
//! * `a op= b` is `op_asgn` whose `lhs` is the target (`a`, `x.y`, `x[i]`;
//!   the call targets are sends holding their receiver), `a, b = c` is
//!   `masgn` whose `lhs` is the `mlhs` (with its parentheses, if any);
//! * the `=~` call of `/(?<n>.)/ =~ s` is not a send (`match_with_lvasgn`),
//!   and a `shareable_constant_value` wrapper is not a node.
//!
//! Every other Prism node is a frame with Prism's range, which is Parser's
//! for every node whose start can matter here.
//!
//! The corrector has no side effects, so it runs for every offense.

use super::nodes::Kind as NodeKind;
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use crate::source::{LineIndex, Quote};
use ruby_prism::{
    BeginNode, BlockArgumentNode, CallAndWriteNode, CallNode, CallOperatorWriteNode,
    CallOrWriteNode, ConstantPathNode, ForwardingSuperNode, IndexAndWriteNode,
    IndexOperatorWriteNode, IndexOrWriteNode, Location, MatchWriteNode, MultiWriteNode, Node,
    RescueModifierNode, RescueNode, SplatNode, StatementsNode, SuperNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/BlockAlignment";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Either,
    StartOfBlock,
    StartOfLine,
}

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    style: Style,
    /// `Layout/IndentationStyle: tabs` (`Alignment#using_tabs?`).
    tabs: bool,
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BlockAlignment),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (g01-g14, 50 offenses), full spec suite (88), 10 corpus variants (218), start_of_block/start_of_line and TargetRubyVersion 3.4 on the default repos, edge cases under all 3 styles x Ruby 2.7/3.4 x IndentationStyle spaces/tabs (do/end and braces, chains, end.method, blocks as args/in brackets, every assignment/op-assign/masgn form, &., numblock/itblock, lambdas, super/zsuper, heredoc args, rescue/ensure, endless defs, CRLF, ISO-8859-1, Shift_JIS, binary, multibyte before the block)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct BlockAlignment;

impl super::NativeCop for BlockAlignment {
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
        let (style, name) = match cop_config.str("EnforcedStyleAlignWith") {
            Some("either") => (Style::Either, "either"),
            Some("start_of_block") => (Style::StartOfBlock, "start_of_block"),
            Some("start_of_line") => (Style::StartOfLine, "start_of_line"),
            _ => {
                return Err(format!(
                    "unsupported EnforcedStyleAlignWith {:?}",
                    cop_config.get("EnforcedStyleAlignWith").map(|v| v.to_s())
                ));
            }
        };
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStylesAlignWith`.
        if !cop_config
            .strings("SupportedStylesAlignWith")
            .iter()
            .any(|s| s == name)
        {
            return Err(format!("EnforcedStyleAlignWith {name} not supported"));
        }
        let tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings { style, tabs }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // `check_block_alignment` returns unless the block's `end` (or `}`)
        // begins its line. Every block it checks is a BlockNode (of a call,
        // `super` or `zsuper`) or a LambdaNode: without such a closing the
        // walk (with its frames) has nothing to report.
        let nodes = file.nodes();
        let closing_begins_line =
            |l: Location<'_>| super::util::begins_its_line(file.source, l.start() as usize);
        let candidate = nodes
            .ids_of_any(&[NodeKind::BlockNode, NodeKind::LambdaNode])
            .into_iter()
            .any(|id| {
                let n = nodes.node(id);
                if let Some(b) = n.as_block_node() {
                    closing_begins_line(b.closing_loc())
                } else {
                    n.as_lambda_node()
                        .is_some_and(|l| closing_begins_line(l.closing_loc()))
                }
            });
        if !candidate {
            return vec![];
        }
        let mut w = Walker {
            file,
            src: &file.source.raw,
            idx: file.source.line_index(),
            cfg: self,
            frames: Vec::new(),
            pushed: Vec::new(),
            plain: HashSet::new(),
            offenses: Vec::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// A byte range.
type R = (usize, usize);

fn range(l: &Location<'_>) -> R {
    (l.start() as usize, l.end() as usize)
}

fn node_range(n: &Node<'_>) -> R {
    range(&n.location())
}

/// What `block_end_align_target?` sees in a parent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `assignment?` (but `op_asgn`/`masgn`), `any_def`, `splat`, `and`,
    /// `or`: always a target.
    Target,
    /// `op_asgn`, with its `lhs` range.
    OpAsgn(R),
    /// `masgn`, with its `mlhs` range.
    Masgn(R),
    /// `send`/`csend`.
    Send {
        csend: bool,
        /// `assignment?`, i.e. `setter_method?`: an attribute or index
        /// assignment (`a.b = c`, `a[i] = c`), which has `loc.operator`.
        asgn: bool,
        /// The method is `<<`.
        shl: bool,
        /// The method is `[]`.
        index: bool,
        /// The receiver's range.
        recv: Option<R>,
    },
    Other,
}

/// A Parser node on the ancestor stack.
#[derive(Debug, Clone, Copy)]
struct Frame {
    r: R,
    kind: Kind,
}

fn other(r: R) -> Frame {
    Frame {
        r,
        kind: Kind::Other,
    }
}

/// What the cop reads from a `block` node.
struct BlockInfo {
    /// The block's expression.
    r: R,
    /// `loc.begin` (`do` / `{`).
    begin: usize,
    /// `loc.end` (`end` / `}`).
    end: R,
    /// Start of `send_node.selector || send_node.source_range`.
    selector: usize,
    /// `send_node.arguments + node.arguments`.
    args: Vec<R>,
}

/// A start node: a frame of the lineage, or the `lhs` of one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Start {
    Frame(usize),
    Lhs(usize),
}

/// `source_line_column`.
struct Slc {
    source: Quote,
    line: usize,
    column: usize,
}

fn format_slc(s: &Slc) -> String {
    format!("`{}` at {}, {}", s.source.text, s.line, s.column)
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    frames: Vec<Frame>,
    /// Frames pushed by each `visit_branch_node_enter`.
    pushed: Vec<u8>,
    /// Statement lists that are not a `begin` of their own (the body of
    /// `(...)`, `#{...}` and a plain `begin ... end`).
    plain: HashSet<R>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    fn line(&self, byte: usize) -> usize {
        self.idx.line_of(byte)
    }

    fn col(&self, byte: usize) -> usize {
        self.idx.line_col(byte).1
    }

    /// Start and end (before the line break) of the line holding `byte`.
    fn line_bounds(&self, byte: usize) -> R {
        let ls = self.idx.line_start(self.idx.line_of(byte));
        (ls, super::util::line_end_of(self.src, ls))
    }

    /// `source_line =~ /\S/` for the line holding `byte`, as a byte offset
    /// into the line (only ASCII whitespace precedes it, so it is also the
    /// character index).
    fn first_non_space(&self, byte: usize) -> usize {
        let (ls, le) = self.line_bounds(byte);
        self.src[ls..le]
            .iter()
            .position(|&b| !super::util::is_space(b))
            .unwrap_or(le - ls)
    }

    fn push(&mut self, f: Frame) {
        self.frames.push(f);
    }

    fn pop(&mut self) {
        self.frames.pop();
    }

    /// The frames Parser has for `node` itself, for the nodes always
    /// visited through `visit`. Nodes that Prism also visits directly (as
    /// typed children) push their own frames in their `visit_*` method.
    fn frames_for(&mut self, node: &Node<'_>) -> Vec<Frame> {
        let r = node_range(node);
        let target = || {
            vec![Frame {
                r,
                kind: Kind::Target,
            }]
        };
        let op = |lhs: R| {
            vec![Frame {
                r,
                kind: Kind::OpAsgn(lhs),
            }]
        };
        match node {
            Node::ProgramNode { .. }
            | Node::StatementsNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::BlockNode { .. }
            | Node::CallNode { .. }
            | Node::ElseNode { .. }
            | Node::EnsureNode { .. }
            | Node::RescueNode { .. }
            | Node::SplatNode { .. }
            | Node::BlockArgumentNode { .. }
            | Node::ConstantPathNode { .. }
            | Node::ParametersNode { .. }
            | Node::ShareableConstantNode { .. }
            | Node::ImplicitNode { .. }
            | Node::SuperNode { .. }
            | Node::ForwardingSuperNode { .. }
            | Node::LocalVariableTargetNode { .. } => vec![],
            Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::DefNode { .. }
            | Node::AndNode { .. }
            | Node::OrNode { .. } => target(),
            Node::LocalVariableOperatorWriteNode { .. } => op(range(
                &node
                    .as_local_variable_operator_write_node()
                    .unwrap()
                    .name_loc(),
            )),
            Node::InstanceVariableOperatorWriteNode { .. } => op(range(
                &node
                    .as_instance_variable_operator_write_node()
                    .unwrap()
                    .name_loc(),
            )),
            Node::ClassVariableOperatorWriteNode { .. } => op(range(
                &node
                    .as_class_variable_operator_write_node()
                    .unwrap()
                    .name_loc(),
            )),
            Node::GlobalVariableOperatorWriteNode { .. } => op(range(
                &node
                    .as_global_variable_operator_write_node()
                    .unwrap()
                    .name_loc(),
            )),
            Node::ConstantOperatorWriteNode { .. } => op(range(
                &node.as_constant_operator_write_node().unwrap().name_loc(),
            )),
            Node::ConstantPathOperatorWriteNode { .. } => op(range(
                &node
                    .as_constant_path_operator_write_node()
                    .unwrap()
                    .target()
                    .location(),
            )),
            Node::CallOperatorWriteNode { .. } => {
                let n = node.as_call_operator_write_node().unwrap();
                op(call_lhs(n.receiver(), n.message_loc(), r))
            }
            Node::IndexOperatorWriteNode { .. } => {
                let n = node.as_index_operator_write_node().unwrap();
                op(index_lhs(n.receiver(), &n.closing_loc(), r))
            }
            Node::MultiWriteNode { .. } => {
                let n = node.as_multi_write_node().unwrap();
                let lhs = mlhs_range(&n).unwrap_or(r);
                vec![Frame {
                    r,
                    kind: Kind::Masgn(lhs),
                }]
            }
            Node::CallTargetNode { .. } => {
                let n = node.as_call_target_node().unwrap();
                vec![send_frame(
                    r,
                    n.name().as_slice(),
                    n.is_safe_navigation(),
                    false,
                    Some(node_range(&n.receiver())),
                )]
            }
            Node::IndexTargetNode { .. } => {
                let n = node.as_index_target_node().unwrap();
                vec![send_frame(
                    r,
                    b"[]=",
                    n.is_safe_navigation(),
                    false,
                    Some(node_range(&n.receiver())),
                )]
            }
            Node::ParenthesesNode { .. } => {
                let n = node.as_parentheses_node().unwrap();
                if let Some(b) = n.body().filter(|b| b.as_statements_node().is_some()) {
                    self.plain.insert(node_range(&b));
                }
                vec![other(r)]
            }
            Node::EmbeddedStatementsNode { .. } => {
                let n = node.as_embedded_statements_node().unwrap();
                if let Some(s) = n.statements() {
                    self.plain.insert(range(&s.location()));
                }
                vec![other(r)]
            }
            Node::BeginNode { .. } => {
                let n = node.as_begin_node().unwrap();
                if n.begin_keyword_loc().is_none() {
                    return vec![];
                }
                if n.rescue_clause().is_none()
                    && n.ensure_clause().is_none()
                    && n.else_clause().is_none()
                    && let Some(s) = n.statements()
                {
                    self.plain.insert(range(&s.location()));
                }
                vec![other(r)]
            }
            Node::LambdaNode { .. } => {
                let n = node.as_lambda_node().unwrap();
                let mut args = Vec::new();
                if let Some(p) = n.parameters()
                    && let Some(bp) = p.as_block_parameters_node()
                {
                    if let Some(ps) = bp.parameters() {
                        for a in ps.requireds().iter().chain(ps.optionals().iter()) {
                            args.push(node_range(&a));
                        }
                        if let Some(a) = ps.rest()
                            && a.as_implicit_rest_node().is_none()
                        {
                            args.push(node_range(&a));
                        }
                        for a in ps.posts().iter().chain(ps.keywords().iter()) {
                            args.push(node_range(&a));
                        }
                        if let Some(a) = ps.keyword_rest() {
                            args.push(node_range(&a));
                        }
                        if let Some(a) = ps.block() {
                            args.push(node_range(&a));
                        }
                    }
                    for a in bp.locals().iter() {
                        args.push(node_range(&a));
                    }
                }
                let info = BlockInfo {
                    r,
                    begin: n.opening_loc().start() as usize,
                    end: range(&n.closing_loc()),
                    selector: n.operator_loc().start() as usize,
                    args,
                };
                self.on_block(&info);
                vec![other(r)]
            }
            _ => vec![other(r)],
        }
    }

    /// `on_block` / `on_numblock` / `on_itblock`, with the block's
    /// ancestors on the frame stack.
    fn on_block(&mut self, b: &BlockInfo) {
        let mut lin = Vec::with_capacity(self.frames.len() + 1);
        lin.push(other(b.r));
        lin.extend(self.frames.iter().rev().copied());
        self.check_block_alignment(b, &lin);
    }

    /// `end_align_target?(current, parent)`.
    fn end_align_target(&self, cur: &Frame, parent: &Frame) -> bool {
        let disqualified =
            self.line(parent.r.0) != self.line(cur.r.0) && !matches!(parent.kind, Kind::Masgn(_));
        disqualified || !block_end_align_target(parent, cur)
    }

    /// `start_for_block_node`.
    fn start_for_block(&self, lin: &[Frame]) -> Start {
        let last = (0..lin.len() - 1)
            .find(|&i| self.end_align_target(&lin[i], &lin[i + 1]))
            .unwrap_or(lin.len() - 1);
        find_lhs(lin, last)
    }

    /// `start_for_line_node`.
    fn start_for_line(&self, lin: &[Frame]) -> Start {
        let start = self.start_for_block(lin);
        let line = self.line(start_range(lin, start).0);
        let from = match start {
            Start::Frame(i) => i + 1,
            Start::Lhs(i) => i,
        };
        match (from..lin.len())
            .rev()
            .find(|&j| self.line(lin[j].r.0) == line)
        {
            Some(j) => find_lhs(lin, j),
            None => start,
        }
    }

    fn check_block_alignment(&mut self, b: &BlockInfo, lin: &[Frame]) {
        let style = self.cfg.style;
        let end = b.end;
        if !super::util::begins_its_line(self.file.source, end.0) {
            return;
        }
        let start = if style == Style::StartOfLine {
            self.start_for_line(lin)
        } else {
            self.start_for_block(lin)
        };
        let start_r = start_range(lin, start);
        if self.col(start_r.0) == self.col(end.0) && style != Style::StartOfBlock {
            return;
        }
        let Some(do_slc) = self.compute_do_source_line_column(b) else {
            return;
        };
        let error_slc = if style == Style::StartOfBlock {
            None
        } else {
            Some(self.loc_to_slc(start_r))
        };
        let alt = if style != Style::Either
            || (self.line(start_r.0) + 1 == do_slc.line && self.col(start_r.0) == do_slc.column)
        {
            String::new()
        } else {
            format!(" or {}", format_slc(&do_slc))
        };
        let current = self.loc_to_slc(end);
        let prefer = error_slc.as_ref().unwrap_or(&do_slc);
        let message = format!(
            "{} is not aligned with {}{}.",
            format_slc(&current),
            format_slc(prefer),
            alt
        );
        let mut quotes = vec![&current.source, &prefer.source];
        if !alt.is_empty() {
            quotes.push(&do_slc.source);
        }
        let message_state = Quote::state_of(quotes, State::FORMATTED_BINARY);
        let corrector =
            super::util::alignment_corrector::corrector(self.src, |c| self.autocorrect(c, b, lin))
                .filter(|c| !c.is_empty());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin: end.0,
            end: end.1,
            correctable: corrector.is_some(),
            corrector,
            ..Offense::default()
        });
    }

    /// `loc_to_source_line_column`: the first line of the range's source.
    fn loc_to_slc(&self, r: R) -> Slc {
        let q = self.file.source.quote(r.0, r.1);
        let first = q.text.split_inclusive('\n').next().unwrap_or("");
        let first = first.strip_suffix('\n').unwrap_or(first);
        let first = first.strip_suffix('\r').unwrap_or(first);
        Slc {
            source: q.part(first),
            line: self.line(r.0) + 1,
            column: self.col(r.0),
        }
    }

    fn compute_do_source_line_column(&self, b: &BlockInfo) -> Option<Slc> {
        let anchor = self.do_line_anchor(b);
        let (ls, le) = self.line_bounds(anchor);
        let indentation = self.first_non_space(anchor);
        let mut permitted = vec![indentation];
        if self.cfg.style == Style::Either {
            permitted.push(self.first_non_space(b.begin));
        }
        if permitted.contains(&self.col(b.end.0)) && self.cfg.style != Style::StartOfLine {
            return None;
        }
        Some(Slc {
            source: self.file.source.quote(ls + indentation, le),
            line: self.line(anchor) + 1,
            column: indentation,
        })
    }

    /// `do_line_anchor_loc`'s start.
    fn do_line_anchor(&self, b: &BlockInfo) -> usize {
        let pos = self.line_bounds(b.begin).0 + self.first_non_space(b.begin);
        // `do_line_begins_inside_argument?` (both tests are pure).
        if b.args.iter().any(|a| a.0 <= pos && pos < a.1) && self.inside_parentheses(b.r.0, pos) {
            b.selector
        } else {
            b.begin
        }
    }

    /// `inside_parentheses?`: more `(`/`[` than `)`/`]` among the tokens
    /// beginning in `from..pos`.
    fn inside_parentheses(&self, from: usize, pos: usize) -> bool {
        let tokens = self.file.tokens();
        let first = tokens.first_index_of(from).unwrap_or(tokens.len());
        let (mut opens, mut closes) = (0usize, 0usize);
        for i in first..tokens.len() {
            let t = tokens.sorted_at(i);
            if t.begin >= pos {
                break;
            }
            if t.left_parens() || t.left_bracket() {
                opens += 1;
            } else if t.right_parens() || t.right_bracket() {
                closes += 1;
            }
        }
        opens > closes
    }

    /// `autocorrect(corrector, node)`.
    fn autocorrect(
        &self,
        c: &mut Corrector,
        b: &BlockInfo,
        lin: &[Frame],
    ) -> Result<(), CorrectorError> {
        let start_of_block = self.cfg.style == Style::StartOfBlock;
        let ancestor = if start_of_block {
            self.start_for_block(lin)
        } else {
            self.start_for_line(lin)
        };
        let anchor_r = start_range(lin, ancestor);
        if self.cfg.tabs
            && let Some(indentation) = self.anchor_indentation(b, anchor_r)
        {
            return self.replace_end_indentation(c, b, indentation);
        }
        // `shift_end_to_start_col`.
        let start_col = if start_of_block {
            self.first_non_space(self.do_line_anchor(b))
        } else {
            self.col(anchor_r.0)
        };
        let (end, end_end) = b.end;
        let end_col = self.col(end);
        if start_col > end_col {
            // `add_space_before`: `insert_before(loc_end, ...)`.
            c.insert_before(end, end_end, vec![b' '; start_col - end_col])
        } else if start_col < end_col {
            // `remove_space_before`; only whitespace precedes `end`, one
            // byte per character.
            c.remove(end - (end_col - start_col), end)
        } else {
            Ok(())
        }
    }

    /// `anchor_indentation`: the leading whitespace of the anchor's line.
    fn anchor_indentation(&self, b: &BlockInfo, anchor_r: R) -> Option<Vec<u8>> {
        let pos = if self.cfg.style == Style::StartOfBlock {
            self.do_line_anchor(b)
        } else if super::util::begins_its_line(self.file.source, anchor_r.0) {
            anchor_r.0
        } else {
            return None;
        };
        let ls = self.line_bounds(pos).0;
        let mut out = vec![];
        self.file
            .source
            .buffer_bytes(ls, ls + self.first_non_space(pos), &mut out);
        Some(out)
    }

    /// `replace_end_indentation`.
    fn replace_end_indentation(
        &self,
        c: &mut Corrector,
        b: &BlockInfo,
        indentation: Vec<u8>,
    ) -> Result<(), CorrectorError> {
        let end = b.end.0;
        let ls = self.line_bounds(end).0;
        if self.src[ls..end] == indentation[..] {
            return Ok(());
        }
        c.replace(ls, end, indentation)
    }
}

/// `block_end_align_target?(parent, child)`.
fn block_end_align_target(parent: &Frame, child: &Frame) -> bool {
    match parent.kind {
        Kind::Target | Kind::OpAsgn(_) | Kind::Masgn(_) => true,
        Kind::Send { asgn: true, .. } => true,
        Kind::Send {
            csend: false,
            shl,
            index,
            recv,
            ..
        } => shl || (recv == Some(child.r) && !index),
        _ => false,
    }
}

/// `find_lhs_node`.
fn find_lhs(lin: &[Frame], i: usize) -> Start {
    match lin[i].kind {
        Kind::OpAsgn(_) | Kind::Masgn(_) => Start::Lhs(i),
        _ => Start::Frame(i),
    }
}

fn start_range(lin: &[Frame], s: Start) -> R {
    match s {
        Start::Frame(i) => lin[i].r,
        Start::Lhs(i) => match lin[i].kind {
            Kind::OpAsgn(l) | Kind::Masgn(l) => l,
            _ => lin[i].r,
        },
    }
}

fn send_frame(r: R, name: &[u8], csend: bool, asgn: bool, recv: Option<R>) -> Frame {
    Frame {
        r,
        kind: Kind::Send {
            csend,
            asgn,
            shl: name == b"<<",
            index: name == b"[]",
            recv,
        },
    }
}

/// The `(send recv :m)` target of `recv.m op= v`.
fn call_lhs(recv: Option<Node<'_>>, message: Option<Location<'_>>, whole: R) -> R {
    let start = recv
        .as_ref()
        .map_or(whole.0, |r| r.location().start() as usize);
    let end = message.map_or(whole.0, |m| m.end() as usize);
    (start, end)
}

/// The `(send recv :[] ...)` target of `recv[i] op= v`.
fn index_lhs(recv: Option<Node<'_>>, closing: &Location<'_>, whole: R) -> R {
    let start = recv
        .as_ref()
        .map_or(whole.0, |r| r.location().start() as usize);
    (start, closing.end() as usize)
}

/// The `mlhs` of a `masgn`: its parentheses, or its first to last target.
fn mlhs_range(n: &MultiWriteNode<'_>) -> Option<R> {
    if let (Some(l), Some(r)) = (n.lparen_loc(), n.rparen_loc()) {
        return Some((l.start() as usize, r.end() as usize));
    }
    let mut targets: Vec<R> = n.lefts().iter().map(|t| node_range(&t)).collect();
    if let Some(rest) = n.rest()
        && rest.as_implicit_rest_node().is_none()
    {
        targets.push(node_range(&rest));
    }
    targets.extend(n.rights().iter().map(|t| node_range(&t)));
    Some((targets.first()?.0, targets.last()?.1))
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let frames = self.frames_for(&node);
        self.pushed.push(frames.len() as u8);
        self.frames.extend(frames);
    }

    fn visit_branch_node_leave(&mut self) {
        let n = self.pushed.pop().unwrap_or(0) as usize;
        self.frames.truncate(self.frames.len() - n);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let r = range(&node.location());
        let send_r = super::util::send_range(node);
        let send = send_frame(
            send_r,
            node.name().as_slice(),
            node.is_safe_navigation(),
            node.is_attribute_write(),
            node.receiver().map(|n| node_range(&n)),
        );
        let Some(block) = super::util::literal_block(node) else {
            self.push(Frame { r, ..send });
            ruby_prism::visit_call_node(self, node);
            self.pop();
            return;
        };
        let info = BlockInfo {
            r,
            begin: block.opening_loc().start() as usize,
            end: range(&block.closing_loc()),
            selector: node.message_loc().map_or(send_r.0, |m| m.start() as usize),
            args: node
                .arguments()
                .map(|a| a.arguments().iter().map(|n| node_range(&n)).collect())
                .unwrap_or_default(),
        };
        self.on_block(&info);
        self.push(other(r));
        self.push(send);
        if let Some(recv) = node.receiver() {
            self.visit(&recv);
        }
        if let Some(args) = node.arguments() {
            self.visit_arguments_node(&args);
        }
        self.pop();
        self.visit(&block.as_node());
        self.pop();
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let r = range(&node.location());
        let Some(block) = node.block().and_then(|b| b.as_block_node()) else {
            self.push(other(r));
            ruby_prism::visit_super_node(self, node);
            self.pop();
            return;
        };
        let kw = node.keyword_loc();
        let mut super_end = kw.end() as usize;
        if let Some(a) = node.arguments() {
            super_end = super_end.max(a.location().end() as usize);
        }
        if let Some(p) = node.rparen_loc() {
            super_end = super_end.max(p.end() as usize);
        }
        let info = BlockInfo {
            r,
            begin: block.opening_loc().start() as usize,
            end: range(&block.closing_loc()),
            selector: kw.start() as usize,
            args: node
                .arguments()
                .map(|a| a.arguments().iter().map(|n| node_range(&n)).collect())
                .unwrap_or_default(),
        };
        self.on_block(&info);
        self.push(other(r));
        self.push(other((kw.start() as usize, super_end)));
        if let Some(args) = node.arguments() {
            self.visit_arguments_node(&args);
        }
        self.pop();
        self.visit(&block.as_node());
        self.pop();
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        let Some(block) = node.block() else {
            return;
        };
        let r = range(&node.location());
        let info = BlockInfo {
            r,
            begin: block.opening_loc().start() as usize,
            end: range(&block.closing_loc()),
            selector: node.keyword_loc().start() as usize,
            args: vec![],
        };
        self.on_block(&info);
        self.push(other(r));
        self.visit_block_node(&block);
        self.pop();
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // `match_with_lvasgn`: the regexp and the value are its children.
        ruby_prism::visit_call_node(self, &node.call());
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let r = range(&node.location());
        let wrap = node.body().iter().nth(1).is_some() && !self.plain.contains(&r);
        if wrap {
            self.push(other(r));
        }
        ruby_prism::visit_statements_node(self, node);
        if wrap {
            self.pop();
        }
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        let stmts = node.statements();
        let rescue = node.rescue_clause();
        let ensure = node.ensure_clause();
        let body_start = stmts
            .as_ref()
            .map(|s| s.location().start() as usize)
            .or_else(|| rescue.as_ref().map(|r| r.keyword_loc().start() as usize));
        if let Some(e) = &ensure {
            let kw = e.ensure_keyword_loc();
            let end = e
                .statements()
                .map_or(kw.end() as usize, |s| s.location().end() as usize);
            self.push(other((body_start.unwrap_or(kw.start() as usize), end)));
        }
        if let Some(rc) = &rescue {
            let end = node
                .else_clause()
                .map_or(rc.location().end() as usize, |e| {
                    e.location().end() as usize
                });
            self.push(other((
                body_start.unwrap_or(rc.location().start() as usize),
                end,
            )));
        }
        if let Some(s) = &stmts {
            self.visit_statements_node(s);
        }
        if let Some(rc) = &rescue {
            self.visit_rescue_node(rc);
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if rescue.is_some() {
            self.pop();
        }
        if let Some(e) = &ensure {
            self.visit_ensure_node(e);
            self.pop();
        }
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        // A `resbody`; the next clause is its sibling.
        let kw = node.keyword_loc();
        let mut end = kw.end() as usize;
        for e in node.exceptions().iter() {
            end = end.max(e.location().end() as usize);
        }
        if let Some(r) = node.reference() {
            end = end.max(r.location().end() as usize);
        }
        if let Some(s) = node.statements() {
            end = end.max(s.location().end() as usize);
        }
        self.push(other((kw.start() as usize, end)));
        let exceptions: Vec<Node<'pr>> = node.exceptions().iter().collect();
        if let (Some(f), Some(l)) = (exceptions.first(), exceptions.last()) {
            self.push(other((node_range(f).0, node_range(l).1)));
            for e in &exceptions {
                self.visit(e);
            }
            self.pop();
        }
        if let Some(r) = node.reference() {
            self.visit(&r);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        self.pop();
        if let Some(next) = node.subsequent() {
            self.visit_rescue_node(&next);
        }
    }

    fn visit_rescue_modifier_node(&mut self, node: &RescueModifierNode<'pr>) {
        self.visit(&node.expression());
        let value = node.rescue_expression();
        self.push(other((
            node.keyword_loc().start() as usize,
            value.location().end() as usize,
        )));
        self.visit(&value);
        self.pop();
    }

    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        let mlhs = mlhs_range(node);
        if let Some(m) = mlhs {
            self.push(other(m));
        }
        for t in node.lefts().iter() {
            self.visit(&t);
        }
        if let Some(t) = node.rest() {
            self.visit(&t);
        }
        for t in node.rights().iter() {
            self.visit(&t);
        }
        if mlhs.is_some() {
            self.pop();
        }
        self.visit(&node.value());
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        let lhs = call_lhs(node.receiver(), node.message_loc(), range(&node.location()));
        self.call_write(
            lhs,
            node.read_name().as_slice(),
            node.is_safe_navigation(),
            node.receiver(),
            node.value(),
        );
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        let lhs = call_lhs(node.receiver(), node.message_loc(), range(&node.location()));
        self.call_write(
            lhs,
            node.read_name().as_slice(),
            node.is_safe_navigation(),
            node.receiver(),
            node.value(),
        );
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        let lhs = call_lhs(node.receiver(), node.message_loc(), range(&node.location()));
        self.call_write(
            lhs,
            node.read_name().as_slice(),
            node.is_safe_navigation(),
            node.receiver(),
            node.value(),
        );
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        let lhs = index_lhs(
            node.receiver(),
            &node.closing_loc(),
            range(&node.location()),
        );
        self.index_write(
            lhs,
            node.is_safe_navigation(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.value(),
        );
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        let lhs = index_lhs(
            node.receiver(),
            &node.closing_loc(),
            range(&node.location()),
        );
        self.index_write(
            lhs,
            node.is_safe_navigation(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.value(),
        );
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        let lhs = index_lhs(
            node.receiver(),
            &node.closing_loc(),
            range(&node.location()),
        );
        self.index_write(
            lhs,
            node.is_safe_navigation(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.value(),
        );
    }

    fn visit_splat_node(&mut self, node: &SplatNode<'pr>) {
        self.push(Frame {
            r: range(&node.location()),
            kind: Kind::Target,
        });
        ruby_prism::visit_splat_node(self, node);
        self.pop();
    }

    fn visit_block_argument_node(&mut self, node: &BlockArgumentNode<'pr>) {
        self.push(other(range(&node.location())));
        ruby_prism::visit_block_argument_node(self, node);
        self.pop();
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        self.push(other(range(&node.location())));
        ruby_prism::visit_constant_path_node(self, node);
        self.pop();
    }
}

impl<'pr> Walker<'_, '_> {
    /// `recv.m op= value`: the target send holds the receiver.
    fn call_write(
        &mut self,
        lhs: R,
        name: &[u8],
        csend: bool,
        recv: Option<Node<'pr>>,
        value: Node<'pr>,
    ) {
        self.push(send_frame(
            lhs,
            name,
            csend,
            false,
            recv.as_ref().map(node_range),
        ));
        if let Some(r) = recv {
            self.visit(&r);
        }
        self.pop();
        self.visit(&value);
    }

    /// `recv[args] op= value`: the target `[]` send holds the receiver and
    /// the index arguments.
    fn index_write(
        &mut self,
        lhs: R,
        csend: bool,
        recv: Option<Node<'pr>>,
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        block: Option<BlockArgumentNode<'pr>>,
        value: Node<'pr>,
    ) {
        self.push(send_frame(
            lhs,
            b"[]",
            csend,
            false,
            recv.as_ref().map(node_range),
        ));
        if let Some(r) = recv {
            self.visit(&r);
        }
        if let Some(a) = args {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = block {
            self.visit_block_argument_node(&b);
        }
        self.pop();
        self.visit(&value);
    }
}

#[cfg(test)]
mod tests;
