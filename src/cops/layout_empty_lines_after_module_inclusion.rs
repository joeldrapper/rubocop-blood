//! `Layout/EmptyLinesAfterModuleInclusion`: an empty line after a module
//! inclusion (`include`, `extend`, `prepend`) or a group of them.
//!
//! A port of upstream's cop (rubocop 1.92.3), quirks included:
//!
//! * `on_send` only (no `on_csend`): a receiverless call with Parser
//!   arguments (a `&blk` counts), whose Parser parent is not a `send`, a
//!   block or an `array`.
//! * The call's last line runs on to the end of the latest heredoc that
//!   opens on that line, anywhere in the file (`last_line_with_heredocs`).
//! * The next line of `processed_source.lines` (cut at a data `__END__`) is
//!   blank or missing, or is an enable directive followed by one: no offense.
//! * Otherwise the Parser `right_sibling` decides (none under an `if`,
//!   `rescue`, `ensure`, `and` or `or`): an offense unless it is missing or
//!   an inclusion `send`, looking through a modifier `if`/`unless`/`while`/
//!   `until`. [`Walker::role`] rebuilds the Parser parent and its next child
//!   from Prism (a superclass's sibling is the class body). Shapes that
//!   raise upstream are reproduced as errors: a lone top-level statement
//!   (`nil.type?`), and a call followed by a name (`Symbol#send_type?`): the
//!   receiver of a `csend` or `defs`, the scope of a `const` or `casgn`.
//! * The correction inserts `"\n"` after the last line, or after the enable
//!   directive comment on the line after it.

use super::nodes::{Id, NodeIndex};
use crate::corrector::Corrector;
use crate::directives::{Comment, DirectiveComment};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, StatementsNode, Visit};
use std::borrow::Cow;
use std::collections::HashMap;

use super::util::{column, has_parser_args, line_end_of, line0, literal_block, send_range};

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAfterModuleInclusion),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus (27 offenses), 5 default repos (255), an `Enabled: true` variant and 41 edge-case files (83; CRLF, BOM, heredocs, directives, odd Parser parents, upstream's `NoMethodError`s)",
};

pub const COP_NAME: &str = "Layout/EmptyLinesAfterModuleInclusion";

const MSG: &str = "Add an empty line after module inclusion.";

/// `MODULE_INCLUSION_METHODS`.
const METHODS: [&[u8]; 3] = [b"include", b"extend", b"prepend"];

pub struct EmptyLinesAfterModuleInclusion;

struct Cfg;

impl super::NativeCop for EmptyLinesAfterModuleInclusion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw;
        // A file without these words has no candidate.
        if !METHODS
            .iter()
            .any(|m| src.windows(m.len()).any(|w| w == *m))
        {
            return Vec::new();
        }
        let mut walker = Walker {
            file,
            src: file.source,
            heredocs: None,
            comments: None,
            offenses: Vec::new(),
        };
        let nodes = file.nodes();
        for (id, call) in nodes.calls() {
            walker.on_send(nodes, id, &call);
        }
        walker.offenses
    }
}

/// An ancestor of the node being visited, as the old walk's stack held
/// them: `StatementsNode` and `ArgumentsNode` were pushed by their own
/// `visit_*` (the generated visitor often calls those directly), and when
/// `visit` entered them too, a `Transparent` frame was pushed under them;
/// any other node was pushed when entered through `visit` ([`frames`]).
enum Frame<'pr> {
    Node(Node<'pr>),
    /// A `StatementsNode`.
    Stmts(Node<'pr>),
    /// An `ArgumentsNode`.
    Args(Node<'pr>),
    Transparent,
}

/// The Parser `right_sibling` of the call, as `require_empty_line?` sees it.
enum Next<'pr> {
    /// No sibling (or `next_line_node` returned early): no offense.
    Nil,
    /// A node: an offense unless it is an inclusion `send`.
    Node(Node<'pr>),
    /// A Parser node that cannot be a `send` (a `begin`, `when`, pattern,
    /// `block_pass`, ...): an offense.
    NonSend,
    /// The method name of a `csend` whose receiver is the call: upstream
    /// raises `NoMethodError` (`Symbol#send_type?`).
    Symbol,
}

/// Where the call sits in its Parser parent.
enum Role<'pr> {
    /// The Parser parent is `nil` (the program's lone statement): upstream
    /// raises on `node.parent.type?` once it gets that far.
    ParentNil,
    Sibling(Next<'pr>),
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a SourceFile,
    /// `heredoc_end_lines`, 0-based, built on first use.
    heredocs: Option<HashMap<usize, usize>>,
    /// `processed_source.comments`, built on first use.
    comments: Option<Vec<Comment>>,
    offenses: Vec<Offense>,
}

/// Whether `a` and `b` are the same node (same range; the wrappers sharing
/// a range are never compared).
fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start() && la.end() == lb.end()
}

/// The Parser node a body (`StatementsNode`) becomes, as a sibling: none,
/// the lone statement, or a `begin`.
fn body_next<'pr>(stmts: Option<StatementsNode<'pr>>) -> Next<'pr> {
    let Some(stmts) = stmts else {
        return Next::Nil;
    };
    let body = stmts.body();
    match body.len() {
        0 => Next::Nil,
        1 => body.iter().next().map_or(Next::Nil, Next::Node),
        _ => Next::NonSend,
    }
}

/// The Parser body of a `class`/`sclass` as a sibling: a Prism
/// `BeginNode` body (with `rescue`/`ensure`) is a Parser `rescue`/`ensure`.
fn class_body_next(body: Option<Node<'_>>) -> Next<'_> {
    match body {
        None => Next::Nil,
        Some(Node::StatementsNode { .. }) => body_next(body.and_then(|b| b.as_statements_node())),
        Some(_) => Next::NonSend,
    }
}

/// The child after `node` in a Parser node whose children are `items`
/// followed by `tail` (a `block_pass`, say).
fn next_in<'pr>(
    items: impl Iterator<Item = Node<'pr>>,
    node: &Node<'pr>,
    tail: Next<'pr>,
) -> Next<'pr> {
    let mut items = items.skip_while(|n| !same(n, node));
    if items.next().is_none() {
        return Next::Nil;
    }
    items.next().map_or(tail, Next::Node)
}

/// A Parser `block_pass` after the arguments.
fn block_pass_tail<'pr>(block: Option<Node<'pr>>) -> Next<'pr> {
    match block {
        Some(b) if b.as_block_argument_node().is_some() => Next::NonSend,
        _ => Next::Nil,
    }
}

impl<'pr> Walker<'_, '_> {
    /// `on_send`.
    fn on_send(&mut self, nodes: &NodeIndex<'pr>, id: Id, call: &CallNode<'pr>) {
        if call.receiver().is_some()
            || call.is_safe_navigation()
            || !METHODS.contains(&call.name().as_slice())
            || !has_parser_args(call)
        {
            return;
        }
        // `node.parent&.type?(:send, :any_block, :array)`: a literal block
        // makes the call the `send` of a Parser `block`.
        if literal_block(call).is_some() {
            return;
        }
        let node = call.as_node();
        let Some(role) = self.role(nodes, id, &node) else {
            return;
        };

        let (begin, end) = send_range(call);
        let last = self.last_line_with_heredocs(line0(self.src, end));
        if self.next_line_empty_or_enable_directive_comment(last) {
            return;
        }
        // `next_line_node(node)` and `require_empty_line?`.
        let next = match role {
            Role::ParentNil => return self.error(begin, "undefined method `type?' for nil"),
            Role::Sibling(next) => next,
        };
        let offense = match next {
            Next::Nil => false,
            Next::NonSend => true,
            Next::Node(n) => !allowed_method(&n),
            Next::Symbol => {
                return self.error(
                    begin,
                    "undefined method `send_type?' for an instance of Symbol",
                );
            }
        };
        if !offense {
            return;
        }
        let corrector = self.autocorrect(last);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector,
            ..Default::default()
        });
    }

    /// The call's Parser parent and right sibling, rebuilt from the Prism
    /// ancestors (the call is the top frame). `None` when upstream returns
    /// before looking (`send`, `any_block` or `array` parent).
    fn role(&self, nodes: &NodeIndex<'pr>, id: Id, node: &Node<'pr>) -> Option<Role<'pr>> {
        // The stack below the call's own frame (there when it was entered).
        let mut frames = frames(nodes, id)
            .skip(usize::from(!nodes.entered(id)))
            .filter(|f| !matches!(f, Frame::Transparent));
        let parent = &frames.next()?;
        let grand = frames.next();
        let grand = grand.as_ref();
        Some(Role::Sibling(match parent {
            Frame::Stmts(s) => {
                let body = s.as_statements_node()?.body();
                if body.len() >= 2 {
                    // A Parser `begin`/`kwbegin`: the next statement.
                    next_in(body.iter(), node, Next::Nil)
                } else {
                    match grand {
                        Some(Frame::Node(Node::ProgramNode { .. })) => {
                            return Some(Role::ParentNil);
                        }
                        Some(Frame::Node(Node::BlockNode { .. } | Node::LambdaNode { .. })) => {
                            return None;
                        }
                        // The body is its parent's last child, or the
                        // parent is an `if`, `rescue` or `ensure`.
                        _ => Next::Nil,
                    }
                }
            }
            Frame::Args(a) => match grand {
                Some(Frame::Node(Node::CallNode { .. })) => {
                    let Some(Frame::Node(g)) = grand else {
                        return None;
                    };
                    let g = g.as_call_node()?;
                    if !g.is_safe_navigation() {
                        return None;
                    }
                    next_in(
                        a.as_arguments_node()?.arguments().iter(),
                        node,
                        block_pass_tail(g.block()),
                    )
                }
                Some(Frame::Node(Node::SuperNode { .. })) => {
                    let Some(Frame::Node(g)) = grand else {
                        return None;
                    };
                    let tail = block_pass_tail(g.as_super_node()?.block());
                    next_in(a.as_arguments_node()?.arguments().iter(), node, tail)
                }
                Some(Frame::Node(
                    Node::YieldNode { .. }
                    | Node::ReturnNode { .. }
                    | Node::NextNode { .. }
                    | Node::BreakNode { .. },
                )) => next_in(a.as_arguments_node()?.arguments().iter(), node, Next::Nil),
                _ => return None,
            },
            // `def (expr).name`: Parser drops the parentheses, so the call
            // is the `defs` receiver, whose sibling is the method name.
            Frame::Node(parens @ Node::ParenthesesNode { .. })
                if def_receiver(grand).is_some_and(|r| same(&r, parens)) =>
            {
                Next::Symbol
            }
            Frame::Node(p) => self.direct_child_next(p, node)?,
            Frame::Transparent => return None,
        }))
    }

    /// The right sibling of `node`, a direct child of the Prism node `p`.
    fn direct_child_next(&self, p: &Node<'pr>, node: &Node<'pr>) -> Option<Next<'pr>> {
        let is = |n: Option<Node<'pr>>| n.is_some_and(|n| same(&n, node));
        Some(match p {
            // The receiver of a `send` (no further look) or of a `csend`,
            // whose next child is the method name.
            Node::CallNode { .. } => {
                if !p.as_call_node()?.is_safe_navigation() {
                    return None;
                }
                Next::Symbol
            }
            Node::CallOperatorWriteNode { .. } => {
                let w = p.as_call_operator_write_node()?;
                receiver_next(is(w.receiver()), w.is_safe_navigation())?
            }
            Node::CallOrWriteNode { .. } => {
                let w = p.as_call_or_write_node()?;
                receiver_next(is(w.receiver()), w.is_safe_navigation())?
            }
            Node::CallAndWriteNode { .. } => {
                let w = p.as_call_and_write_node()?;
                receiver_next(is(w.receiver()), w.is_safe_navigation())?
            }
            Node::CallTargetNode { .. } => {
                let w = p.as_call_target_node()?;
                receiver_next(true, w.is_safe_navigation())?
            }
            // `(pair key value)`.
            Node::AssocNode { .. } => {
                let a = p.as_assoc_node()?;
                if is(Some(a.key())) {
                    Next::Node(a.value())
                } else {
                    Next::Nil
                }
            }
            // `(while cond body)`, `(until cond body)`.
            Node::WhileNode { .. } => {
                let w = p.as_while_node()?;
                if !is(Some(w.predicate())) {
                    return Some(Next::Nil);
                }
                body_next(w.statements())
            }
            Node::UntilNode { .. } => {
                let w = p.as_until_node()?;
                if !is(Some(w.predicate())) {
                    return Some(Next::Nil);
                }
                body_next(w.statements())
            }
            // `(for var iter body)`.
            Node::ForNode { .. } => {
                let f = p.as_for_node()?;
                if !is(Some(f.collection())) {
                    return Some(Next::Nil);
                }
                body_next(f.statements())
            }
            // `(case subject when...)`: the subject's sibling is a `when`.
            Node::CaseNode { .. } => {
                if !is(p.as_case_node()?.predicate()) {
                    return Some(Next::Nil);
                }
                Next::NonSend
            }
            Node::CaseMatchNode { .. } => {
                if !is(p.as_case_match_node()?.predicate()) {
                    return Some(Next::Nil);
                }
                Next::NonSend
            }
            // `(when cond... body)`.
            Node::WhenNode { .. } => {
                let w = p.as_when_node()?;
                next_in(w.conditions().iter(), node, body_next(w.statements()))
            }
            // `(irange left right)`, `(iflipflop left right)`.
            Node::RangeNode { .. } => {
                let r = p.as_range_node()?;
                if !is(r.left()) {
                    return Some(Next::Nil);
                }
                r.right().map_or(Next::Nil, Next::Node)
            }
            Node::FlipFlopNode { .. } => {
                let r = p.as_flip_flop_node()?;
                if !is(r.left()) {
                    return Some(Next::Nil);
                }
                r.right().map_or(Next::Nil, Next::Node)
            }
            // `(match_pattern value pattern)`, `(match_pattern_p ...)`.
            Node::MatchRequiredNode { .. } => {
                if !is(Some(p.as_match_required_node()?.value())) {
                    return Some(Next::Nil);
                }
                Next::NonSend
            }
            Node::MatchPredicateNode { .. } => {
                if !is(Some(p.as_match_predicate_node()?.value())) {
                    return Some(Next::Nil);
                }
                Next::NonSend
            }
            // `(class name superclass body)`, `(sclass expr body)`: the
            // superclass's (expression's) sibling is the Parser body.
            Node::ClassNode { .. } => {
                let c = p.as_class_node()?;
                if !is(c.superclass()) {
                    return Some(Next::Nil);
                }
                class_body_next(c.body())
            }
            Node::SingletonClassNode { .. } => {
                let s = p.as_singleton_class_node()?;
                if !is(Some(s.expression())) {
                    return Some(Next::Nil);
                }
                class_body_next(s.body())
            }
            // `(const scope :name)`, `(casgn scope :name ...)`,
            // `(defs recv :name ...)`: the sibling is the name, a Symbol.
            Node::ConstantPathNode { .. } => {
                if !is(p.as_constant_path_node()?.parent()) {
                    return Some(Next::Nil);
                }
                Next::Symbol
            }
            Node::ConstantPathTargetNode { .. } => {
                if !is(p.as_constant_path_target_node()?.parent()) {
                    return Some(Next::Nil);
                }
                Next::Symbol
            }
            // `X::Y = ...`, `X::Y ||= ...` etc.: the Prism visitor walks
            // the `ConstantPathNode` target without a frame, so the call is
            // its scope (`(casgn scope :name ...)`) or the assigned value.
            Node::ConstantPathWriteNode { .. } => {
                const_target_next(is(p.as_constant_path_write_node()?.target().parent()))
            }
            Node::ConstantPathOperatorWriteNode { .. } => const_target_next(is(p
                .as_constant_path_operator_write_node()?
                .target()
                .parent())),
            Node::ConstantPathOrWriteNode { .. } => {
                const_target_next(is(p.as_constant_path_or_write_node()?.target().parent()))
            }
            Node::ConstantPathAndWriteNode { .. } => {
                const_target_next(is(p.as_constant_path_and_write_node()?.target().parent()))
            }
            Node::DefNode { .. } => {
                if !is(p.as_def_node()?.receiver()) {
                    return Some(Next::Nil);
                }
                Next::Symbol
            }
            // An array element, or an `if`/`and`/`or`/`rescue` child, or
            // the last child of everything else.
            _ => Next::Nil,
        })
    }

    /// `last_line_with_heredocs`, 0-based.
    fn last_line_with_heredocs(&mut self, last: usize) -> usize {
        let heredocs = self.heredocs.get_or_insert_with(|| {
            let mut v = HeredocLines {
                src: self.src,
                lines: HashMap::new(),
            };
            if self.file.source.raw.windows(2).any(|w| w == b"<<") {
                v.visit(&self.file.parse.node());
            }
            v.lines
        });
        heredocs.get(&last).map_or(last, |&e| e.max(last))
    }

    /// `next_line_empty_or_enable_directive_comment?(line)`; `last` is the
    /// 0-based last line, so `last + 1` is the next line.
    fn next_line_empty_or_enable_directive_comment(&mut self, last: usize) -> bool {
        self.line_empty(last + 1)
            || (self.enable_directive_comment(last + 1).is_some() && self.line_empty(last + 2))
    }

    /// `enable_directive_comment?` for the 0-based `line`: the comment
    /// starting there when it is an enable directive.
    fn enable_directive_comment(&mut self, line: usize) -> Option<Comment> {
        let src = self.src;
        let comments = self
            .comments
            .get_or_insert_with(|| crate::directives::comments(self.file.parse));
        let idx = src.line_index();
        let i = comments.partition_point(|c| idx.line_of(c.begin) < line);
        let c = *comments.get(i).filter(|c| idx.line_of(c.begin) == line)?;
        let text = src.text(c.begin, c.end).into_owned().into_bytes();
        DirectiveComment::new(Some(c), text, line as i64 + 1)
            .enabled()
            .then_some(c)
    }

    /// `line_empty?`: `processed_source[line]` (the 0-based `line`) is
    /// missing or blank.
    fn line_empty(&self, line: usize) -> bool {
        self.line(line).is_none_or(|l| blank(&l))
    }

    /// `processed_source[ix]`: `Buffer#source_lines`, cut at the first
    /// `__END__` line after the last token's line.
    fn line(&self, ix: usize) -> Option<Cow<'_, [u8]>> {
        if ix >= self.src.line_count() {
            return None;
        }
        let line = self.src.line_bytes(ix);
        if line.as_ref() == b"__END__" {
            let tokens = self.file.tokens();
            if let Some(last) = tokens.as_slice().last()
                && ix >= tokens.line(last)
            {
                return None;
            }
        }
        Some(line)
    }

    /// `autocorrect`: `insert_after` the last line's range, or the enable
    /// directive comment on the next line.
    fn autocorrect(&mut self, last: usize) -> Option<Corrector> {
        let raw = &self.src.raw;
        let at = match self.enable_directive_comment(last + 1) {
            Some(c) => c.end,
            None => line_end_of(raw, self.src.line_index().line_start(last)),
        };
        let mut corrector = Corrector::new(raw.len());
        corrector.insert_after(at, at, "\n").ok()?;
        Some(corrector)
    }

    /// An upstream `NoMethodError` raised in `on_send` for the call at
    /// `begin`.
    fn error(&self, begin: usize, message: &str) {
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line0(self.src, begin) as u64 + 1),
            column: Some(column(self.src, begin) as u64),
            class: "NoMethodError".into(),
            message: message.into(),
        });
    }
}

/// The next child of a Parser `send`/`csend` holding the call as receiver
/// (`op_asgn`/`or_asgn`/`and_asgn` targets, `mlhs` setters): `None` for a
/// `send` (upstream returns early), the method name for a `csend`, `Nil`
/// when the call is the assigned value.
fn receiver_next<'pr>(is_receiver: bool, safe_nav: bool) -> Option<Next<'pr>> {
    match (is_receiver, safe_nav) {
        (false, _) => Some(Next::Nil),
        (true, false) => None,
        (true, true) => Some(Next::Symbol),
    }
}

/// The receiver of a `def` frame (`def recv.name`).
fn def_receiver<'pr>(frame: Option<&Frame<'pr>>) -> Option<Node<'pr>> {
    match frame? {
        Frame::Node(d) => d.as_def_node()?.receiver(),
        _ => None,
    }
}

/// The sibling of a call in a constant-path assignment: the constant's
/// name (a Symbol) when the call is its scope, else none (the value).
fn const_target_next<'pr>(is_scope: bool) -> Next<'pr> {
    if is_scope { Next::Symbol } else { Next::Nil }
}

/// `allowed_method?`: looking through a modifier `if`/`unless`/`while`/
/// `until` (its body), a Parser `send` of an inclusion method.
fn allowed_method(node: &Node<'_>) -> bool {
    let body = match node {
        Node::IfNode { .. } => node.as_if_node().and_then(|n| {
            (n.if_keyword_loc().is_some() && n.end_keyword_loc().is_none())
                .then(|| n.statements())
                .flatten()
        }),
        Node::UnlessNode { .. } => node.as_unless_node().and_then(|n| {
            n.end_keyword_loc()
                .is_none()
                .then(|| n.statements())
                .flatten()
        }),
        Node::WhileNode { .. } => node.as_while_node().and_then(|n| {
            n.end_keyword_loc()
                .is_none()
                .then(|| n.statements())
                .flatten()
        }),
        Node::UntilNode { .. } => node.as_until_node().and_then(|n| {
            n.end_keyword_loc()
                .is_none()
                .then(|| n.statements())
                .flatten()
        }),
        _ => None,
    };
    let call = match body {
        Some(stmts) => match body_next(Some(stmts)) {
            Next::Node(n) => n.as_call_node(),
            _ => return false,
        },
        None => node.as_call_node(),
    };
    // `node.send_type?`: no `&.`, no literal block.
    call.is_some_and(|c| {
        !c.is_safe_navigation()
            && literal_block(&c).is_none()
            && METHODS.contains(&c.name().as_slice())
    })
}

/// `blank?`: only ASCII whitespace and NUL (`lstrip.empty?`).
fn blank(line: &[u8]) -> bool {
    line.iter()
        .all(|b| matches!(b, b'\0' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' '))
}

/// The old walk's stack frames for the ancestors of node `id`, innermost
/// first.
fn frames<'a, 'pr>(nodes: &'a NodeIndex<'pr>, id: Id) -> impl Iterator<Item = Frame<'pr>> + 'a {
    nodes.ancestors(id).flat_map(move |a| {
        let n = nodes.node(a);
        let entered = nodes.entered(a);
        let (own, under) = match n {
            Node::StatementsNode { .. } => (Some(Frame::Stmts(dup(n))), entered),
            Node::ArgumentsNode { .. } => (Some(Frame::Args(dup(n))), entered),
            _ => (entered.then(|| Frame::Node(dup(n))), false),
        };
        own.into_iter().chain(under.then_some(Frame::Transparent))
    })
}

/// A copy of a Prism node handle (Prism nodes are pointers into the parse
/// result without `Drop`, but not `Clone`).
fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the parse
    // result's lifetime and has no `Drop`; a bitwise copy is another handle.
    unsafe { std::ptr::read(n) }
}

/// `heredoc_end_lines`: for each line a heredoc opens on (0-based), the
/// last line of the heredocs opening there.
struct HeredocLines<'a> {
    src: &'a SourceFile,
    lines: HashMap<usize, usize>,
}

impl HeredocLines<'_> {
    fn add(
        &mut self,
        opening: Option<ruby_prism::Location<'_>>,
        closing: Option<ruby_prism::Location<'_>>,
    ) {
        let (Some(o), Some(c)) = (opening, closing) else {
            return;
        };
        if !o.as_slice().starts_with(b"<<") {
            return;
        }
        let first = line0(self.src, o.start() as usize);
        let end = line0(self.src, c.start() as usize);
        let e = self.lines.entry(first).or_insert(end);
        *e = (*e).max(end);
    }
}

impl<'pr> Visit<'pr> for HeredocLines<'_> {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.add(node.opening_loc(), node.closing_loc());
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.add(Some(node.opening_loc()), Some(node.closing_loc()));
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.add(node.opening_loc(), node.closing_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.add(Some(node.opening_loc()), Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}
