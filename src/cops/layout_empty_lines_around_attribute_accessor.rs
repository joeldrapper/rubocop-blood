//! `Layout/EmptyLinesAroundAttributeAccessor`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send` that is an
//! `attribute_accessor?` (`attr_reader`/`attr_writer`/`attr_accessor`/`attr`
//! with no receiver and at least one Parser argument, anywhere in the file):
//!
//! * no offense when `processed_source[last_line]` (the line after the
//!   send's last line) is `nil` or `blank?`, or when that line holds a
//!   `# rubocop:enable` / `enable-next` comment (`comment_at_line`: the last
//!   comment starting on it) and the line after it is `nil` or `blank?`.
//!   `processed_source.lines` stops at the `__END__` data marker (Prism's
//!   `data_loc`; upstream finds it from the last token's line, which is the
//!   same line for any `__END__` a cop can reach here);
//! * `next_line_node`: `node.parent.if_type?` (a `NoMethodError` when the
//!   send is the Parser root, reproduced with `FileContext::cop_error`), and
//!   no offense when the parent is an `if` (ternary, modifier, `elsif`,
//!   `unless`); otherwise `node.right_sibling`, the next of the Parser
//!   parent's `children` (a node, `nil` or a symbol/integer);
//! * `require_empty_line?`: no offense unless the sibling is a node starting
//!   on a later line than the send ends, or when it is an `alias` (with
//!   `AllowAliasSyntax`), or a `send` (not `csend`, not a `block`) that is
//!   an attribute accessor or whose method is in `AllowedMethods`. A block's
//!   send has the block's `args` as its sibling: without parameters that
//!   node has no expression, and `first_line` raises `NoMethodError`
//!   (reproduced too).
//!
//! The sibling needs Parser's child order, so the walk rebuilds each
//! node's Parser `children` (`Kid`): a body of several statements is a
//! `begin`, one statement is itself, none is `nil`; a call with a literal
//! block is a `block` of (send, args, body); ArgumentsNode is spliced into
//! its call; `rescue`/`ensure`/`resbody` are rebuilt from BeginNode,
//! `a rescue b` is (rescue a (resbody nil nil b)); index writes and
//! targets hold a rebuilt `send`; a guard is an `if_guard`. Other Prism
//! nodes keep their children with no sibling (upstream's sibling there is a
//! name, `nil`, or nothing).
//!
//! Autocorrect: `insert_after(range_by_whole_lines(send), "\n")`, or after
//! the enable comment on the next line.

use super::mixins::allowed_methods::AllowedMethods;
use super::util::{column, has_parser_args, literal_block, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::directives::{Comment, DirectiveComment, comments};
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, CallNode, Node, Visit};
use std::collections::HashMap;

pub const COP_NAME: &str = "Layout/EmptyLinesAroundAttributeAccessor";

const MSG: &str = "Add an empty line after attribute accessor.";

/// `attribute_accessor?`'s method names (also `RESTRICT_ON_SEND`).
const ATTR_METHODS: [&[u8]; 4] = [b"attr_reader", b"attr_writer", b"attr_accessor", b"attr"];

pub const COP: super::Cop = super::Cop {
    status: super::Status::Porting,
    native: Some(&EmptyLinesAroundAttributeAccessor),
    notes: "WIP: compiles (cargo check); not yet verified against the spec corpus or difftest",
};

pub struct EmptyLinesAroundAttributeAccessor;

impl super::NativeCop for EmptyLinesAroundAttributeAccessor {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Settings {
            // `cop_config.fetch('AllowAliasSyntax', true)`, tested for truthiness.
            allow_alias: cop_config
                .get("AllowAliasSyntax")
                .is_none_or(|v| v.truthy()),
            allowed: AllowedMethods::from_config(cop_config)?,
            ruby34: config.target_ruby_version() >= 3.4,
        }))
    }
}

struct Settings {
    allow_alias: bool,
    allowed: AllowedMethods,
    /// Prism's translation (Ruby >= 3.4) makes `it` blocks `itblock`s and
    /// `it` an `lvar`; the Parser gem has a `block` with empty `args` and
    /// a `send`.
    ruby34: bool,
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        let index = file.source.line_index();
        // `comment_index`: the last comment starting on each line.
        let mut comment_at = HashMap::new();
        for c in comments(file.parse) {
            comment_at.insert(index.line_of(c.begin), c);
        }
        let lines_len = match file.parse.data_loc() {
            Some(d) => index.line_of(d.start() as usize),
            None => file.source.line_count(),
        };
        let mut w = Walker {
            cfg: self,
            file,
            raw,
            comment_at,
            lines_len,
            offenses: vec![],
        };
        let program = file.parse.node();
        if let Some(p) = program.as_program_node()
            && let Kid::N(root) = slot(Some(p.statements().as_node()))
        {
            w.walk(&root, Ctx::Root);
        }
        w.offenses
    }
}

/// What `node.right_sibling` is, as far as `require_empty_line?` asks.
#[derive(Clone, Copy)]
enum Sib {
    /// `nil`, a non-node child, or no child at all.
    Nothing,
    /// A block's `args` with no expression (`first_line` raises).
    EmptyArgs,
    /// A node that is neither an `alias` nor a `send`, by 0-based first line.
    Line(usize),
    Node {
        line0: usize,
        alias: bool,
        /// A `send` that is `attribute_accessor?` or an allowed method.
        send_ok: bool,
    },
}

/// The attribute accessor's place in the Parser tree.
#[derive(Clone, Copy)]
enum Ctx {
    /// No parent.
    Root,
    /// The parent is an `if`.
    If,
    Next(Sib),
}

/// One child of a Parser node.
enum Kid<'pr> {
    /// The Parser node this Prism node stands for (a StatementsNode is a
    /// `begin` of two or more statements).
    N(Node<'pr>),
    /// A call as the `send` of its `block`.
    Send(CallNode<'pr>),
    /// `nil` or a non-node child.
    Nil,
    /// A block's `args` without parameters.
    EmptyArgs,
    /// A Parser node with no Prism node of its own, by start offset.
    List(usize, Vec<Kid<'pr>>),
    /// The `rescue` of a BeginNode.
    Rescue(BeginNode<'pr>),
    /// The `ensure` of a BeginNode.
    Ensure(BeginNode<'pr>),
}

/// A body slot: `nil`, its one statement, or a `begin`.
fn slot<'pr>(node: Option<Node<'pr>>) -> Kid<'pr> {
    let Some(node) = node else {
        return Kid::Nil;
    };
    if let Some(s) = node.as_statements_node() {
        let mut body: Vec<Node<'pr>> = s.body().iter().collect();
        return match body.len() {
            0 => Kid::Nil,
            1 => slot(body.pop()),
            _ => Kid::N(node),
        };
    }
    if let Some(e) = node.as_else_node() {
        return slot(e.statements().map(|s| s.as_node()));
    }
    Kid::N(node)
}

fn statements<'pr>(s: Option<ruby_prism::StatementsNode<'pr>>) -> Vec<Kid<'pr>> {
    s.map(|s| s.body().iter().map(Kid::N).collect())
        .unwrap_or_default()
}

/// A call's Parser arguments: its arguments and a `&blk`.
fn args_kids<'pr>(
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Kid<'pr>> {
    let mut kids: Vec<Kid<'pr>> = args
        .map(|a| a.arguments().iter().map(Kid::N).collect())
        .unwrap_or_default();
    if let Some(b) = block
        && b.as_block_argument_node().is_some()
    {
        kids.push(Kid::N(b));
    }
    kids
}

/// The direct child nodes of a Prism node, in Prism's order.
struct PrismKids<'pr> {
    depth: usize,
    out: Vec<Node<'pr>>,
}

impl<'pr> Visit<'pr> for PrismKids<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(node);
        }
        self.depth += 1;
    }

    fn visit_branch_node_leave(&mut self) {
        self.depth -= 1;
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(node);
        }
    }
}

fn is_attr_name(call: &CallNode<'_>) -> bool {
    ATTR_METHODS.contains(&call.name().as_slice())
}

/// `attribute_accessor?`: `(send nil? {:attr_reader ...} _ ...)`.
fn attribute_accessor(call: &CallNode<'_>) -> bool {
    call.receiver().is_none() && is_attr_name(call) && has_parser_args(call)
}

struct Walker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    raw: &'a [u8],
    comment_at: HashMap<usize, Comment>,
    /// `processed_source.lines.size`.
    lines_len: usize,
    offenses: Vec<Offense>,
}

impl<'pr> Walker<'_, '_> {
    fn line0(&self, byte: usize) -> usize {
        self.file.source.line_index().line_of(byte)
    }

    /// Whether the child may be an attribute accessor's `send` (only those
    /// read their sibling).
    fn candidate(kid: &Kid<'_>) -> bool {
        match kid {
            Kid::N(n) => n
                .as_call_node()
                .is_some_and(|c| literal_block(&c).is_none() && is_attr_name(&c)),
            Kid::Send(c) => is_attr_name(c),
            _ => false,
        }
    }

    fn walk_kids(&mut self, kids: &[Kid<'pr>], is_if: bool) {
        for (i, kid) in kids.iter().enumerate() {
            let ctx = if is_if {
                Ctx::If
            } else if Self::candidate(kid) {
                Ctx::Next(self.sib(kids.get(i + 1)))
            } else {
                Ctx::Next(Sib::Nothing)
            };
            self.walk_kid(kid, ctx);
        }
    }

    fn walk_kid(&mut self, kid: &Kid<'pr>, ctx: Ctx) {
        match kid {
            Kid::N(n) => self.walk(n, ctx),
            Kid::Send(c) => self.walk_send(c, ctx),
            Kid::List(_, kids) => self.walk_kids(kids, false),
            Kid::Rescue(b) => {
                let kids = rescue_kids(b);
                self.walk_kids(&kids, false);
            }
            Kid::Ensure(b) => {
                let kids = ensure_kids(b);
                self.walk_kids(&kids, false);
            }
            Kid::Nil | Kid::EmptyArgs => {}
        }
    }

    fn sib(&self, kid: Option<&Kid<'pr>>) -> Sib {
        match kid {
            None | Some(Kid::Nil) => Sib::Nothing,
            Some(Kid::EmptyArgs) => Sib::EmptyArgs,
            Some(Kid::List(start, _)) => Sib::Line(self.line0(*start)),
            Some(Kid::Rescue(b) | Kid::Ensure(b)) => {
                Sib::Line(self.line0(b.location().start() as usize))
            }
            Some(Kid::Send(c)) => self.node_sib(&c.as_node()),
            Some(Kid::N(n)) => self.node_sib(n),
        }
    }

    fn node_sib(&self, node: &Node<'pr>) -> Sib {
        if let Some(i) = node.as_implicit_node() {
            return self.node_sib(&i.value());
        }
        let start = match node.as_statements_node() {
            Some(s) => s
                .body()
                .iter()
                .next()
                .map_or(node.location().start(), |n| n.location().start()),
            None => node.location().start(),
        } as usize;
        let alias =
            node.as_alias_method_node().is_some() || node.as_alias_global_variable_node().is_some();
        let send_ok = if let Some(c) = node.as_call_node() {
            literal_block(&c).is_none()
                && !c.is_safe_navigation()
                && (attribute_accessor(&c)
                    || self
                        .cfg
                        .allowed
                        .allowed_method(&String::from_utf8_lossy(c.name().as_slice())))
        } else if node.as_it_local_variable_read_node().is_some() && !self.cfg.ruby34 {
            // `(send nil :it)` under the Parser gem.
            self.cfg.allowed.allowed_method("it")
        } else {
            false
        };
        Sib::Node {
            line0: self.line0(start),
            alias,
            send_ok,
        }
    }

    /// A block's `args`.
    fn params_kid(&self, params: Option<Node<'pr>>) -> Kid<'pr> {
        match params {
            None => Kid::EmptyArgs,
            Some(p) if p.as_numbered_parameters_node().is_some() => Kid::Nil,
            Some(p) if p.as_it_parameters_node().is_some() => {
                if self.cfg.ruby34 {
                    Kid::Nil
                } else {
                    Kid::EmptyArgs
                }
            }
            Some(p) => Kid::N(p),
        }
    }

    fn walk_send(&mut self, call: &CallNode<'pr>, ctx: Ctx) {
        if attribute_accessor(call) {
            self.check(call, ctx);
        }
        let mut kids = vec![slot(call.receiver()), Kid::Nil];
        kids.extend(args_kids(call.arguments(), call.block()));
        self.walk_kids(&kids, false);
    }

    fn walk(&mut self, node: &Node<'pr>, ctx: Ctx) {
        if let Some(c) = node.as_call_node() {
            match literal_block(&c) {
                Some(b) => {
                    let kids = [Kid::Send(c), self.params_kid(b.parameters()), slot(b.body())];
                    self.walk_kids(&kids, false);
                }
                None => self.walk_send(&c, ctx),
            }
            return;
        }
        let mut is_if = false;
        let kids: Vec<Kid<'pr>> = if let Some(s) = node.as_statements_node() {
            s.body().iter().map(Kid::N).collect()
        } else if let Some(p) = node.as_parentheses_node() {
            match p.body() {
                None => vec![],
                Some(b) => match b.as_statements_node() {
                    Some(s) => statements(Some(s)),
                    None => vec![Kid::N(b)],
                },
            }
        } else if let Some(e) = node.as_embedded_statements_node() {
            statements(e.statements())
        } else if let Some(s) = node.as_super_node() {
            let args = args_kids(s.arguments(), s.block());
            match s.block().and_then(|b| b.as_block_node()) {
                Some(b) => {
                    let start = s.location().start() as usize;
                    vec![
                        Kid::List(start, args),
                        self.params_kid(b.parameters()),
                        slot(b.body()),
                    ]
                }
                None => args,
            }
        } else if let Some(s) = node.as_forwarding_super_node() {
            match s.block() {
                Some(b) => vec![Kid::Nil, self.params_kid(b.parameters()), slot(b.body())],
                None => vec![],
            }
        } else if let Some(y) = node.as_yield_node() {
            args_kids(y.arguments(), None)
        } else if let Some(r) = node.as_return_node() {
            args_kids(r.arguments(), None)
        } else if let Some(b) = node.as_break_node() {
            args_kids(b.arguments(), None)
        } else if let Some(n) = node.as_next_node() {
            args_kids(n.arguments(), None)
        } else if let Some(l) = node.as_lambda_node() {
            vec![Kid::Nil, self.params_kid(l.parameters()), slot(l.body())]
        } else if let Some(d) = node.as_def_node() {
            let mut kids = vec![];
            if let Some(r) = d.receiver() {
                kids.push(Kid::N(r));
            }
            kids.push(Kid::Nil);
            kids.push(match d.parameters() {
                Some(p) => Kid::N(p.as_node()),
                None => Kid::Nil,
            });
            kids.push(slot(d.body()));
            kids
        } else if let Some(c) = node.as_class_node() {
            vec![Kid::N(c.constant_path()), slot(c.superclass()), slot(c.body())]
        } else if let Some(m) = node.as_module_node() {
            vec![Kid::N(m.constant_path()), slot(m.body())]
        } else if let Some(s) = node.as_singleton_class_node() {
            vec![Kid::N(s.expression()), slot(s.body())]
        } else if let Some(i) = node.as_if_node() {
            is_if = true;
            vec![
                Kid::N(i.predicate()),
                slot(i.statements().map(|s| s.as_node())),
                slot(i.subsequent()),
            ]
        } else if let Some(u) = node.as_unless_node() {
            is_if = true;
            vec![
                Kid::N(u.predicate()),
                slot(u.statements().map(|s| s.as_node())),
                slot(u.else_clause().map(|e| e.as_node())),
            ]
        } else if let Some(c) = node.as_case_node() {
            let mut kids = vec![slot(c.predicate())];
            kids.extend(c.conditions().iter().map(Kid::N));
            kids.push(slot(c.else_clause().map(|e| e.as_node())));
            kids
        } else if let Some(c) = node.as_case_match_node() {
            let mut kids = vec![slot(c.predicate())];
            kids.extend(c.conditions().iter().map(Kid::N));
            kids.push(slot(c.else_clause().map(|e| e.as_node())));
            kids
        } else if let Some(w) = node.as_when_node() {
            let mut kids: Vec<Kid<'pr>> = w.conditions().iter().map(Kid::N).collect();
            kids.push(slot(w.statements().map(|s| s.as_node())));
            kids
        } else if let Some(i) = node.as_in_node() {
            let pattern = i.pattern();
            // `in pat if guard`: (in_pattern pat (if_guard guard) body).
            let guard = match (pattern.as_if_node(), pattern.as_unless_node()) {
                (Some(g), _) => Some((g.statements(), g.predicate())),
                (_, Some(g)) => Some((g.statements(), g.predicate())),
                _ => None,
            };
            let mut kids = match guard {
                Some((stmts, pred)) => {
                    let start = pred.location().start() as usize;
                    vec![
                        slot(stmts.map(|s| s.as_node())),
                        Kid::List(start, vec![Kid::N(pred)]),
                    ]
                }
                None => vec![Kid::N(pattern), Kid::Nil],
            };
            kids.push(slot(i.statements().map(|s| s.as_node())));
            kids
        } else if let Some(w) = node.as_while_node() {
            vec![
                Kid::N(w.predicate()),
                slot(w.statements().map(|s| s.as_node())),
            ]
        } else if let Some(u) = node.as_until_node() {
            vec![
                Kid::N(u.predicate()),
                slot(u.statements().map(|s| s.as_node())),
            ]
        } else if let Some(f) = node.as_for_node() {
            vec![
                Kid::N(f.index()),
                Kid::N(f.collection()),
                slot(f.statements().map(|s| s.as_node())),
            ]
        } else if let Some(a) = node.as_and_node() {
            vec![Kid::N(a.left()), Kid::N(a.right())]
        } else if let Some(o) = node.as_or_node() {
            vec![Kid::N(o.left()), Kid::N(o.right())]
        } else if let Some(b) = node.as_begin_node() {
            let level = if b.ensure_clause().is_some() {
                Some(Kid::Ensure(b))
            } else if b.rescue_clause().is_some() {
                Some(Kid::Rescue(b))
            } else {
                None
            };
            let keyword = node
                .as_begin_node()
                .is_some_and(|b| b.begin_keyword_loc().is_some());
            match (keyword, level) {
                // `kwbegin` of the `rescue`/`ensure`.
                (true, Some(level)) => vec![level],
                // An implicit body: the `rescue`/`ensure` itself.
                (false, Some(level)) => {
                    self.walk_kid(&level, ctx);
                    return;
                }
                (_, None) => statements(node.as_begin_node().and_then(|b| b.statements())),
            }
        } else if let Some(r) = node.as_rescue_node() {
            let exceptions: Vec<Kid<'pr>> = r.exceptions().iter().map(Kid::N).collect();
            let first = exceptions.first().map(|k| match k {
                Kid::N(n) => n.location().start() as usize,
                _ => 0,
            });
            vec![
                match first {
                    Some(start) => Kid::List(start, exceptions),
                    None => Kid::Nil,
                },
                slot(r.reference()),
                slot(r.statements().map(|s| s.as_node())),
            ]
        } else if let Some(r) = node.as_rescue_modifier_node() {
            let start = r.keyword_loc().start() as usize;
            vec![
                Kid::N(r.expression()),
                Kid::List(
                    start,
                    vec![Kid::Nil, Kid::Nil, Kid::N(r.rescue_expression())],
                ),
            ]
        } else if let Some(a) = node.as_array_node() {
            a.elements().iter().map(Kid::N).collect()
        } else if let Some(h) = node.as_hash_node() {
            h.elements().iter().map(Kid::N).collect()
        } else if let Some(h) = node.as_keyword_hash_node() {
            h.elements().iter().map(Kid::N).collect()
        } else if let Some(a) = node.as_assoc_node() {
            vec![Kid::N(a.key()), Kid::N(a.value())]
        } else if let Some(r) = node.as_range_node() {
            vec![slot(r.left()), slot(r.right())]
        } else if let Some(f) = node.as_flip_flop_node() {
            vec![slot(f.left()), slot(f.right())]
        } else if let Some(m) = node.as_match_predicate_node() {
            vec![Kid::N(m.value()), Kid::N(m.pattern())]
        } else if let Some(m) = node.as_match_required_node() {
            vec![Kid::N(m.value()), Kid::N(m.pattern())]
        } else if let Some(w) = node.as_index_operator_write_node() {
            index_write(w.receiver(), w.arguments(), w.block(), w.value())
        } else if let Some(w) = node.as_index_or_write_node() {
            index_write(w.receiver(), w.arguments(), w.block(), w.value())
        } else if let Some(w) = node.as_index_and_write_node() {
            index_write(w.receiver(), w.arguments(), w.block(), w.value())
        } else if let Some(t) = node.as_index_target_node() {
            let mut kids = vec![Kid::N(t.receiver()), Kid::Nil];
            kids.extend(args_kids(t.arguments(), t.block().map(|b| b.as_node())));
            kids
        } else {
            // Children with no node sibling in Parser.
            let mut k = PrismKids {
                depth: 0,
                out: vec![],
            };
            k.visit(node);
            for child in k.out {
                let kid = slot(Some(child));
                self.walk_kid(&kid, Ctx::Next(Sib::Nothing));
            }
            return;
        };
        self.walk_kids(&kids, is_if);
    }

    /// `nil` or `blank?`: `processed_source[ix]` for the 0-based `ix`.
    fn nil_or_blank(&self, ix: usize) -> bool {
        if ix >= self.lines_len {
            return true;
        }
        let index = self.file.source.line_index();
        let start = index.line_start(ix);
        let end = if ix + 1 < index.line_count() {
            index.line_start(ix + 1)
        } else {
            self.raw.len()
        };
        // `empty? || lstrip.empty?` (`lstrip` also strips NUL).
        self.raw[start..end]
            .iter()
            .all(|&b| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | 0))
    }

    /// `next_line_enable_directive_comment?` for the 0-based line.
    fn enable_comment(&self, line0: usize) -> Option<Comment> {
        let c = *self.comment_at.get(&line0)?;
        let text = c.text(self.raw).to_vec();
        DirectiveComment::new(Some(c), text, line0 as i64 + 1)
            .enabled()
            .then_some(c)
    }

    fn error(&self, begin: usize, method: &str) {
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(self.line0(begin) as u64 + 1),
            column: Some(column(self.file.source, begin) as u64),
            class: "NoMethodError".into(),
            message: format!("undefined method `{method}' for nil"),
        });
    }

    /// `on_send` for an attribute accessor.
    fn check(&mut self, call: &CallNode<'pr>, ctx: Ctx) {
        let (begin, end) = send_range(call);
        let last0 = self.line0(end);
        if self.nil_or_blank(last0 + 1) {
            return;
        }
        if self.enable_comment(last0 + 1).is_some() && self.nil_or_blank(last0 + 2) {
            return;
        }
        let sib = match ctx {
            Ctx::Root => return self.error(begin, "if_type?"),
            Ctx::If => return,
            Ctx::Next(sib) => sib,
        };
        match sib {
            Sib::Nothing => return,
            // `node.first_line` of an expressionless `args`.
            Sib::EmptyArgs => return self.error(begin, "line"),
            Sib::Line(line0) => {
                if line0 == last0 {
                    return;
                }
            }
            Sib::Node {
                line0,
                alias,
                send_ok,
            } => {
                if line0 == last0 || (alias && self.cfg.allow_alias) || send_ok {
                    return;
                }
            }
        }
        self.add(begin, end, last0);
    }

    fn add(&mut self, begin: usize, end: usize, last0: usize) {
        // `range_by_whole_lines(node.source_range)`, or the enable comment
        // on the next line.
        let (rb, re) = match self.enable_comment(last0 + 1) {
            Some(c) => (c.begin, c.end),
            None => {
                let index = self.file.source.line_index();
                let start = index.line_start(self.line0(begin));
                let mut stop = self.raw[end..]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map_or(self.raw.len(), |i| end + i);
                if stop > end && self.raw[stop - 1] == b'\r' && stop < self.raw.len() {
                    stop -= 1;
                }
                (start, stop)
            }
        };
        let mut corrector = Corrector::new(self.raw.len());
        let _ = corrector.insert_after(rb, re, "\n");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }
}

/// An index operator write: (op_asgn (send recv :[] args...) :op value).
fn index_write<'pr>(
    receiver: Option<Node<'pr>>,
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<ruby_prism::BlockArgumentNode<'pr>>,
    value: Node<'pr>,
) -> Vec<Kid<'pr>> {
    let mut send = vec![slot(receiver), Kid::Nil];
    send.extend(args_kids(arguments, block.map(|b| b.as_node())));
    vec![Kid::List(0, send), Kid::Nil, Kid::N(value)]
}

/// The children of a BeginNode's `rescue`: body, `resbody`s, else body.
fn rescue_kids<'pr>(b: &BeginNode<'pr>) -> Vec<Kid<'pr>> {
    let mut kids = vec![slot(b.statements().map(|s| s.as_node()))];
    let mut clause = b.rescue_clause();
    while let Some(r) = clause {
        clause = r.subsequent();
        kids.push(Kid::N(r.as_node()));
    }
    kids.push(slot(b.else_clause().map(|e| e.as_node())));
    kids
}

/// The children of a BeginNode's `ensure`: the `rescue` or body, and the
/// ensure body.
fn ensure_kids<'pr>(b: &BeginNode<'pr>) -> Vec<Kid<'pr>> {
    let body = if b.rescue_clause().is_some() {
        match b.as_node().as_begin_node() {
            Some(inner) => Kid::Rescue(inner),
            None => Kid::Nil,
        }
    } else {
        slot(b.statements().map(|s| s.as_node()))
    };
    let ensure = b
        .ensure_clause()
        .and_then(|e| e.statements())
        .map(|s| s.as_node());
    vec![body, slot(ensure)]
}
