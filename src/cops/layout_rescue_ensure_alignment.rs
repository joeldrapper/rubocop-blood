//! `Layout/RescueEnsureAlignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `EndKeywordAlignment#start_line_range`,
//! `Alignment#using_tabs?`) reads tokens only to skip `rescue` modifiers,
//! which are Prism's `RescueModifierNode`s and never visited here. What it
//! needs from the Parser AST, reconstructed in one pre-order walk:
//!
//! * every `resbody` (each `rescue` clause) and `ensure`, with the first
//!   `kwbegin`/`def`/`defs`/`class`/`module`/`sclass`/block ancestor: always
//!   the owner of the body holding the clause (a `begin` with the keyword,
//!   or the implicit `BeginNode` body of a def, block, lambda, super block,
//!   class, module or singleton class);
//! * the Parser parent of that owner (for a block: of its call): an
//!   assignment (`assignment?`) whose value it is, and for a def a send
//!   that is an access modifier (`access_modifier?`, which needs
//!   `in_macro_scope?`, tracked top-down here) or named
//!   `public_class_method`/`private_class_method` (any node responding to
//!   `method_name`: a send, a block through its send, a def);
//! * for a block, its send's selector and dot (`aligned_with_line_break_method?`)
//!   and the send's last line (the alignment column unless
//!   `Layout/BeginEndAlignment` is enabled with `start_of_line`, which makes
//!   every owner align with the start of its first line).
//!
//! The correction is one `replace` of the keyword's indentation.
//!
//! `alignment_source` raises for an access modifier whose first argument
//! has no `loc.name` (`private :x, def y ... end`); that is reproduced as
//! a `NoMethodError` cop error at the clause ([`super::FileContext::cop_error`]).
//! `EndKeywordAlignment#start_line_range` is duplicated here (the other
//! alignment ports keep theirs private).

use super::util::{is_class_constructor_send, is_space, send_range};
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use crate::source::{LineIndex, Quote};
use ruby_prism::{CallNode, Location, Node, Visit};

pub const COP_NAME: &str = "Layout/RescueEnsureAlignment";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RescueEnsureAlignment),
    notes: "0 diffs incl. edits: spec corpus (g01-g16, 56 offenses), all 10 corpus variants (56), BeginEndAlignment begin/disabled and IndentationStyle tabs variants on 3 repos, CRLF/BOM/tabs/heredoc/setter/access-modifier edge cases; difftest -a/-A 0 diffs",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RescueEnsureAlignment;

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    /// `Layout/BeginEndAlignment` is enabled with `start_of_line`.
    start_of_line: bool,
    /// `Layout/IndentationStyle: tabs`.
    tabs: bool,
}

impl super::NativeCop for RescueEnsureAlignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `conf['Enabled'] && conf['EnforcedStyleAlignWith'] == 'start_of_line'`.
        let start_of_line = config.for_cop("Layout/BeginEndAlignment").is_some_and(|c| {
            c.get("Enabled").is_some_and(|v| v.truthy())
                && c.str("EnforcedStyleAlignWith") == Some("start_of_line")
        });
        let tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings {
            start_of_line,
            tabs,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // Offenses and errors only come from `rescue`/`ensure` clauses
        // (`check_body`): without one there is nothing to walk for.
        let nodes = file.nodes();
        if nodes.ids_of(super::nodes::Kind::RescueNode).is_empty()
            && nodes.ids_of(super::nodes::Kind::EnsureNode).is_empty()
        {
            return vec![];
        }
        let mut w = Walker {
            file,
            src: &file.source.raw,
            idx: file.source.line_index(),
            cfg: self,
            stack: Vec::new(),
            scopes: Vec::new(),
            scope: true,
            offenses: Vec::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

type Key = (usize, usize);

fn range(l: &Location<'_>) -> Key {
    (l.start() as usize, l.end() as usize)
}

fn key(n: &Node<'_>) -> Key {
    range(&n.location())
}

/// How a Parser block's send looks to `aligned_with_line_break_method?`.
#[derive(Clone, Copy)]
enum SendLoc {
    /// A `send`/`csend` (`Map::Send`): its dot and selector starts.
    Send {
        dot: Option<usize>,
        selector: Option<usize>,
    },
    /// `super`, `zsuper`, `lambda`: no selector; the map's expression start
    /// stands in for it.
    Other(usize),
}

/// A Parser block (`block`, `numblock`, `itblock`, a lambda literal).
#[derive(Clone, Copy)]
struct Block {
    /// Start of the block (its send's start).
    start: usize,
    /// End of the send node's expression (without the block).
    send_end: usize,
    send: SendLoc,
    /// `loc.begin`: `do` (or `{`).
    open: Key,
}

/// The node upstream's `alignment_node` returns.
#[derive(Clone, Copy)]
enum Align {
    /// `start`: the node's source range start; `end`: the end of what
    /// `alignment_source` reads (`loc.name`, `loc.begin`, ...), or `Err`
    /// where reading it raises.
    Plain {
        start: usize,
        end: Result<usize, &'static str>,
    },
    Block(Block),
}

/// The Parser block of a call with a literal block, a lambda, or a `super`
/// with a block, plus its body.
fn block_of<'pr>(node: &Node<'pr>) -> Option<(Block, Option<Node<'pr>>)> {
    let start = node.location().start() as usize;
    if let Some(c) = node.as_call_node() {
        let b = c.block()?.as_block_node()?;
        let send = SendLoc::Send {
            dot: c.call_operator_loc().map(|l| l.start() as usize),
            selector: c.message_loc().map(|l| l.start() as usize),
        };
        let blk = Block {
            start,
            send_end: send_range(&c).1,
            send,
            open: range(&b.opening_loc()),
        };
        return Some((blk, b.body()));
    }
    if let Some(l) = node.as_lambda_node() {
        let blk = Block {
            start,
            send_end: l.operator_loc().end() as usize,
            send: SendLoc::Other(start),
            open: range(&l.opening_loc()),
        };
        return Some((blk, l.body()));
    }
    if let Some(s) = node.as_super_node() {
        let b = s.block()?.as_block_node()?;
        let kw = range(&s.keyword_loc());
        let send_end = if let Some(r) = s.rparen_loc() {
            r.end() as usize
        } else if let Some(a) = s.arguments() {
            a.location().end() as usize
        } else {
            kw.1
        };
        let blk = Block {
            start,
            send_end,
            send: SendLoc::Other(kw.0),
            open: range(&b.opening_loc()),
        };
        return Some((blk, b.body()));
    }
    if let Some(s) = node.as_forwarding_super_node() {
        let b = s.block()?;
        let kw = range(&s.keyword_loc());
        let blk = Block {
            start,
            send_end: kw.1,
            send: SendLoc::Other(kw.0),
            open: range(&b.opening_loc()),
        };
        return Some((blk, b.body()));
    }
    None
}

/// For an assignment node (`assignment?`) with value `value`: the end of
/// what `alignment_source` reads (`loc.name`, or the `lhs` range).
fn assignment_end(p: &Node<'_>, value: Key) -> Option<usize> {
    macro_rules! named {
        ($($m:ident),* $(,)?) => {
            $(if let Some(x) = p.$m() {
                return (key(&x.value()) == value).then(|| x.name_loc().end() as usize);
            })*
        };
    }
    named!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
    );
    if let Some(x) = p.as_constant_path_write_node() {
        // `casgn`'s `loc.name`: the last segment.
        return (key(&x.value()) == value).then(|| x.target().name_loc().end() as usize);
    }
    macro_rules! target {
        ($($m:ident),* $(,)?) => {
            $(if let Some(x) = p.$m() {
                return (key(&x.value()) == value)
                    .then(|| x.target().location().end() as usize);
            })*
        };
    }
    target!(
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
    );
    macro_rules! call {
        ($($m:ident),* $(,)?) => {
            $(if let Some(x) = p.$m() {
                if key(&x.value()) != value {
                    return None;
                }
                let end = x
                    .message_loc()
                    .map(|l| l.end() as usize)
                    .or_else(|| x.call_operator_loc().map(|l| l.end() as usize))
                    .or_else(|| x.receiver().map(|r| r.location().end() as usize))
                    .unwrap_or(x.location().start() as usize);
                return Some(end);
            })*
        };
    }
    call!(
        as_call_operator_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
    );
    macro_rules! index {
        ($($m:ident),* $(,)?) => {
            $(if let Some(x) = p.$m() {
                return (key(&x.value()) == value).then(|| x.closing_loc().end() as usize);
            })*
        };
    }
    index!(
        as_index_operator_write_node,
        as_index_or_write_node,
        as_index_and_write_node,
    );
    if let Some(x) = p.as_multi_write_node() {
        if key(&x.value()) != value {
            return None;
        }
        if let Some(r) = x.rparen_loc() {
            return Some(r.end() as usize);
        }
        // `mlhs` without parentheses spans its items (an implicit rest,
        // `a, = ...`, is not one).
        let mut end = x.location().start() as usize;
        for n in x.lefts().iter().chain(x.rights().iter()) {
            end = end.max(n.location().end() as usize);
        }
        if let Some(r) = x.rest().filter(|r| r.as_implicit_rest_node().is_none()) {
            end = end.max(r.location().end() as usize);
        }
        return Some(end);
    }
    None
}

/// `child_nodes.first.loc.name.end_pos` for the first argument of an access
/// modifier: `Err` with the map class when that node's map has no `name`.
fn first_child_name_end(n: &Node<'_>) -> Result<usize, &'static str> {
    if let Some(d) = n.as_def_node() {
        return Ok(d.name_loc().end() as usize);
    }
    if let Some(c) = n.as_class_node() {
        return Ok(c.constant_path().location().end() as usize);
    }
    if let Some(m) = n.as_module_node() {
        return Ok(m.constant_path().location().end() as usize);
    }
    if n.as_local_variable_read_node().is_some()
        || n.as_instance_variable_read_node().is_some()
        || n.as_class_variable_read_node().is_some()
        || n.as_global_variable_read_node().is_some()
        || n.as_constant_read_node().is_some()
        || n.as_constant_path_node().is_some()
    {
        return Ok(n.location().end() as usize);
    }
    if let Some(e) = assignment_name_end(n) {
        return Ok(e);
    }
    if n.as_symbol_node().is_some()
        || n.as_string_node().is_some()
        || n.as_interpolated_string_node().is_some()
        || n.as_interpolated_symbol_node().is_some()
        || n.as_array_node().is_some()
        || n.as_hash_node().is_some()
        || n.as_keyword_hash_node().is_some()
    {
        return Err("Parser::Source::Map::Collection");
    }
    if n.as_integer_node().is_some() || n.as_float_node().is_some() {
        return Err("Parser::Source::Map::Operator");
    }
    if n.as_call_node().is_some() {
        return Err("Parser::Source::Map::Send");
    }
    Err("Parser::Source::Map")
}

/// `loc.name` end of a variable/constant assignment used as a value.
fn assignment_name_end(n: &Node<'_>) -> Option<usize> {
    macro_rules! named {
        ($($m:ident),* $(,)?) => {
            $(if let Some(x) = n.$m() {
                return Some(x.name_loc().end() as usize);
            })*
        };
    }
    named!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
    );
    n.as_constant_path_write_node()
        .map(|x| x.target().name_loc().end() as usize)
}

const ACCESS_MODIFIERS: [&[u8]; 4] = [b"public", b"protected", b"private", b"module_function"];
const ALTERNATIVE_ACCESS_MODIFIERS: [&[u8]; 2] = [b"public_class_method", b"private_class_method"];

/// A call that has a Parser argument (a block pass counts).
fn has_args(c: &CallNode<'_>) -> bool {
    super::util::has_parser_args(c)
}

struct Walker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    /// Ancestors entered through `visit` (not the typed children such as
    /// `StatementsNode` bodies of `if`), with `in_macro_scope?` at each.
    stack: Vec<(Node<'pr>, bool)>,
    scopes: Vec<bool>,
    /// `in_macro_scope?` for the next node entered.
    scope: bool,
    offenses: Vec<Offense>,
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn line(&self, byte: usize) -> usize {
        self.idx.line_of(byte)
    }

    fn col(&self, byte: usize) -> usize {
        self.idx.line_col(byte).1
    }

    /// `in_macro_scope?` of the node being visited.
    fn here(&self) -> bool {
        self.stack.last().is_some_and(|e| e.1)
    }

    /// First byte of the line holding `byte` that is not `\s`.
    fn first_non_space(&self, byte: usize) -> usize {
        let ls = self.idx.line_start(self.line(byte));
        let mut b = ls;
        while b < self.src.len() && self.src[b] != b'\n' && is_space(self.src[b]) {
            b += 1;
        }
        b
    }

    fn enter(&mut self, node: &Node<'pr>) {
        if let Some(b) = node.as_begin_node() {
            if let Some(kw) = b.begin_keyword_loc() {
                let kw = range(&kw);
                let align = Align::Plain {
                    start: kw.0,
                    end: Ok(kw.1),
                };
                self.check_body(Some(b.as_node()), |_, _| Some(align));
            }
            return;
        }
        if let Some(d) = node.as_def_node() {
            self.on_def_owner(node, d.body(), d.name_loc().end() as usize);
            return;
        }
        if let Some((blk, body)) = block_of(node) {
            self.on_block_owner(node, blk, body);
            return;
        }
        let (body, end) = if let Some(c) = node.as_class_node() {
            (c.body(), c.constant_path().location().end() as usize)
        } else if let Some(m) = node.as_module_node() {
            (m.body(), m.constant_path().location().end() as usize)
        } else if let Some(s) = node.as_singleton_class_node() {
            (s.body(), s.expression().location().end() as usize)
        } else {
            return;
        };
        if implicit_begin(&body).is_none() {
            return;
        }
        let own = Align::Plain {
            start: node.location().start() as usize,
            end: Ok(end),
        };
        let assign = self.assignment(node);
        let align = self.with_assignment(node, assign, own);
        self.check_body(body, |_, _| Some(align));
    }

    /// The assignment (`assignment?`) that is the Parser parent of `node`
    /// (whose Prism parent is the top of the stack), as an alignment node.
    fn assignment(&self, node: &Node<'pr>) -> Option<(usize, usize)> {
        let (p, _) = self.stack.last()?;
        // A setter send (`a.b = x`, `a[i] = x`: `loc.operator`) is
        // `assignment?` too, whichever child the node is; its
        // `alignment_source` reads the receiver.
        if let Some(c) = p.as_call_node()
            && c.is_attribute_write()
        {
            let k = key(node);
            let recv = c.receiver()?;
            let child = key(&recv) == k
                || c.arguments()
                    .is_some_and(|a| a.arguments().iter().any(|x| key(&x) == k));
            return child.then(|| {
                (
                    p.location().start() as usize,
                    recv.location().end() as usize,
                )
            });
        }
        let end = assignment_end(p, key(node))?;
        Some((p.location().start() as usize, end))
    }

    /// `return assignment_node if same_line?(ancestor_node, assignment_node)`.
    fn with_assignment(
        &self,
        node: &Node<'pr>,
        assign: Option<(usize, usize)>,
        own: Align,
    ) -> Align {
        match assign {
            Some((start, end))
                if self.line(start) == self.line(node.location().start() as usize) =>
            {
                Align::Plain {
                    start,
                    end: Ok(end),
                }
            }
            _ => own,
        }
    }

    fn on_def_owner(&mut self, node: &Node<'pr>, body: Option<Node<'pr>>, name_end: usize) {
        if implicit_begin(&body).is_none() {
            return;
        }
        let own = Align::Plain {
            start: node.location().start() as usize,
            end: Ok(name_end),
        };
        let assign = self.assignment(node);
        let align = match assign {
            Some((start, _)) if self.line(start) == self.line(node.location().start() as usize) => {
                self.with_assignment(node, assign, own)
            }
            _ => self.access_modifier(node).unwrap_or(own),
        };
        self.check_body(body, |_, _| Some(align));
    }

    /// `access_modifier_node` for a def: its Parser parent when that is an
    /// access modifier.
    fn access_modifier(&self, def: &Node<'pr>) -> Option<Align> {
        let n = self.stack.len();
        let (p, here) = self.stack.last()?;
        let dk = key(def);
        if let Some(c) = p.as_call_node() {
            let recv = c.receiver();
            let args: Vec<Node<'pr>> = c
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            let is_child =
                recv.as_ref().is_some_and(|r| key(r) == dk) || args.iter().any(|a| key(a) == dk);
            if !is_child {
                return None;
            }
            let name = c.name().as_slice();
            let block = c.block().is_some_and(|b| b.as_block_node().is_some());
            let scope = *here || (block && is_class_constructor_send(&c));
            let access = recv.is_none()
                && !c.is_safe_navigation()
                && ACCESS_MODIFIERS.contains(&name)
                && has_args(&c)
                && scope;
            if !access && !ALTERNATIVE_ACCESS_MODIFIERS.contains(&name) {
                return None;
            }
            let start = p.location().start() as usize;
            let end = match &recv {
                Some(r) => Ok(r.location().end() as usize),
                None => match args.first() {
                    Some(a) => first_child_name_end(a),
                    // A block pass alone cannot hold the def.
                    None => Err("Parser::Source::Map"),
                },
            };
            return Some(Align::Plain { start, end });
        }
        // The def is the only statement of a block or def body.
        let s = p.as_statements_node()?;
        if s.body().iter().count() != 1 || n < 2 {
            return None;
        }
        let (owner, _) = &self.stack[n - 2];
        if let Some(d) = owner.as_def_node() {
            if !ALTERNATIVE_ACCESS_MODIFIERS.contains(&d.name().as_slice()) {
                return None;
            }
            return Some(Align::Plain {
                start: owner.location().start() as usize,
                end: Ok(d.name_loc().end() as usize),
            });
        }
        if owner.as_block_node().is_some() && n >= 3 {
            let (call, _) = &self.stack[n - 3];
            let c = call.as_call_node()?;
            if !ALTERNATIVE_ACCESS_MODIFIERS.contains(&c.name().as_slice()) {
                return None;
            }
            return block_of(call).map(|(b, _)| Align::Block(b));
        }
        None
    }

    fn on_block_owner(&mut self, node: &Node<'pr>, blk: Block, body: Option<Node<'pr>>) {
        if implicit_begin(&body).is_none() {
            return;
        }
        let assign = self.assignment(node);
        self.check_body(body, |w, kw| {
            if w.aligned_with_line_break_method(&blk, kw) {
                return None;
            }
            Some(w.with_assignment(node, assign, Align::Block(blk)))
        });
    }

    /// `aligned_with_line_break_method?` for the clause keyword at `kw`.
    fn aligned_with_line_break_method(&self, blk: &Block, kw: usize) -> bool {
        let do_line = self.line(blk.open.0);
        let kw_col = self.col(kw);
        let at = |p: usize| self.line(p) == do_line && self.col(p) == kw_col;
        match blk.send {
            SendLoc::Send { dot, selector } => dot.is_some_and(at) || selector.is_some_and(at),
            SendLoc::Other(start) => at(start),
        }
    }

    /// Checks each `rescue` and `ensure` of the owner's body; `align` gives
    /// the alignment node for a clause keyword (`None`: skip it).
    fn check_body(
        &mut self,
        body: Option<Node<'pr>>,
        align: impl Fn(&Self, usize) -> Option<Align>,
    ) {
        let Some(b) = body.as_ref().and_then(|b| b.as_begin_node()) else {
            return;
        };
        let mut clauses = Vec::new();
        let mut r = b.rescue_clause();
        while let Some(rc) = r {
            let kw = range(&rc.keyword_loc());
            clauses.push((kw, kw.0));
            r = rc.subsequent();
        }
        if let Some(e) = b.ensure_clause() {
            // The Parser `ensure` node starts at the body it wraps.
            let start = b
                .statements()
                .and_then(|s| s.body().iter().next())
                .map(|n| n.location().start() as usize)
                .or_else(|| b.rescue_clause().map(|r| r.keyword_loc().start() as usize))
                .unwrap_or(e.ensure_keyword_loc().start() as usize);
            clauses.push((range(&e.ensure_keyword_loc()), start));
        }
        for (kw, node_start) in clauses {
            if let Some(a) = align(self, kw.0) {
                self.check(a, kw, node_start);
            }
        }
    }

    /// `alignment_location`: its start.
    fn location(&self, align: &Align) -> usize {
        let start = match align {
            Align::Plain { start, .. } => *start,
            Align::Block(b) => b.start,
        };
        if self.cfg.start_of_line {
            return self.first_non_space(start);
        }
        match align {
            Align::Block(b) => self.first_non_space(b.send_end),
            Align::Plain { .. } => start,
        }
    }

    fn check(&mut self, align: Align, kw: Key, node_start: usize) {
        let loc = self.location(&align);
        if self.col(loc) == self.col(kw.0) || self.line(loc) == self.line(kw.0) {
            return;
        }
        let end = match align {
            Align::Plain { end, .. } => end,
            Align::Block(b) => Ok(b.open.1),
        };
        let end = match end {
            Ok(e) => e,
            Err(class) => {
                let (line, column) = self.idx.line_col(node_start);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "NoMethodError".into(),
                    message: format!("undefined method `name' for an instance of {class}"),
                });
                return;
            }
        };
        let (kw_line, kw_col) = self.idx.line_col(kw.0);
        let (loc_line, loc_col) = self.idx.line_col(loc);
        let kw_source = self.file.source.quote(kw.0, kw.1);
        let beginning = self.file.source.quote(loc, end);
        let message_state = Quote::state_of([&kw_source, &beginning], State::FORMATTED_BINARY);
        let message = format!(
            "`{}` at {}, {} is not aligned with `{}` at {}, {}.",
            kw_source.text, kw_line, kw_col, beginning.text, loc_line, loc_col,
        );
        let edits = self.autocorrect(kw.0, loc);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin: kw.0,
            end: kw.1,
            // A block that makes no correction leaves the corrector empty,
            // which makes the offense `:unsupported`.
            correctable: !edits.is_empty(),
            edits,
            ..Offense::default()
        });
    }

    /// The corrector block: replace the keyword's indentation.
    fn autocorrect(&self, kw: usize, loc: usize) -> Vec<Edit> {
        let ls = self.idx.line_start(self.line(kw));
        // `whitespace.source.strip.empty?` (`strip` also drops NULs).
        if !self.src[ls..kw].iter().all(|&b| is_space(b) || b == 0) {
            return vec![];
        }
        let indentation = if self.cfg.tabs {
            // `begins_its_line?`, then the line's own indentation.
            let lls = self.idx.line_start(self.line(loc));
            if !self.src[lls..loc].iter().all(|&b| is_space(b)) {
                return vec![];
            }
            self.src[lls..loc].to_vec()
        } else {
            vec![b' '; self.col(loc)]
        };
        vec![Edit {
            begin: ls,
            end: kw,
            replacement: indentation,
            replacement_json: None,
        }]
    }
}

/// A body that is Prism's implicit `BeginNode` (a body with `rescue` or
/// `ensure`; a `begin` keyword makes it a `kwbegin`, checked on its own).
fn implicit_begin<'pr>(body: &Option<Node<'pr>>) -> Option<ruby_prism::BeginNode<'pr>> {
    body.as_ref()?
        .as_begin_node()
        .filter(|b| b.begin_keyword_loc().is_none())
}

impl<'pr> Visit<'pr> for Walker<'_, '_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let here = self.scope;
        self.enter(&node);
        self.scopes.push(self.scope);
        let statements = node.as_statements_node().is_some();
        self.stack.push((node, here));
        if !statements {
            self.scope = false;
        }
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
        self.scope = self.scopes.pop().unwrap_or(false);
    }

    fn visit_program_node(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_program_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_module_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_singleton_class_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        // A `kwbegin` is a wrapper; a `rescue`/`ensure` body is not.
        let plain = node.rescue_clause().is_none() && node.ensure_clause().is_none();
        self.scope = node.begin_keyword_loc().is_some() && plain && self.here();
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'pr>) {
        self.scope = self.here();
        ruby_prism::visit_parentheses_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let here = self.here();
        self.scope =
            here && super::util::ParserEq::for_file(self.file).condition_is_branch(&node.as_node());
        self.visit(&node.predicate());
        self.scope = here;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.scope = here;
            match s.as_else_node() {
                Some(e) => {
                    if let Some(st) = e.statements() {
                        self.visit_statements_node(&st);
                    }
                }
                None => self.visit(&s),
            }
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        let here = self.here();
        self.scope =
            here && super::util::ParserEq::for_file(self.file).condition_is_branch(&node.as_node());
        self.visit(&node.predicate());
        self.scope = here;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(e) = node.else_clause() {
            self.scope = here;
            if let Some(st) = e.statements() {
                self.visit_statements_node(&st);
            }
        }
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let here = self.here();
        let ctor = is_class_constructor_send(node);
        if let Some(r) = node.receiver() {
            self.scope = ctor;
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.scope = ctor;
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            self.scope = if b.as_block_node().is_some() {
                here || ctor
            } else {
                ctor
            };
            self.visit(&b);
        }
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        let here = self.here();
        if let Some(p) = node.parameters() {
            self.scope = false;
            self.visit(&p);
        }
        if let Some(b) = node.body() {
            self.scope = here;
            self.visit(&b);
        }
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        let here = self.here();
        if let Some(p) = node.parameters() {
            self.scope = false;
            self.visit(&p);
        }
        if let Some(b) = node.body() {
            self.scope = here;
            self.visit(&b);
        }
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let here = self.here();
        if let Some(a) = node.arguments() {
            self.scope = false;
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            self.scope = b.as_block_node().is_some() && here;
            self.visit(&b);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        // The block is visited without `visit`: its body reads `here` of
        // the super node, which is what it should get.
        ruby_prism::visit_forwarding_super_node(self, node);
    }
}
