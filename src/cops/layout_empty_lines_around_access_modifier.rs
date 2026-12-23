//! `Layout/EmptyLinesAroundAccessModifier`, matched on Prism's AST.
//!
//! A port of upstream's cop (rubocop 1.92.3), quirks included:
//!
//! * Upstream keeps the first line of the last `class`/`module`/`sclass`
//!   and of the last block it *entered* (Parser preorder) in instance
//!   variables that are never reset, so a modifier after a nested class or
//!   block is measured against that node, not against its own scope. The
//!   visitor updates the same state at the same points (a block before its
//!   call's receiver and arguments; a lambda, `super do`/`zsuper do` too).
//! * A modifier is `bare_access_modifier?` (`(send nil? {:public :protected
//!   :private :module_function})` in macro scope) without a literal block.
//!   Macro scope is tracked down the tree with the Parser shape (root,
//!   `class`/`module`/`sclass` and class constructors set it;
//!   `begin`/`kwbegin`/blocks/`if` branches pass it on). Modifiers are
//!   checked where they are statements, arguments of a class constructor,
//!   or the superclass / `class << private` expression slot (Parser children
//!   of `class`/`sclass`, so in macro scope; their right sibling is the
//!   body).
//! * `previous_line_ignoring_comments` reads `processed_source[0..line - 2]`,
//!   which for line 1 is the whole file (`[0..-1]`).
//! * `node.parent.children.first != node` compares Parser nodes
//!   structurally, so another bare `private` there counts as the node.
//! * `processed_source[line].blank?` past the last line (a modifier on the
//!   file's last line, or the line before `__END__`) raises `NoMethodError`,
//!   and so does `inside_block?` for a modifier that is the whole file
//!   (`node.parent` is `nil`); both are reported as cop errors, at the
//!   node, with no offense, as `Commissioner` does.
//! * `only_before` removes one character at the start of the blank line
//!   after the modifier (a space when the line holds only whitespace).

use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::{LineIndex, SourceFile};
use ruby_prism::{
    BeginNode, BlockNode, CallNode, ClassNode, ElseNode, ForwardingSuperNode, IfNode, LambdaNode,
    ModuleNode, Node, ParenthesesNode, ProgramNode, SingletonClassNode, StatementsNode, SuperNode,
    UnlessNode, Visit,
};

pub const COP_NAME: &str = "Layout/EmptyLinesAroundAccessModifier";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundAccessModifier),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, real repos (own and default config), EnforcedStyle only_before and Layout/EmptyLinesAroundBlockBody empty_lines / disabled variants, TargetRubyVersion 3.4, ISO-8859-1 and Shift_JIS fixtures (LF and CRLF), difftest -a/-A on repos and specs. Upstream's stale class/block line state, structural node comparison, one-character blank-line removal and `NoMethodError`s reproduced.",
};

const MSG_AFTER: &str = "Keep a blank line after `%s`.";
const MSG_BEFORE_AND_AFTER: &str = "Keep a blank line before and after `%s`.";
const MSG_BEFORE_FOR_ONLY_BEFORE: &str = "Keep a blank line before `%s`.";
const MSG_AFTER_FOR_ONLY_BEFORE: &str = "Remove a blank line after `%s`.";

const NIL_BLANK: &str = "undefined method `blank?' for nil";
const NIL_ANY_BLOCK: &str = "undefined method `any_block_type?' for nil";

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyLinesAroundAccessModifier;

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    only_before: bool,
    /// `config.for_enabled_cop('Layout/EmptyLinesAroundBlockBody')['EnforcedStyle']`.
    block_body_style: Option<String>,
}

impl super::NativeCop for EmptyLinesAroundAccessModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let only_before = match cop_config.str("EnforcedStyle") {
            Some("around") => false,
            Some("only_before") => true,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let block_cop = "Layout/EmptyLinesAroundBlockBody";
        let block_body_style = if config.cop_enabled_in_config(block_cop) {
            config
                .for_cop_owned(block_cop)
                .str("EnforcedStyle")
                .map(str::to_string)
        } else {
            None
        };
        Ok(Box::new(Settings {
            only_before,
            block_body_style,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // Every candidate (and every error) is a bare access modifier call:
        // a file without one has nothing to walk for. The walk itself keeps
        // scope state across enter/leave hooks and stays as it is.
        let index = file.nodes();
        if !index
            .ids_of(super::nodes::Kind::CallNode)
            .iter()
            .any(|&id| bare_call(index.node(id)).is_some())
        {
            return vec![];
        }
        let src = file.source;
        let idx = src.line_index();
        let enabled = |line0: usize| file.enabled_line(COP_NAME, line0);
        let mut c = Checker {
            eq: super::util::ParserEq::for_file(file),
            src,
            raw: &src.raw,
            idx,
            cfg: self,
            lines_len: lines_len(file),
            enabled: &enabled,
            class_first_line: None,
            class_last_line: None,
            block_line: None,
            scope: true,
            stack: Vec::new(),
            owner: Owner::Other,
            paren_in_block: false,
            offenses: Vec::new(),
            errors: Vec::new(),
        };
        c.visit(&file.parse.node());
        for (begin, message) in c.errors {
            let (line, column) = idx.line_col(begin);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: message.into(),
            });
        }
        c.offenses
    }
}

/// `processed_source.lines.size`: `Buffer#source_lines`, cut at the first
/// `__END__` line at or after the last token's line when there is one.
fn lines_len(file: &super::FileContext<'_>) -> usize {
    let src = file.source;
    let all = src.line_count();
    if !src.raw.windows(7).any(|w| w == b"__END__") {
        return all;
    }
    if !(0..all).any(|ix| src.line_bytes(ix).as_ref() == b"__END__") {
        return all;
    }
    let tokens = file.tokens();
    let last = tokens.as_slice().last().map_or(all, |t| tokens.line(t));
    (last..all)
        .find(|&ix| src.line_bytes(ix).as_ref() == b"__END__")
        .unwrap_or(all)
}

/// What upstream's `node.right_sibling` is, as far as the cop asks.
#[derive(Debug, Clone, Copy)]
struct Sib {
    /// 1-based `loc.line`.
    line: usize,
    /// `send_type? && bare_access_modifier?`.
    bare: bool,
}

/// The modifier's Parser parent.
#[derive(Debug, Clone, Copy)]
enum Parent {
    /// The modifier is the whole file (`node.parent` is `nil`).
    Root,
    /// A `begin` (several statements, or parentheses).
    Begin {
        /// Its parent is a block.
        grand_block: bool,
        /// `children.first == node` (structurally).
        first_eq: bool,
        /// `children.last == node` (structurally).
        last_eq: bool,
    },
    /// A block, of which the modifier is the body.
    Block,
    /// Anything else (`class`, `kwbegin`, `if`, a class constructor send).
    Other,
}

/// Who owns the statements visited next (set just before visiting them).
#[derive(Debug, Clone, Copy)]
enum Owner {
    /// Not a macro scope, or nothing that matters.
    Other,
    /// The program.
    Root,
    /// A block or lambda body.
    Block,
    /// A `class`/`module`/`sclass` body.
    ClassLike,
    /// An `if` branch, with the Parser node after it in the `if`.
    Branch(Option<Sib>),
    /// The statements of a `kwbegin` (its children, however many).
    KwBegin,
    /// The statements of parentheses (a `begin`'s children).
    Paren { grand_block: bool },
}

/// One bare access modifier, with its Parser surroundings.
struct Cand {
    start: usize,
    end: usize,
    /// `loc.selector.source`.
    selector: String,
    /// `special_modifier?`: the source is exactly `private` or `protected`.
    special: bool,
    parent: Parent,
    right: Option<Sib>,
}

/// An upstream exception: `NoMethodError` with this message.
type Raise = &'static str;

struct Checker<'a> {
    /// Parser node equality, for conditions ([`super::util::ParserEq::condition_is_branch`]).
    eq: super::util::ParserEq<'a>,
    src: &'a SourceFile,
    raw: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    lines_len: usize,
    enabled: &'a dyn Fn(usize) -> bool,
    class_first_line: Option<usize>,
    class_last_line: Option<usize>,
    block_line: Option<usize>,
    /// `in_macro_scope?` for a Parser node at the position being visited.
    scope: bool,
    stack: Vec<bool>,
    owner: Owner,
    /// The parentheses visited next are the body of a block.
    paren_in_block: bool,
    offenses: Vec<Offense>,
    errors: Vec<(usize, Raise)>,
}

/// `(send nil? {:public :protected :private :module_function})`, not a
/// block's send: a receiverless call with no arguments and no block.
fn bare_call<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.receiver().is_some() || call.arguments().is_some() || call.block().is_some() {
        return None;
    }
    matches!(
        call.name().as_slice(),
        b"public" | b"protected" | b"private" | b"module_function"
    )
    .then_some(call)
}

/// Whether `node` is, as a Parser node, equal to `(send nil :name)`.
fn equals_bare(node: &Node<'_>, name: &[u8]) -> bool {
    bare_call(node).is_some_and(|c| c.name().as_slice() == name)
}

/// `(send #global_const?({:Class :Module :Struct}) :new ...)` or
/// `(send #global_const?(:Data) :define ...)`.
fn class_constructor_call(call: &CallNode<'_>) -> bool {
    if call.is_safe_navigation() {
        return false;
    }
    let Some(recv) = call.receiver() else {
        return false;
    };
    let cname: &[u8] = if let Some(c) = recv.as_constant_read_node() {
        c.name().as_slice()
    } else if let Some(c) = recv.as_constant_path_node() {
        if c.parent().is_some() {
            return false;
        }
        match c.name() {
            Some(n) => n.as_slice(),
            None => return false,
        }
    } else {
        return false;
    };
    match call.name().as_slice() {
        b"new" => matches!(cname, b"Class" | b"Module" | b"Struct"),
        b"define" => cname == b"Data",
        _ => false,
    }
}

/// Ruby's `String#blank?` (`empty? || lstrip.empty?`).
fn blank(line: &[u8]) -> bool {
    line.iter()
        .all(|&b| matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' '))
}

/// `comment_line?`: `/^\s*#/`.
fn comment_line(line: &[u8]) -> bool {
    line.iter()
        .find(|&&b| !matches!(b, b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' '))
        == Some(&b'#')
}

impl<'a> Checker<'a> {
    fn line1(&self, byte: usize) -> usize {
        self.idx.line_of(byte) + 1
    }

    /// `processed_source[ix]` (0-based), `None` past its lines.
    fn line(&self, ix: usize) -> Option<std::borrow::Cow<'a, [u8]>> {
        (ix < self.lines_len).then(|| self.src.line_bytes(ix))
    }

    fn sib(&self, node: &Node<'_>) -> Sib {
        Sib {
            line: self.line1(node.location().start() as usize),
            bare: bare_call(node).is_some(),
        }
    }

    /// The Parser node for a branch's statements: the statement, a `begin`
    /// of them (whose line is the first one's), or `nil`.
    fn body_sib(&self, st: Option<StatementsNode<'_>>) -> Option<Sib> {
        let st = st?;
        let body = st.body();
        let first = body.iter().next()?;
        let mut s = self.sib(&first);
        if body.len() > 1 {
            s.bare = false;
        }
        Some(s)
    }

    /// The Parser node after a class's superclass or an `sclass`'s
    /// expression: its body (a statement, a `begin`, a `rescue`/`ensure`).
    fn class_body_sib(&self, body: Option<Node<'_>>) -> Option<Sib> {
        let b = body?;
        if let Some(st) = b.as_statements_node() {
            return self.body_sib(Some(st));
        }
        // Prism's implicit `begin` starts at the `class` keyword; Parser's
        // `rescue`/`ensure` starts at the first statement, or else at the
        // `rescue` (then `ensure`) keyword.
        let start = b.as_begin_node().and_then(|bn| {
            bn.statements()
                .and_then(|st| st.body().iter().next())
                .map(|n| n.location())
                .or_else(|| bn.rescue_clause().map(|r| r.location()))
                .or_else(|| bn.ensure_clause().map(|e| e.location()))
        });
        let start = start.unwrap_or_else(|| b.location()).start() as usize;
        Some(Sib {
            line: self.line1(start),
            bare: false,
        })
    }

    fn block_start(&self, line: usize) -> bool {
        self.block_line.is_some_and(|b| line == b + 1)
    }

    fn class_def(&self, line: usize) -> bool {
        self.class_first_line.is_some_and(|c| line == c + 1)
    }

    fn body_end(&self, line: usize) -> bool {
        self.class_last_line.is_some_and(|l| line + 1 == l)
    }

    /// `previous_line_empty?(send_line)`.
    fn previous_line_empty(&self, send_line: usize) -> bool {
        // `processed_source[0..(send_line - 2)]`: everything for line 1.
        let hi = if send_line >= 2 {
            send_line - 1
        } else {
            self.lines_len
        };
        let hi = hi.min(self.lines_len);
        let prev = (0..hi).rev().find_map(|ix| {
            let l = self.src.line_bytes(ix);
            (!comment_line(&l)).then_some(l)
        });
        let Some(prev) = prev else {
            return true;
        };
        self.block_start(send_line) || self.class_def(send_line) || blank(&prev)
    }

    /// `next_line_empty?(last_send_line)`.
    fn next_line_empty(&self, last_line: usize) -> Result<bool, Raise> {
        if self.body_end(last_line) {
            return Ok(true);
        }
        Ok(blank(&self.line(last_line).ok_or(NIL_BLANK)?))
    }

    fn inside_block(&self, c: &Cand) -> Result<bool, Raise> {
        match c.parent {
            Parent::Root => Err(NIL_ANY_BLOCK),
            Parent::Begin { grand_block, .. } => Ok(grand_block),
            Parent::Block => Ok(true),
            Parent::Other => Ok(false),
        }
    }

    fn block_body_style(&self, style: &str) -> bool {
        self.cfg.block_body_style.as_deref() == Some(style)
    }

    /// `removable_blank_line_after?`.
    fn removable_blank_line_after(&self, c: &Cand, last_line: usize) -> Result<bool, Raise> {
        // `followed_by_access_modifier?`
        if c.right.is_some_and(|s| s.bare) {
            return Ok(false);
        }
        // `trailing_in_block_with_empty_lines?`
        if !matches!(c.parent, Parent::Root)
            && self.inside_block(c)?
            && c.right.is_none()
            && self.block_body_style("empty_lines")
        {
            return Ok(false);
        }
        // `next_line_blank_and_exists?`
        if !blank(&self.line(last_line).ok_or(NIL_BLANK)?) {
            return Ok(false);
        }
        Ok((last_line..self.lines_len).any(|ix| !blank(&self.src.line_bytes(ix))))
    }

    /// The end of the 0-based line `l0` as `range_by_whole_lines` reaches
    /// it: before the line break and the CR `chomp!` drops.
    fn line_end(&self, l0: usize) -> usize {
        let start = self.idx.line_start(l0);
        let mut end = if l0 + 1 < self.idx.line_count() {
            let e = self.idx.line_start(l0 + 1) - 1;
            if e > start && self.raw[e - 1] == b'\r' {
                e - 1
            } else {
                e
            }
        } else {
            self.raw.len()
        };
        if end > start && self.raw[end - 1] == b'\r' {
            end -= 1;
        }
        end
    }

    /// `on_send` for a bare access modifier; `Err` where upstream raises.
    fn check(&mut self, c: Cand) {
        if let Err(e) = self.check_inner(&c) {
            self.errors.push((c.start, e));
        }
    }

    fn check_inner(&mut self, c: &Cand) -> Result<(), Raise> {
        let first_line = self.line1(c.start);
        let last_line = self.line1(c.end);
        if c.right.is_some_and(|s| s.line == first_line) {
            return Ok(());
        }
        // `expected_empty_lines?`
        if self.cfg.only_before {
            let denied = c.special && self.removable_blank_line_after(c, last_line)?;
            if !denied && self.previous_line_empty(first_line) {
                return Ok(());
            }
        } else if self.previous_line_empty(first_line) && self.next_line_empty(last_line)? {
            return Ok(());
        }
        let template = if self.cfg.only_before {
            if self.removable_blank_line_after(c, last_line)? {
                MSG_AFTER_FOR_ONLY_BEFORE
            } else {
                MSG_BEFORE_FOR_ONLY_BEFORE
            }
        } else if self.block_start(first_line) || self.class_def(first_line) {
            MSG_AFTER
        } else {
            MSG_BEFORE_AND_AFTER
        };
        let message = template.replace("%s", &c.selector);

        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: c.start,
            end: c.end,
            correctable: true,
            ..Default::default()
        };
        if (self.enabled)(first_line - 1) {
            let corrector = self.correction(c, first_line, last_line)?;
            offense.correctable = !corrector.is_empty();
            if offense.correctable {
                offense.corrector = Some(corrector);
            }
        }
        self.offenses.push(offense);
        Ok(())
    }

    /// The corrector block.
    fn correction(
        &self,
        c: &Cand,
        first_line: usize,
        last_line: usize,
    ) -> Result<Corrector, Raise> {
        let mut corrector = Corrector::new(self.raw.len());
        // `range_by_whole_lines(node.source_range)`
        let line_begin = self.idx.line_start(first_line - 1);
        let line_end = self.line_end(last_line - 1);
        let no_empty = self.block_body_style("no_empty_lines");

        // `should_insert_line_before?`
        let before = if self.previous_line_empty(first_line) {
            false
        } else if !(self.inside_block(c)? && no_empty) {
            true
        } else {
            match c.parent {
                Parent::Begin { first_eq, .. } => !first_eq,
                _ => true,
            }
        };
        if before {
            // `insert_before(line, ...)` on the whole-line range, which a
            // removal of that line swallows (a `ClobberingError` upstream).
            let _ = corrector.insert_before(line_begin, line_end, "\n");
        }

        // `correct_next_line_if_denied_style`: `should_insert_line_after?`
        let after = if !(self.inside_block(c)? && no_empty) {
            true
        } else {
            match c.parent {
                Parent::Begin { last_eq, .. } => !last_eq,
                // The block's last child is its body: the node.
                _ => false,
            }
        };
        if !after {
            return Ok(corrector);
        }
        if self.cfg.only_before {
            if self.removable_blank_line_after(c, last_line)? {
                // `source_range(buffer, node.last_line + 1, 0)`: one character.
                let b = self.idx.line_start(last_line);
                let e = if self.raw[b] == b'\r' && self.raw.get(b + 1) == Some(&b'\n') {
                    b + 2
                } else {
                    b + 1
                };
                let _ = corrector.remove(b, e);
            }
        } else if !self.next_line_empty(last_line)? {
            let _ = corrector.insert_after(line_begin, line_end, "\n");
        }
        Ok(corrector)
    }

    fn candidate(&self, call: &CallNode<'_>, parent: Parent, right: Option<Sib>) -> Cand {
        let l = call.location();
        let (start, end) = (l.start() as usize, l.end() as usize);
        let text = &self.raw[start..end];
        Cand {
            start,
            end,
            selector: call
                .message_loc()
                .map(|m| String::from_utf8_lossy(m.as_slice()).into_owned())
                .unwrap_or_default(),
            special: text == b"private" || text == b"protected",
            parent,
            right,
        }
    }

    /// Statements owned by `owner`, checked and visited in order.
    fn statements(&mut self, items: &[Node<'_>], owner: Owner) {
        let n = items.len();
        let direct = matches!(owner, Owner::KwBegin | Owner::Paren { .. });
        for (i, child) in items.iter().enumerate() {
            if self.scope
                && let Some(call) = bare_call(child)
            {
                let name = call.name().as_slice();
                let begin = |grand_block| Parent::Begin {
                    grand_block,
                    first_eq: equals_bare(&items[0], name),
                    last_eq: equals_bare(&items[n - 1], name),
                };
                let parent = match owner {
                    Owner::Paren { grand_block } => begin(grand_block),
                    Owner::KwBegin => Parent::Other,
                    _ if n >= 2 => begin(matches!(owner, Owner::Block)),
                    Owner::Root => Parent::Root,
                    Owner::Block => Parent::Block,
                    _ => Parent::Other,
                };
                let right = if i + 1 < n {
                    Some(self.sib(&items[i + 1]))
                } else if direct || n >= 2 {
                    None
                } else if let Owner::Branch(after) = owner {
                    after
                } else {
                    None
                };
                let cand = self.candidate(&call, parent, right);
                self.check(cand);
            }
            if child.as_parentheses_node().is_some() {
                self.paren_in_block = matches!(owner, Owner::Block) && n == 1;
            }
            self.visit(child);
            self.paren_in_block = false;
        }
    }

    /// Visits an `if`'s condition, in macro scope `scope`. `right` is the
    /// Parser node after it in the `if`.
    fn condition(&mut self, node: &Node<'_>, scope: bool, right: Option<Sib>) {
        self.scope = scope;
        if scope && let Some(call) = bare_call(node) {
            let cand = self.candidate(&call, Parent::Other, right);
            self.check(cand);
        }
        self.visit(node);
    }

    /// Visits a body owned by `owner`.
    fn body(&mut self, node: &Node<'_>, owner: Owner) {
        if node.as_statements_node().is_some() {
            self.owner = owner;
        }
        self.visit(node);
    }

    fn on_block(&mut self, start: usize) {
        self.block_line = Some(self.line1(start));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(self.scope);
        self.scope = match node {
            // Transparent, Parser wrappers, or handled by their own visit.
            Node::ProgramNode { .. }
            | Node::StatementsNode { .. }
            | Node::ElseNode { .. }
            | Node::ParenthesesNode { .. }
            | Node::EmbeddedStatementsNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::BlockNode { .. }
            | Node::BeginNode { .. }
            | Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::CallNode { .. }
            | Node::SuperNode { .. }
            | Node::ForwardingSuperNode { .. }
            | Node::LambdaNode { .. } => self.scope,
            Node::ClassNode { .. } | Node::ModuleNode { .. } | Node::SingletonClassNode { .. } => {
                true
            }
            _ => false,
        };
    }

    fn visit_branch_node_leave(&mut self) {
        self.scope = self.stack.pop().unwrap_or(true);
    }

    fn visit_program_node(&mut self, node: &ProgramNode<'pr>) {
        self.owner = Owner::Root;
        self.visit_statements_node(&node.statements());
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let owner = std::mem::replace(&mut self.owner, Owner::Other);
        let items: Vec<Node<'pr>> = node.body().iter().collect();
        self.statements(&items, owner);
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        let l = node.location();
        self.class_first_line = Some(match node.superclass() {
            Some(s) => self.line1(s.location().start() as usize),
            None => self.line1(l.start() as usize),
        });
        self.class_last_line = Some(self.line1(l.end() as usize));
        self.visit(&node.constant_path());
        if let Some(s) = node.superclass() {
            // `class A < private`: the superclass slot is in macro scope.
            if let Some(call) = bare_call(&s) {
                let right = self.class_body_sib(node.body());
                let cand = self.candidate(&call, Parent::Other, right);
                self.check(cand);
            }
            self.visit(&s);
        }
        if let Some(b) = node.body() {
            self.body(&b, Owner::ClassLike);
        }
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        let l = node.location();
        self.class_first_line = Some(self.line1(l.start() as usize));
        self.class_last_line = Some(self.line1(l.end() as usize));
        self.visit(&node.constant_path());
        if let Some(b) = node.body() {
            self.body(&b, Owner::ClassLike);
        }
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        let l = node.location();
        let e = node.expression();
        self.class_first_line = Some(self.line1(e.location().start() as usize));
        self.class_last_line = Some(self.line1(l.end() as usize));
        // `class << private`: the expression slot is in macro scope.
        if let Some(call) = bare_call(&e) {
            let right = self.class_body_sib(node.body());
            let cand = self.candidate(&call, Parent::Other, right);
            self.check(cand);
        }
        self.visit(&e);
        if let Some(b) = node.body() {
            self.body(&b, Owner::ClassLike);
        }
    }

    fn visit_parentheses_node(&mut self, node: &ParenthesesNode<'pr>) {
        let grand_block = std::mem::take(&mut self.paren_in_block);
        let Some(b) = node.body() else {
            return;
        };
        let owner = Owner::Paren { grand_block };
        if b.as_statements_node().is_some() {
            self.body(&b, owner);
        } else {
            self.statements(&[b], owner);
        }
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        let own = self.scope;
        let plain = node.rescue_clause().is_none() && node.ensure_clause().is_none();
        if let Some(st) = node.statements() {
            if plain {
                self.owner = Owner::KwBegin;
            } else {
                self.scope = false;
            }
            self.visit_statements_node(&st);
        }
        self.scope = false;
        if let Some(r) = node.rescue_clause() {
            self.visit_rescue_node(&r);
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(e) = node.ensure_clause() {
            self.visit_ensure_node(&e);
        }
        self.scope = own;
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        let own = self.scope;
        let is_branch = own && self.eq.condition_is_branch(&node.as_node());
        let right = self.body_sib(node.statements());
        self.condition(&node.predicate(), is_branch, right);
        self.scope = own;
        let after = match node.subsequent() {
            None => None,
            Some(s) => match s.as_else_node() {
                Some(e) => self.body_sib(e.statements()),
                None => Some(Sib {
                    line: self.line1(s.location().start() as usize),
                    bare: false,
                }),
            },
        };
        if let Some(s) = node.statements() {
            self.owner = Owner::Branch(after);
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit(&s);
        }
        self.scope = own;
    }

    fn visit_else_node(&mut self, node: &ElseNode<'pr>) {
        // An `if`'s else branch is its last child; elsewhere scope is off.
        if let Some(s) = node.statements() {
            self.owner = Owner::Branch(None);
            self.visit_statements_node(&s);
        }
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        let own = self.scope;
        let is_branch = own && self.eq.condition_is_branch(&node.as_node());
        let right = self.body_sib(node.else_clause().and_then(|e| e.statements()));
        self.condition(&node.predicate(), is_branch, right);
        self.scope = own;
        // Parser: `(if cond else_body body)`, visited in that order.
        if let Some(e) = node.else_clause()
            && let Some(s) = e.statements()
        {
            self.owner = Owner::Branch(self.body_sib(node.statements()));
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.statements() {
            self.owner = Owner::Branch(None);
            self.visit_statements_node(&s);
        }
        self.scope = own;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let own = self.scope;
        let block = node.block();
        if block.as_ref().is_some_and(|b| b.as_block_node().is_some()) {
            self.on_block(node.location().start() as usize);
        }
        // The send's children are in macro scope when it is a class
        // constructor; so is the body of its block.
        let ctor = class_constructor_call(node);
        self.scope = ctor;
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            let args: Vec<Node<'pr>> = a.arguments().iter().collect();
            for (i, arg) in args.iter().enumerate() {
                if ctor && let Some(call) = bare_call(arg) {
                    let right = match args.get(i + 1) {
                        Some(n) => Some(self.sib(n)),
                        None => block
                            .as_ref()
                            .filter(|b| b.as_block_argument_node().is_some())
                            .map(|b| self.sib(b)),
                    };
                    let cand = self.candidate(&call, Parent::Other, right);
                    self.check(cand);
                }
                self.visit(arg);
            }
        }
        if let Some(b) = block {
            if b.as_block_node().is_some() {
                self.scope = ctor || own;
            }
            self.visit(&b);
        }
        self.scope = own;
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        let own = self.scope;
        if let Some(p) = node.parameters() {
            self.scope = false;
            self.visit(&p);
        }
        self.scope = own;
        if let Some(b) = node.body() {
            self.body(&b, Owner::Block);
        }
        self.scope = own;
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let own = self.scope;
        let block = node.block();
        if block.as_ref().is_some_and(|b| b.as_block_node().is_some()) {
            self.on_block(node.location().start() as usize);
        }
        self.scope = false;
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = block {
            if b.as_block_node().is_some() {
                self.scope = own;
            }
            self.visit(&b);
        }
        self.scope = own;
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            self.on_block(node.location().start() as usize);
            self.visit_block_node(&b);
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.on_block(node.location().start() as usize);
        let own = self.scope;
        if let Some(p) = node.parameters() {
            self.scope = false;
            self.visit(&p);
        }
        self.scope = own;
        if let Some(b) = node.body() {
            self.body(&b, Owner::Block);
        }
        self.scope = own;
    }
}

#[cfg(test)]
mod tests;
