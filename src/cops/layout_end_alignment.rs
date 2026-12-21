//! `Layout/EndAlignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `CheckAssignment`,
//! `EndKeywordAlignment`, `AlignmentCorrector.align_end`) needs no tokens.
//! What it needs from the Parser AST, reconstructed here in one pre-order
//! walk (ancestors are always entered before the nodes they affect):
//!
//! * the checked nodes: `if`/`unless` with an `end` (not ternaries, modifiers
//!   or `elsif`, which has no `end` in Parser though Prism gives it one),
//!   `while`/`until` with an `end` (not `begin ... end while`, Parser's
//!   `while_post`), `case`, `case ... in`, `class`, `sclass`, `module`;
//! * `leading_node` of every assignment's right-hand side and of every
//!   send's last argument (Parser arguments: Prism's arguments plus a `&blk`
//!   block argument): the receiver chain (a call with a literal block is
//!   Parser's `block`, whose `send_node` is the call), then the first child
//!   of `(...)`, `||`, `&&`. The node it reaches is claimed by that
//!   assignment or send (`check_asgn_alignment`, then `ignore_node`), and the
//!   same assignment or send is what `assignment_or_method_call` finds for
//!   the `variable` correction: no other ancestor can lead to the same node.
//!   The sends include the hidden `a[i]` send of `a[i] += x` and of
//!   `a[i], b = ...`, and exclude the `=~` of `/(?<n>.)/ =~ s`
//!   (`match_with_lvasgn`);
//! * `node.argument?` for `case`: a direct argument of a `send` (not a
//!   `csend`);
//! * `node.parent&.assignment?` for `class`/`sclass`/`module`: the value of
//!   a write node.

use super::nodes::Kind;
use super::util::alignment_corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use crate::source::LineIndex;
use ruby_prism::{Location, Node};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/EndAlignment";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Keyword,
    Variable,
    StartOfLine,
}

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    style: Style,
    /// `Layout/IndentationStyle: tabs`: `align_end` indents with one tab
    /// per column.
    tabs: bool,
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EndAlignment),
    notes: "zero diffs incl. -a/-A: spec corpus, 5 repos src/default, rubocop spec suite, EnforcedStyleAlignWith keyword/variable/start_of_line at 2.7 and 3.4 on rails/discourse/sinatra (and -a/-A under each style on all repos), Severity, IndentationStyle tabs, AutoCorrect false; adversarial (if/unless/while/until/case/case-in/class/sclass/module ends, every assignment form incl. op/or/and/masgn/index/attr/csend, send args, endless def, _1/it, CRLF, BOM incl. upstream's infinite loop under variable, UTF-8, Latin-1, Shift_JIS, binary with raw-byte messages incl. upstream's emacs/clang/simple formatter crash, heredocs, __END__, directives). A Latin-1 file whose high bytes precede the keyword never terminates under keyword -a, like upstream (each pass re-encodes the file). No config goes to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EndAlignment;

impl super::NativeCop for EndAlignment {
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
        let style = match cop_config.str("EnforcedStyleAlignWith") {
            Some("keyword") => Style::Keyword,
            Some("variable") => Style::Variable,
            Some("start_of_line") => Style::StartOfLine,
            _ => {
                return Err(format!(
                    "unsupported EnforcedStyleAlignWith {:?}",
                    cop_config.get("EnforcedStyleAlignWith").map(|v| v.to_s())
                ));
            }
        };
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
        let mut w = Walker {
            source: file.source,
            src: &file.source.raw,
            idx: file.source.line_index(),
            cfg: self,
            outer: HashMap::new(),
            case_arg: HashMap::new(),
            asgn_parent: HashSet::new(),
            match_calls: HashSet::new(),
            offenses: Vec::new(),
        };
        // The old walk's `visit_branch_node_enter`: the nodes it entered of
        // every kind `enter` acts on, in preorder.
        let nodes = file.nodes();
        for id in nodes.ids_of_any(WALKED) {
            if nodes.entered(id) {
                w.enter(nodes.node(id));
            }
        }
        w.offenses
    }
}

/// The kinds [`Walker::enter`] acts on: Parser's assignments
/// ([`assignment_value`]), `match_with_lvasgn`, sends, the hidden index
/// sends and the checked nodes ([`target`]).
const WALKED: &[Kind] = &[
    Kind::LocalVariableWriteNode,
    Kind::InstanceVariableWriteNode,
    Kind::ClassVariableWriteNode,
    Kind::GlobalVariableWriteNode,
    Kind::ConstantWriteNode,
    Kind::ConstantPathWriteNode,
    Kind::MultiWriteNode,
    Kind::LocalVariableOperatorWriteNode,
    Kind::LocalVariableOrWriteNode,
    Kind::LocalVariableAndWriteNode,
    Kind::InstanceVariableOperatorWriteNode,
    Kind::InstanceVariableOrWriteNode,
    Kind::InstanceVariableAndWriteNode,
    Kind::ClassVariableOperatorWriteNode,
    Kind::ClassVariableOrWriteNode,
    Kind::ClassVariableAndWriteNode,
    Kind::GlobalVariableOperatorWriteNode,
    Kind::GlobalVariableOrWriteNode,
    Kind::GlobalVariableAndWriteNode,
    Kind::ConstantOperatorWriteNode,
    Kind::ConstantOrWriteNode,
    Kind::ConstantAndWriteNode,
    Kind::ConstantPathOperatorWriteNode,
    Kind::ConstantPathOrWriteNode,
    Kind::ConstantPathAndWriteNode,
    Kind::CallOperatorWriteNode,
    Kind::CallOrWriteNode,
    Kind::CallAndWriteNode,
    Kind::IndexOperatorWriteNode,
    Kind::IndexOrWriteNode,
    Kind::IndexAndWriteNode,
    Kind::MatchWriteNode,
    Kind::CallNode,
    Kind::IndexTargetNode,
    Kind::IfNode,
    Kind::UnlessNode,
    Kind::WhileNode,
    Kind::UntilNode,
    Kind::CaseNode,
    Kind::CaseMatchNode,
    Kind::ClassNode,
    Kind::SingletonClassNode,
    Kind::ModuleNode,
];

/// A node's identity: its byte range (unique among the node kinds keyed).
type Key = (usize, usize);

fn key(n: &Node<'_>) -> Key {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn range(l: &Location<'_>) -> Key {
    (l.start() as usize, l.end() as usize)
}

/// `leading_node(rhs)`: the receiver chain's head, then the first child of
/// any `begin` / `or` / `and`.
fn leading<'pr>(rhs: Option<Node<'pr>>) -> Option<Node<'pr>> {
    let mut cur = rhs;
    while let Some(c) = cur.as_ref().and_then(|n| n.as_call_node()) {
        cur = c.receiver();
    }
    loop {
        let n = cur.as_ref()?;
        if let Some(p) = n.as_parentheses_node() {
            cur = match p.body() {
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().next(),
                    None => Some(b),
                },
                None => None,
            };
        } else if let Some(o) = n.as_or_node() {
            cur = Some(o.left());
        } else if let Some(a) = n.as_and_node() {
            cur = Some(a.left());
        } else {
            return cur;
        }
    }
}

/// A node the cop checks, with the parts it looks at.
struct Target {
    key: Key,
    /// `loc.keyword`.
    kw: Key,
    /// `loc.end`.
    end: Key,
    case: bool,
    class: bool,
}

fn target(n: &Node<'_>) -> Option<Target> {
    let mk = |kw: Location<'_>, end: Location<'_>, case: bool, class: bool| Target {
        key: key(n),
        kw: range(&kw),
        end: range(&end),
        case,
        class,
    };
    if let Some(i) = n.as_if_node() {
        let kw = i.if_keyword_loc()?;
        if kw.as_slice() == b"elsif" {
            return None;
        }
        return Some(mk(kw, i.end_keyword_loc()?, false, false));
    }
    if let Some(u) = n.as_unless_node() {
        return Some(mk(
            u.unless_keyword_loc(),
            u.end_keyword_loc()?,
            false,
            false,
        ));
    }
    if let Some(w) = n.as_while_node() {
        if w.is_begin_modifier() {
            return None;
        }
        return Some(mk(
            w.while_keyword_loc(),
            w.end_keyword_loc()?,
            false,
            false,
        ));
    }
    if let Some(u) = n.as_until_node() {
        if u.is_begin_modifier() {
            return None;
        }
        return Some(mk(
            u.until_keyword_loc(),
            u.end_keyword_loc()?,
            false,
            false,
        ));
    }
    if let Some(c) = n.as_case_node() {
        return Some(mk(c.case_keyword_loc(), c.end_keyword_loc(), true, false));
    }
    if let Some(c) = n.as_case_match_node() {
        return Some(mk(c.case_keyword_loc(), c.end_keyword_loc(), true, false));
    }
    if let Some(c) = n.as_class_node() {
        return Some(mk(c.class_keyword_loc(), c.end_keyword_loc(), false, true));
    }
    if let Some(c) = n.as_singleton_class_node() {
        return Some(mk(c.class_keyword_loc(), c.end_keyword_loc(), false, true));
    }
    if let Some(m) = n.as_module_node() {
        return Some(mk(m.module_keyword_loc(), m.end_keyword_loc(), false, true));
    }
    None
}

/// The value of an assignment node (Parser's `ASSIGNMENTS`).
fn assignment_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value_of {
        ($($m:ident),* $(,)?) => {
            $(if let Some(x) = n.$m() { return Some(x.value()); })*
        };
    }
    value_of!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_multi_write_node,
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
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_call_operator_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
        as_index_operator_write_node,
        as_index_or_write_node,
        as_index_and_write_node,
    );
    None
}

struct Walker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    /// Leading node of an assignment's value or a send's last argument ->
    /// that assignment's or send's begin offset.
    outer: HashMap<Key, usize>,
    /// `case` nodes that are a direct argument of a `send` -> its begin.
    case_arg: HashMap<Key, usize>,
    /// `class`/`sclass`/`module` nodes whose parent is an assignment.
    asgn_parent: HashSet<Key>,
    /// The `=~` calls of `match_with_lvasgn` nodes (not sends in Parser).
    match_calls: HashSet<Key>,
    offenses: Vec<Offense>,
}

impl<'a> Walker<'a> {
    fn line(&self, byte: usize) -> usize {
        self.idx.line_of(byte)
    }

    fn col(&self, byte: usize) -> usize {
        self.idx.line_col(byte).1
    }

    /// `effective_column`: a BOM does not count on line 1.
    fn effective_col(&self, byte: usize) -> usize {
        let c = self.col(byte);
        if self.line(byte) == 0 && self.src.starts_with(b"\xEF\xBB\xBF") {
            c.wrapping_sub(1)
        } else {
            c
        }
    }

    /// A send (Parser `send`/`csend`) with Parser arguments `args` (the
    /// block argument last) beginning at `begin`.
    fn send(&mut self, begin: usize, args: Vec<Node<'_>>, has_block_arg: bool, csend: bool) {
        if !csend {
            let n = args.len() - usize::from(has_block_arg);
            for a in &args[..n] {
                if a.as_case_node().is_some() || a.as_case_match_node().is_some() {
                    self.case_arg.insert(key(a), begin);
                }
            }
        }
        if let Some(l) = leading(args.into_iter().last()) {
            self.outer.insert(key(&l), begin);
        }
    }

    fn index_send(
        &mut self,
        begin: usize,
        arguments: Option<ruby_prism::ArgumentsNode<'_>>,
        block: Option<ruby_prism::BlockArgumentNode<'_>>,
        csend: bool,
    ) {
        let mut args: Vec<Node<'_>> = arguments
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        let has_block = block.is_some();
        if let Some(b) = block {
            args.push(b.as_node());
        }
        self.send(begin, args, has_block, csend);
    }

    fn enter(&mut self, node: &Node<'_>) {
        let begin = node.location().start() as usize;
        if let Some(value) = assignment_value(node) {
            if value.as_class_node().is_some()
                || value.as_singleton_class_node().is_some()
                || value.as_module_node().is_some()
            {
                self.asgn_parent.insert(key(&value));
            }
            if let Some(l) = leading(Some(value)) {
                self.outer.insert(key(&l), begin);
            }
        }
        if let Some(m) = node.as_match_write_node() {
            self.match_calls.insert(key(&m.call().as_node()));
        }
        if let Some(c) = node.as_call_node() {
            if self.match_calls.contains(&key(node)) {
                return;
            }
            let mut args: Vec<Node<'_>> = c
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            let block_arg = c.block().filter(|b| b.as_block_argument_node().is_some());
            let has_block = block_arg.is_some();
            if let Some(b) = block_arg {
                args.push(b);
            }
            self.send(begin, args, has_block, c.is_safe_navigation());
            return;
        }
        // The `a[i]` send inside `a[i] op= x` and `a[i], b = ...`.
        macro_rules! index {
            ($($m:ident),*) => {
                $(if let Some(x) = node.$m() {
                    let b = x.receiver().map_or(begin, |r| r.location().start() as usize);
                    self.index_send(b, x.arguments(), x.block(), x.is_safe_navigation());
                    return;
                })*
            };
        }
        index!(
            as_index_operator_write_node,
            as_index_or_write_node,
            as_index_and_write_node
        );
        if let Some(x) = node.as_index_target_node() {
            let b = x.receiver().location().start() as usize;
            self.index_send(b, x.arguments(), x.block(), x.is_safe_navigation());
            return;
        }
        if let Some(t) = target(node) {
            self.check(&t);
        }
    }

    /// `start_line_range`: the keyword's line without its leading and
    /// trailing whitespace.
    fn start_line_range(&self, t: &Target) -> Key {
        let line = self.line(t.key.0);
        let ls = self.idx.line_start(line);
        let mut le = ls;
        while le < self.src.len() && self.src[le] != b'\n' {
            le += 1;
        }
        let ws = |b: u8| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r');
        let mut b = ls;
        while b < le && ws(self.src[b]) {
            b += 1;
        }
        let mut e = le;
        while e > b && ws(self.src[e - 1]) {
            e -= 1;
        }
        (b, e)
    }

    fn check(&mut self, t: &Target) {
        // `check_asgn_alignment`'s outer node, if any.
        let asgn = if t.class {
            if self.asgn_parent.contains(&t.key) {
                self.outer.get(&t.key).copied()
            } else {
                None
            }
        } else {
            self.outer
                .get(&t.key)
                .copied()
                .or_else(|| t.case.then(|| self.case_arg.get(&t.key).copied()).flatten())
        };
        let node_line = self.line(t.key.0);
        let align = match self.cfg.style {
            Style::Keyword => t.kw,
            Style::StartOfLine => self.start_line_range(t),
            Style::Variable => match asgn {
                Some(a) if node_line <= self.line(a) => (a, t.kw.1),
                _ => t.kw,
            },
        };
        let end = t.end;
        if self.line(align.0) == self.line(end.0)
            || self.effective_col(align.0) == self.effective_col(end.0)
        {
            return;
        }
        let source = self.source.quote(align.0, align.1);
        let message_state = source.state(State::FORMATTED_BINARY);
        let message = format!(
            "`end` at {}, {} is not aligned with `{}` at {}, {}.",
            self.line(end.0) + 1,
            self.col(end.0),
            source.text,
            self.line(align.0) + 1,
            self.col(align.0),
        );
        let column = match self.cfg.style {
            Style::Keyword => self.col(t.key.0),
            Style::StartOfLine => self.col(self.start_line_range(t).0),
            Style::Variable => self.variable_column(t),
        };
        let indent = if self.cfg.tabs {
            vec![b'\t'; column]
        } else {
            vec![b' '; column]
        };
        let ls = self.idx.line_start(self.line(end.0));
        let blank = self.src[ls..end.0]
            .iter()
            .all(|&b| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | 0));
        let edit = if blank {
            Edit {
                begin: ls,
                end: end.0,
                replacement: indent.clone(),
                replacement_json: None,
            }
        } else {
            let mut r = vec![b'\n'];
            r.extend_from_slice(&indent);
            Edit {
                begin: end.0,
                end: end.0,
                replacement: r,
                replacement_json: None,
            }
        };
        // Replacing an empty prefix with nothing leaves the corrector empty,
        // which makes the offense `:unsupported` (not correctable).
        let empty = edit.begin == edit.end && edit.replacement.is_empty();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin: end.0,
            end: end.1,
            correctable: !empty,
            edits: if empty { vec![] } else { vec![edit] },
            corrector: alignment_corrector::corrector(self.src, |c| {
                alignment_corrector::align_end_into(c, self.src, ls, end.0, &indent)
            }),
            ..Offense::default()
        });
    }

    /// `alignment_node_for_variable_style`'s column.
    fn variable_column(&self, t: &Target) -> usize {
        let node_line = self.line(t.key.0);
        if t.case
            && let Some(&s) = self.case_arg.get(&t.key)
            && self.line(s) == node_line
        {
            return self.col(s);
        }
        match self.outer.get(&t.key) {
            Some(&a) if node_line <= self.line(a) => self.col(a),
            _ => self.col(t.key.0),
        }
    }
}
