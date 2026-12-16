//! `Style/FileOpen`: `File.open` / `::File.open` without a block whose value
//! is unused, assigned to a local variable or the receiver of a call.
//!
//! Upstream matches `(send (const {nil? cbase} :File) :open ...)` only, so
//! `File&.open` is never an offense (`on_csend` is aliased but the pattern
//! says `send`); a `&blk` argument (`block_argument?`) is skipped.
//!
//! Mapping notes:
//! * `value_used?` walks Parser parents, rebuilt from the Prism ancestors
//!   (multi-statement bodies and parentheses are `begin`, `begin...end`
//!   without `rescue`/`ensure` is `kwbegin`, a call with a literal block has
//!   the `block` as parent, an op-assign's or masgn target's receiver/index
//!   has its synthesized `send`). A top-level `File.open` has no parent, so
//!   its value is unused and it is an offense, also inside a top-level
//!   interpolation (`dstr` passes the question up).
//! * `node.parent.receiver == node` is Parser's structural `==`, compared
//!   with [`ParserEq`]: an argument equal to its call's receiver
//!   (`File.open(f).foo(File.open(f))`) and a block body equal to the
//!   block's call receiver (`File.open(f).each { File.open(f) }`) are
//!   offenses too. `receiver` of a `block` is its `send`/`csend`'s receiver
//!   (`Node#receiver`); `super`/`yield`/lambda/`def` parents have none that
//!   can equal the node.
//! * A `File.open` with a literal block has the `block` as parent, whose
//!   receiver is `File` itself: never an offense.

use super::util::{ParserEq, is_global_const, literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/FileOpen";

const MSG: &str = "`File.open` without a block may leak a file descriptor; use the block form.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FileOpen),
    notes: "0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture at Ruby 2.7 and 3.4; adversarial cases (Parser parents for `value_used?`, structural `parent.receiver == node`, `&.`, blocks, CRLF); no autocorrect upstream",
};

pub struct FileOpen;

struct Cfg;

impl super::NativeCop for FileOpen {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let eq = ParserEq {
            src: &file.source.raw,
            file_path: Some(file.path.as_os_str().as_bytes()),
            fold_signed_numeric: whitequark,
            stale_heredoc_hash: false,
            legacy_static_regexp: false,
            it_blocks: crate::cops::util::parser_it_blocks(file.config),
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            numblock: true,
        };
        let mut w = Walker {
            eq: &eq,
            stack: vec![],
            out: vec![],
        };
        w.visit(&file.parse.node());
        w.out
    }
}

struct Walker<'a, 'pr> {
    eq: &'a ParserEq<'a>,
    stack: Vec<Node<'pr>>,
    out: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if let Some(call) = node.as_call_node() {
            self.check(&call, &node);
        }
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    // Prism's default visitors call these directly for typed fields (a
    // `for` body, an index target's arguments, ...), without the
    // branch-node hooks: keep them on the ancestor stack all the same.
    fn visit_statements_node(&mut self, n: &ruby_prism::StatementsNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_statements_node(w, n));
    }

    fn visit_arguments_node(&mut self, n: &ruby_prism::ArgumentsNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_arguments_node(w, n));
    }

    fn visit_else_node(&mut self, n: &ruby_prism::ElseNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_else_node(w, n));
    }

    fn visit_block_argument_node(&mut self, n: &ruby_prism::BlockArgumentNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_block_argument_node(w, n));
    }

    fn visit_splat_node(&mut self, n: &ruby_prism::SplatNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_splat_node(w, n));
    }

    fn visit_rescue_node(&mut self, n: &ruby_prism::RescueNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_rescue_node(w, n));
    }

    fn visit_ensure_node(&mut self, n: &ruby_prism::EnsureNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_ensure_node(w, n));
    }

    fn visit_block_node(&mut self, n: &ruby_prism::BlockNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_block_node(w, n));
    }
}

impl<'pr> Walker<'_, 'pr> {
    /// Visits a typed child with `node` on the stack (unless the generic
    /// hook already pushed it).
    fn typed(&mut self, node: Node<'pr>, f: impl FnOnce(&mut Self)) {
        if self.stack.last().is_some_and(|t| same(t, &node)) {
            f(self);
        } else {
            self.stack.push(node);
            f(self);
            self.stack.pop();
        }
    }

    fn check(&mut self, call: &CallNode<'pr>, node: &Node<'pr>) {
        // `(send (const {nil? cbase} :File) :open ...)`
        if call.name().as_slice() != b"open" || call.is_safe_navigation() {
            return;
        }
        if !call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"File"]))
        {
            return;
        }
        // `block_argument?`
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        // The parent is the literal block, whose receiver is `File`.
        if literal_block(call).is_some() {
            return;
        }
        let mut path: Vec<&Node<'pr>> = self.stack.iter().collect();
        path.push(node);
        let i = path.len() - 1;
        let offensive = if !value_used(&path, i) {
            true
        } else {
            match parser_parent(&path, i, Some(self.eq)) {
                Some((_, Parent::Lvasgn)) => true,
                Some((_, Parent::Call { receiver_eq })) => receiver_eq,
                _ => false,
            }
        };
        if offensive {
            let loc = call.location();
            self.out.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                loc.start() as usize,
                loc.end() as usize,
                None,
            ));
        }
    }
}

/// A Parser parent, as `value_used?` and the cop see it.
#[derive(Clone, Copy)]
enum Parent {
    /// `begin` or `kwbegin` (`last`: the node is its last child).
    Begin {
        last: bool,
    },
    /// Types whose `value_used?` is the parent's: `array`, `hash`, `pair`,
    /// `dstr`, `dsym`, `regexp`, `xstr`, `defined?`, ranges, flip-flops,
    /// `when`.
    Through,
    For {
        body: bool,
    },
    /// `if`/`case` (`cond`: the node is the condition).
    If {
        cond: bool,
    },
    While {
        cond: bool,
    },
    Lvasgn,
    /// A `send`/`csend`, or a `block` of one (`receiver_eq`: its receiver
    /// is `==` to the node; only computed when an equality is given).
    Call {
        receiver_eq: bool,
    },
    Other,
}

fn key<'pr>(n: &Node<'pr>) -> (usize, usize, std::mem::Discriminant<Node<'pr>>) {
    let l = n.location();
    (
        l.start() as usize,
        l.end() as usize,
        std::mem::discriminant(n),
    )
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    key(a) == key(b)
}

fn pure_kwbegin(n: &Node<'_>) -> bool {
    n.as_begin_node().is_some_and(|b| {
        b.begin_keyword_loc().is_some()
            && b.rescue_clause().is_none()
            && b.ensure_clause().is_none()
    })
}

fn is_last<'pr>(stmts: impl Iterator<Item = Node<'pr>>, child: &Node<'_>) -> bool {
    stmts.last().is_some_and(|l| same(&l, child))
}

/// Parser `receiver == child`, with `receiver` a Prism node.
fn receiver_eq(eq: Option<&ParserEq<'_>>, receiver: Option<Node<'_>>, child: &Node<'_>) -> bool {
    match (eq, receiver) {
        (Some(eq), Some(r)) => same(&r, child) || eq.sexp(&r) == eq.sexp(child),
        _ => false,
    }
}

/// The Parser parent of `path[i]`: its index in `path` and kind; `None` at
/// the root. `path[i]` is never a call with a literal block.
fn parser_parent(
    path: &[&Node<'_>],
    i: usize,
    eq: Option<&ParserEq<'_>>,
) -> Option<(usize, Parent)> {
    let child = path[i];
    let mut j = i;
    loop {
        if j == 0 {
            return None;
        }
        j -= 1;
        let p = path[j];
        let kind = match p {
            Node::StatementsNode { .. } => {
                let s = p.as_statements_node().unwrap();
                let wrapped = j > 0
                    && (matches!(
                        path[j - 1],
                        Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. }
                    ) || pure_kwbegin(path[j - 1]));
                if wrapped || s.body().len() < 2 {
                    continue;
                }
                Parent::Begin {
                    last: is_last(s.body().iter(), child),
                }
            }
            Node::ElseNode { .. } | Node::ArgumentsNode { .. } => continue,
            Node::ProgramNode { .. } => return None,
            Node::ParenthesesNode { .. } => {
                let last = match p.as_parentheses_node().unwrap().body() {
                    Some(b) => match b.as_statements_node() {
                        Some(s) => is_last(s.body().iter(), child),
                        None => same(&b, child),
                    },
                    None => false,
                };
                Parent::Begin { last }
            }
            Node::EmbeddedStatementsNode { .. } => Parent::Begin {
                last: p
                    .as_embedded_statements_node()
                    .unwrap()
                    .statements()
                    .is_some_and(|s| is_last(s.body().iter(), child)),
            },
            Node::BeginNode { .. } if pure_kwbegin(p) => Parent::Begin {
                last: p
                    .as_begin_node()
                    .unwrap()
                    .statements()
                    .is_some_and(|s| is_last(s.body().iter(), child)),
            },
            Node::IfNode { .. } => Parent::If {
                cond: same(&p.as_if_node().unwrap().predicate(), child),
            },
            Node::UnlessNode { .. } => Parent::If {
                cond: same(&p.as_unless_node().unwrap().predicate(), child),
            },
            Node::WhileNode { .. } => Parent::While {
                cond: same(&p.as_while_node().unwrap().predicate(), child),
            },
            Node::UntilNode { .. } => Parent::While {
                cond: same(&p.as_until_node().unwrap().predicate(), child),
            },
            Node::CaseNode { .. } => Parent::If {
                cond: p
                    .as_case_node()
                    .unwrap()
                    .predicate()
                    .is_some_and(|c| same(&c, child)),
            },
            Node::ForNode { .. } => Parent::For {
                body: p
                    .as_for_node()
                    .unwrap()
                    .statements()
                    .is_some_and(|s| same(&s.as_node(), path[j + 1])),
            },
            Node::WhenNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::KeywordHashNode { .. }
            | Node::AssocNode { .. }
            | Node::DefinedNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::RangeNode { .. }
            | Node::FlipFlopNode { .. } => Parent::Through,
            Node::LocalVariableWriteNode { .. } => Parent::Lvasgn,
            Node::CallNode { .. } => Parent::Call {
                receiver_eq: receiver_eq(eq, p.as_call_node().unwrap().receiver(), child),
            },
            // `(any_block (call $_ ...) ...)`: the block's call receiver.
            Node::BlockNode { .. } => {
                let recv = (j > 0)
                    .then(|| path[j - 1].as_call_node())
                    .flatten()
                    .and_then(|c| c.receiver());
                Parent::Call {
                    receiver_eq: receiver_eq(eq, recv, child),
                }
            }
            // An op-assign's or masgn's target is a `send` of its own in
            // Parser.
            Node::CallOperatorWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallTargetNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexTargetNode { .. } => target_send(p, path[j + 1], child, eq),
            _ => Parent::Other,
        };
        return Some((j, kind));
    }
}

/// The Parser parent of `child` under an op-assign or masgn target `p`
/// (`below` is the Prism child of `p` on the path).
fn target_send(
    p: &Node<'_>,
    below: &Node<'_>,
    child: &Node<'_>,
    eq: Option<&ParserEq<'_>>,
) -> Parent {
    let receiver = match p {
        Node::CallOperatorWriteNode { .. } => p.as_call_operator_write_node().unwrap().receiver(),
        Node::CallAndWriteNode { .. } => p.as_call_and_write_node().unwrap().receiver(),
        Node::CallOrWriteNode { .. } => p.as_call_or_write_node().unwrap().receiver(),
        Node::CallTargetNode { .. } => Some(p.as_call_target_node().unwrap().receiver()),
        Node::IndexOperatorWriteNode { .. } => p.as_index_operator_write_node().unwrap().receiver(),
        Node::IndexAndWriteNode { .. } => p.as_index_and_write_node().unwrap().receiver(),
        Node::IndexOrWriteNode { .. } => p.as_index_or_write_node().unwrap().receiver(),
        Node::IndexTargetNode { .. } => Some(p.as_index_target_node().unwrap().receiver()),
        _ => None,
    };
    let is_receiver = receiver.as_ref().is_some_and(|r| same(r, child));
    if is_receiver || below.as_arguments_node().is_some() {
        return Parent::Call {
            receiver_eq: receiver_eq(eq, receiver, child),
        };
    }
    Parent::Other
}

/// `Node#value_used?` for `path[i]`.
fn value_used(path: &[&Node<'_>], i: usize) -> bool {
    let Some((j, kind)) = parser_parent(path, i, None) else {
        return false;
    };
    let up = || value_used(path, j);
    match kind {
        Parent::Through => up(),
        Parent::Begin { last } => last && up(),
        Parent::For { body } => !body || up(),
        Parent::If { cond } => cond || up(),
        Parent::While { cond } => cond,
        Parent::Lvasgn | Parent::Call { .. } | Parent::Other => true,
    }
}
