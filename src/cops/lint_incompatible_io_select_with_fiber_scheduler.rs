//! `Lint/IncompatibleIoSelectWithFiberScheduler`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(send (const {nil? cbase} :IO) :select
//! $...)` and destructures the captured arguments into `read, write,
//! excepts, timeout`. It skips the call when `excepts` has Parser children;
//! otherwise, when one of `read`/`write` is a one-element array whose element
//! is not a `splat` and the other is absent, `nil` or an empty array, it
//! flags the send with `io.wait_readable`/`io.wait_writable` (plus
//! `(timeout)`), correcting by replacing the send unless its Parser parent is
//! an assignment. Parser-vs-Prism mapping:
//!
//! * `send` = a CallNode without safe navigation; `(const {nil? cbase} :IO)`
//!   = `util::is_global_const`. Parser's arguments are Prism's arguments
//!   plus a `&blk` BlockArgumentNode (`util::parser_args`). The offense
//!   covers the Parser `send` (no literal block): `util::send_range`.
//! * `excepts.children.empty?`: the Prism nodes whose Parser node has no
//!   children ([`parser_childless`]): `nil`, `true`, `false`, `self`, empty
//!   ArrayNode/HashNode, `()` (`begin`), `begin end` (`kwbegin`), `...`
//!   (`forwarded_args`), anonymous `*` (`forwarded_restarg`), bare `super`
//!   (`zsuper`), `super()` (`super`), `yield` without arguments; and the
//!   empty `dstr`/`dsym`/`xstr` Parser builds for an empty literal that its
//!   lexer did not emit as one `tSTRING` token: `%()`, `%q()`, an empty
//!   heredoc, `"\<newline>"` (empty content), but not `""`/`''`, which are
//!   `(str "")`; every empty symbol (`:""`, `%s()`) and empty xstring.
//!   `__ENCODING__` is `Encoding::UTF_8` (a `const` with children).
//! * `splat_type?`: a SplatNode with an operand; an anonymous `*` is
//!   Parser's `forwarded_restarg`, not a `splat`.
//! * `node.parent&.assignment?`: the call (without a literal block, which
//!   Parser wraps it in) is the `value` of a Prism write node: local,
//!   instance, class, global and constant (path) writes and their
//!   `op_asgn`/`or_asgn`/`and_asgn` forms, call and index operator writes,
//!   and MultiWriteNode (`masgn`). A `send` parent answers `assignment?`
//!   with `setter_method?` (an `operator` location): a CallNode with an
//!   `equal_loc` (`a.b = v`, `a&.b = v`, `a[i] = v`, but not `a.b=(v)` or
//!   `a.[]=(i, v)`), whose receiver or argument the call is.
//! * `source`: Parser's `Range#source` (`SourceFile::text`: CRLF as LF).

use super::nodes::Kind;
use super::util::{is_global_const, offense, parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/IncompatibleIoSelectWithFiberScheduler";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IncompatibleIoSelectWithFiberScheduler),
    notes: "0 diffs: spec corpus, src+default repos (no options), edge cases \
            (empty-children excepts, setter/assignment parents, CRLF), \
            difftest -a/-A on rails/mastodon/discourse and -A on the spec corpus.",
};

pub struct IncompatibleIoSelectWithFiberScheduler;

pub struct Cfg;

impl super::NativeCop for IncompatibleIoSelectWithFiberScheduler {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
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
        let mut w = Walker {
            file,
            assigned: HashSet::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        // Only `select` can be flagged: without one there is nothing to do.
        if !nodes.calls().any(|(_, c)| c.name().as_slice() == b"select") {
            return vec![];
        }
        // The old walk in order: `visit_branch_node_enter` (the nodes
        // ruby-prism's visitor enters) recorded assignment values, and
        // `visit_call_node` (every call) setter operands, then `on_send`.
        let mut kinds = ASSIGNMENTS.to_vec();
        kinds.push(Kind::CallNode);
        for id in nodes.ids_of_any(&kinds) {
            let node = nodes.node(id);
            if nodes.entered(id)
                && let Some(value) = assignment_value(node)
                && is_send_without_block(&value)
            {
                w.assigned.insert(loc(&value));
            }
            if let Some(call) = node.as_call_node() {
                w.on_call(&call);
            }
        }
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// Locations of calls whose Parser parent is an assignment.
    assigned: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn loc(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// The kinds [`assignment_value`] matches.
const ASSIGNMENTS: &[Kind] = &[
    Kind::LocalVariableWriteNode,
    Kind::LocalVariableOperatorWriteNode,
    Kind::LocalVariableOrWriteNode,
    Kind::LocalVariableAndWriteNode,
    Kind::InstanceVariableWriteNode,
    Kind::InstanceVariableOperatorWriteNode,
    Kind::InstanceVariableOrWriteNode,
    Kind::InstanceVariableAndWriteNode,
    Kind::ClassVariableWriteNode,
    Kind::ClassVariableOperatorWriteNode,
    Kind::ClassVariableOrWriteNode,
    Kind::ClassVariableAndWriteNode,
    Kind::GlobalVariableWriteNode,
    Kind::GlobalVariableOperatorWriteNode,
    Kind::GlobalVariableOrWriteNode,
    Kind::GlobalVariableAndWriteNode,
    Kind::ConstantWriteNode,
    Kind::ConstantOperatorWriteNode,
    Kind::ConstantOrWriteNode,
    Kind::ConstantAndWriteNode,
    Kind::ConstantPathWriteNode,
    Kind::ConstantPathOperatorWriteNode,
    Kind::ConstantPathOrWriteNode,
    Kind::ConstantPathAndWriteNode,
    Kind::CallOperatorWriteNode,
    Kind::CallOrWriteNode,
    Kind::CallAndWriteNode,
    Kind::IndexOperatorWriteNode,
    Kind::IndexOrWriteNode,
    Kind::IndexAndWriteNode,
    Kind::MultiWriteNode,
];

/// The value of a Prism node that Parser builds as an assignment
/// (`AST::Node#assignment?`).
fn assignment_value<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value_of {
        ($($m:ident),* $(,)?) => {
            $(if let Some(n) = node.$m() {
                return Some(n.value());
            })*
        };
    }
    value_of!(
        as_local_variable_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_path_write_node,
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_call_operator_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
        as_index_operator_write_node,
        as_index_or_write_node,
        as_index_and_write_node,
        as_multi_write_node,
    );
    None
}

/// A call Parser builds as a bare `send` (no literal block wrapping it).
fn is_send_without_block(node: &Node<'_>) -> bool {
    node.as_call_node()
        .is_some_and(|c| c.block().is_none_or(|b| b.as_block_node().is_none()))
}

/// Whether the Parser node for `node` has no children
/// (`node.children.empty?`).
fn parser_childless(node: &Node<'_>) -> bool {
    if node.as_nil_node().is_some()
        || node.as_true_node().is_some()
        || node.as_false_node().is_some()
        || node.as_self_node().is_some()
        || node.as_forwarding_arguments_node().is_some()
    {
        return true;
    }
    if let Some(a) = node.as_array_node() {
        return a.elements().iter().next().is_none();
    }
    if let Some(h) = node.as_hash_node() {
        return h.elements().iter().next().is_none();
    }
    if let Some(p) = node.as_parentheses_node() {
        return p.body().is_none();
    }
    if let Some(b) = node.as_begin_node() {
        return b.statements().is_none()
            && b.rescue_clause().is_none()
            && b.else_clause().is_none()
            && b.ensure_clause().is_none();
    }
    if let Some(s) = node.as_splat_node() {
        return s.expression().is_none();
    }
    if let Some(s) = node.as_forwarding_super_node() {
        return s.block().is_none();
    }
    if let Some(s) = node.as_super_node() {
        return s.arguments().is_none() && s.block().is_none();
    }
    if let Some(y) = node.as_yield_node() {
        return y.arguments().is_none();
    }
    if let Some(s) = node.as_string_node() {
        if !s.unescaped().is_empty() {
            return false;
        }
        // `""`/`''` lex as one tSTRING (`str`) unless the literal spans a
        // line break; every other empty string literal is an empty `dstr`.
        return match s.opening_loc().map(|o| o.as_slice()) {
            Some(b"\"") | Some(b"'") => s.content_loc().as_slice().contains(&b'\n'),
            Some(_) => true,
            None => false,
        };
    }
    if let Some(s) = node.as_symbol_node() {
        return s.unescaped().is_empty();
    }
    if let Some(x) = node.as_x_string_node() {
        return x.unescaped().is_empty();
    }
    false
}

/// `single_io_array?`: a one-element array whose element is not a `splat`.
fn single_io_array(node: Option<&Node<'_>>) -> bool {
    let Some(a) = node.and_then(|n| n.as_array_node()) else {
        return false;
    };
    let elements = a.elements();
    elements.len() == 1
        && elements
            .iter()
            .next()
            .is_some_and(|e| e.as_splat_node().is_none_or(|s| s.expression().is_none()))
}

/// `scheduler_compatible?(io1, io2)`.
fn scheduler_compatible(io1: Option<&Node<'_>>, io2: Option<&Node<'_>>) -> bool {
    if !single_io_array(io1) {
        return false;
    }
    match io2 {
        None => true,
        Some(n) => match n.as_array_node() {
            Some(a) => a.elements().iter().next().is_none(),
            None => n.as_nil_node().is_some(),
        },
    }
}

fn first_element<'pr>(node: Option<&Node<'pr>>) -> Option<Node<'pr>> {
    node.and_then(|n| n.as_array_node())
        .and_then(|a| a.elements().iter().next())
}

impl Walker<'_, '_> {
    fn text(&self, node: &Node<'_>) -> String {
        let (b, e) = loc(node);
        self.file.source.text(b, e).into_owned()
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() || call.name().as_slice() != b"select" {
            return;
        }
        if !call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"IO"]))
        {
            return;
        }
        let args = parser_args(call.arguments(), call.block());
        let (read, write, excepts, timeout) = (args.first(), args.get(1), args.get(2), args.get(3));
        if excepts.is_some_and(|e| !parser_childless(e)) {
            return;
        }
        if !scheduler_compatible(read, write) && !scheduler_compatible(write, read) {
            return;
        }

        let timeout_argument = timeout.map_or(String::new(), |t| format!("({})", self.text(t)));
        let preferred = match first_element(read) {
            Some(io) => format!("{}.wait_readable{timeout_argument}", self.text(&io)),
            None => {
                let io = first_element(write).expect("a single write IO");
                format!("{}.wait_writable{timeout_argument}", self.text(&io))
            }
        };
        let (begin, end) = send_range(call);
        let message = format!(
            "Use `{preferred}` instead of `{}`.",
            self.file.source.text(begin, end)
        );
        let edits = (!self.assigned.contains(&loc(&call.as_node()))).then(|| {
            vec![Edit {
                begin,
                end,
                replacement: preferred.into_bytes(),
                replacement_json: None,
            }]
        });
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            end,
            edits,
        ));
    }
}

impl Walker<'_, '_> {
    /// The old `visit_call_node`.
    fn on_call(&mut self, node: &CallNode<'_>) {
        // A setter (`a.b = v`, `a[i] = v`: Parser's `operator` location) is
        // `assignment?` too (`MethodDispatchNode#setter_method?`), for its
        // receiver and every argument.
        if node.equal_loc().is_some() {
            for child in node.receiver().into_iter().chain(
                node.arguments()
                    .into_iter()
                    .flat_map(|a| a.arguments().iter()),
            ) {
                if is_send_without_block(&child) {
                    self.assigned.insert(loc(&child));
                }
            }
        }
        self.on_send(node);
    }
}
