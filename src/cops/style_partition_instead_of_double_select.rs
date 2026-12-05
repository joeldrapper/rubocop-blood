//! `Style/PartitionInsteadOfDoubleSelect`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_block` (also `numblock`/`itblock`) for
//! `select`/`filter`/`find_all`/`reject` blocks and `on_send` (also `csend`)
//! for those calls with a `&blk` last argument, and compares each with the
//! `left_sibling` of its container inside a Parser `begin`. The Parser shapes
//! are rebuilt from Prism:
//!
//! * A Parser `begin` with siblings is a `StatementsNode` with two or more
//!   statements (bodies, the program, parentheses, `#{}`), except the direct
//!   statements of a `begin ... end` without `rescue`/`ensure`, which are the
//!   children of a `kwbegin`. A one-statement `begin` has no left sibling.
//! * `node_container`: the statement itself, or an `assignment?` statement
//!   (`*asgn`, `masgn`, `op_asgn`, `or_asgn`, `and_asgn`: Prism's `*WriteNode`
//!   family; and a setter `send`, `a.b = v`/`a[i] = v`, whose `assignment?`
//!   is `setter_method?`) whose child is the call: its value, the scope of
//!   `X::C =`, or a setter's receiver or argument.
//!   `container.children.last` is the assignment's value.
//! * `any_block` nodes are `CallNode`s with a literal `BlockNode` (lambdas and
//!   `super` blocks never have a candidate name, so they never match).
//!   `numblock` exists from Ruby 2.7 and `itblock` from 3.4; below that a
//!   numbered/`it` block is a plain block with empty `(args)`.
//! * Parser `==` (receivers, `arguments`, `body`, `last_argument`) goes
//!   through `util::ParserEq`, with calls and their literal blocks taken
//!   apart here (as `Style/CombinableLoops` does), and also parentheses,
//!   `if`/`unless`/ternaries, `while`/`until`, `rescue` modifiers, `case`,
//!   `and`/`or`, `super`/`yield` and lambdas (`->` is Parser's
//!   `(send nil :lambda)`), which `ParserEq` compares by source text. Block
//!   parameters are Parser `args` nodes built from Prism's parameters (no
//!   `procarg0`: `|a|` equals `|a,|`).
//! * `block_matches_block_pass?` on an anonymous `&` raises `NoMethodError`
//!   (`nil.sym_type?`), reproduced with `FileContext::cop_error`.
//! * `range_with_surrounding_space(side: :left)` runs on the raw source: a
//!   `\r` before each `\n` it steps over goes with it.

use super::util::{ParserEq, column, line0, literal_block, offense, parser_args, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    BeginNode, BlockNode, CallNode, LocalVariableWriteNode, Node, StatementsNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/PartitionInsteadOfDoubleSelect";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PartitionInsteadOfDoubleSelect),
    notes: "verified 0 diffs: spec corpus, 5 repos, rubocop spec suite, -a/-A (repos + mini corpus), edge/adversarial set at Ruby 2.6/2.7/3.3/3.4/parser_prism incl. ISO-8859-1/Shift_JIS/CRLF corrections (copied from the buffer text); the -A cop-error vs ClobberingError order matches since the runner fix (#294); no options",
};

/// `SELECT_METHODS`.
const SELECT_METHODS: &[&[u8]] = &[b"select", b"filter", b"find_all"];

/// The native-cop hook ([`super::NativeCop`]).
pub struct PartitionInsteadOfDoubleSelect;

/// Which Prism blocks are Parser `numblock`s and `itblock`s.
struct Cfg {
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for PartitionInsteadOfDoubleSelect {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters.
        let target = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: target >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut v = Checker {
            cfg: self,
            file,
            src: &file.source.raw,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: None,
                fold_signed_numeric: whitequark,
                stale_heredoc_hash: false,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
            },
            kwbegin: HashSet::new(),
            seen: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// Parser's view of a block's parameters (its type and `arguments`).
#[derive(PartialEq)]
enum Params {
    /// A `block`'s `args` node.
    Args(Vec<u8>),
    /// A `numblock` with its highest numbered parameter.
    Num(u8),
    /// An `itblock`.
    It,
}

impl Params {
    /// The Parser node type (`block`, `numblock`, `itblock`).
    fn kind(&self) -> u8 {
        match self {
            Params::Args(_) => 0,
            Params::Num(_) => 1,
            Params::It => 2,
        }
    }
}

/// A candidate: a call with a literal block (`any_block`), or a call whose
/// last Parser argument is a `block_pass`.
struct Cand<'pr> {
    call: CallNode<'pr>,
    block: Option<BlockNode<'pr>>,
}

impl Cand<'_> {
    fn method_name(&self) -> &[u8] {
        self.call.name().as_slice()
    }

    fn is_select(&self) -> bool {
        SELECT_METHODS.contains(&self.method_name())
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    eq: ParserEq<'a>,
    /// `StatementsNode`s (by range) that are a `kwbegin`'s children.
    kwbegin: HashSet<(usize, usize)>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// `container.assignment?`: the Prism nodes Parser calls `lvasgn`, `ivasgn`,
/// `cvasgn`, `gvasgn`, `casgn`, `masgn`, `op_asgn`, `or_asgn`, `and_asgn`,
/// and setter `send`s, with their children that can hold a call (the value
/// last).
fn assignment_children<'pr>(n: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    macro_rules! value_of {
        ($($m:ident),* $(,)?) => {
            $(if let Some(a) = n.$m() {
                return Some(vec![a.value()]);
            })*
        };
    }
    if let Some(c) = n.as_call_node().filter(|c| c.is_attribute_write()) {
        // A setter `send` (`a.b = v`, `a[i] = v`, also `&.`): `assignment?`
        // is `setter_method?`, and any child can be the node.
        return Some(
            c.receiver()
                .into_iter()
                .chain(parser_args(c.arguments(), c.block()))
                .collect(),
        );
    }
    if let Some(a) = n.as_constant_path_write_node() {
        // `(casgn scope :C value)`.
        return Some(a.target().parent().into_iter().chain([a.value()]).collect());
    }
    value_of!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_multi_write_node,
        as_local_variable_operator_write_node,
        as_instance_variable_operator_write_node,
        as_class_variable_operator_write_node,
        as_global_variable_operator_write_node,
        as_constant_operator_write_node,
        as_constant_path_operator_write_node,
        as_call_operator_write_node,
        as_index_operator_write_node,
        as_local_variable_or_write_node,
        as_instance_variable_or_write_node,
        as_class_variable_or_write_node,
        as_global_variable_or_write_node,
        as_constant_or_write_node,
        as_constant_path_or_write_node,
        as_call_or_write_node,
        as_index_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_and_write_node,
        as_global_variable_and_write_node,
        as_constant_and_write_node,
        as_constant_path_and_write_node,
        as_call_and_write_node,
        as_index_and_write_node,
    );
    None
}

/// The call as a candidate node (`any_block` or a send with `block_pass`).
fn as_cand<'pr>(n: &Node<'pr>) -> Option<Cand<'pr>> {
    let call = n.as_call_node()?;
    let b = call.block()?;
    if b.as_block_argument_node().is_some() {
        return Some(Cand { call, block: None });
    }
    let block = b.as_block_node()?;
    Some(Cand {
        call,
        block: Some(block),
    })
}

impl<'pr> Checker<'_, '_> {
    /// `node.parent&.begin_type?` for the statements: each statement's
    /// callbacks with its left sibling.
    fn check_statements(&mut self, list: &[Node<'pr>]) {
        for i in 1..list.len() {
            let container = &list[i];
            if let Some(children) = assignment_children(container) {
                for child in &children {
                    if let Some(node) = as_cand(child) {
                        self.on_node(&node, container, &list[i - 1]);
                    }
                }
            } else if let Some(node) = as_cand(container) {
                self.on_node(&node, container, &list[i - 1]);
            }
        }
    }

    /// `on_block`/`on_send` then `find_and_register_offense(node)`.
    fn on_node(&mut self, node: &Cand<'pr>, container: &Node<'pr>, sibling_container: &Node<'pr>) {
        // `on_block`: `CANDIDATE_METHODS`; `on_send`: `RESTRICT_ON_SEND`.
        if !(node.is_select() || node.method_name() == b"reject") {
            return;
        }
        let Some(sibling) = extract_candidate(sibling_container) else {
            return;
        };
        if self.sexp(node.call.receiver()) != self.sexp(sibling.call.receiver()) {
            return;
        }
        match self.matching_pair(node, &sibling) {
            Ok(true) => {}
            Ok(false) => return,
            Err(()) => {
                // `nil.sym_type?` in `block_matches_block_pass?`.
                let b = node.call.location().start() as usize;
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line0(self.file.source, b) as u64 + 1),
                    column: Some(column(self.file.source, b) as u64),
                    class: "NoMethodError".into(),
                    message: "undefined method `sym_type?' for nil".into(),
                });
                return;
            }
        }
        self.register_offense(node, &sibling, container, sibling_container);
    }

    /// `matching_pair?(node, sibling)`; `Err` where upstream raises.
    fn matching_pair(&self, node: &Cand<'pr>, sibling: &Cand<'pr>) -> Result<bool, ()> {
        if complementary_pair(node, sibling) && self.equivalent_predicate(node, sibling)? {
            return Ok(true);
        }
        Ok(node.method_name() == sibling.method_name() && self.negated_predicate(node, sibling))
    }

    /// `equivalent_predicate?(node1, node2)`.
    fn equivalent_predicate(&self, n1: &Cand<'pr>, n2: &Cand<'pr>) -> Result<bool, ()> {
        match (&n1.block, &n2.block) {
            (Some(b1), Some(b2)) => Ok(self.same_block_contents(b1, b2)),
            (Some(b1), None) => self.block_matches_block_pass(b1, &n2.call),
            (None, Some(b2)) => self.block_matches_block_pass(b2, &n1.call),
            (None, None) => Ok(self.sexp(n1.call.block()) == self.sexp(n2.call.block())),
        }
    }

    /// `same_block_contents?(block1, block2)`.
    fn same_block_contents(&self, b1: &BlockNode<'pr>, b2: &BlockNode<'pr>) -> bool {
        let (p1, p2) = (self.params(b1), self.params(b2));
        if p1.kind() != p2.kind() {
            return false;
        }
        // A `block` compares `arguments` too.
        (!matches!(p1, Params::Args(_)) || p1 == p2) && self.body(b1) == self.body(b2)
    }

    /// `block_matches_block_pass?(block_node, send_node)`.
    fn block_matches_block_pass(
        &self,
        b: &BlockNode<'pr>,
        send: &CallNode<'pr>,
    ) -> Result<bool, ()> {
        let Some(method_name) = self.symbol_proc_method(b) else {
            return Ok(false);
        };
        let pass = send
            .block()
            .and_then(|p| p.as_block_argument_node())
            .expect("block pass");
        let Some(sym) = pass.expression() else {
            return Err(());
        };
        Ok(sym
            .as_symbol_node()
            .is_some_and(|s| s.unescaped() == method_name.as_slice()))
    }

    /// `symbol_proc_method?`:
    /// `(block _ (args (arg _name)) (send (lvar _name) $_method_name))`.
    fn symbol_proc_method(&self, b: &BlockNode<'pr>) -> Option<Vec<u8>> {
        let bp = b.parameters()?.as_block_parameters_node()?;
        if !bp.locals().is_empty() {
            return None;
        }
        let ps = bp.parameters()?;
        let only_one = ps.requireds().len() == 1
            && ps.optionals().is_empty()
            && ps
                .rest()
                .is_none_or(|r| r.as_implicit_rest_node().is_some())
            && ps.posts().is_empty()
            && ps.keywords().is_empty()
            && ps.keyword_rest().is_none()
            && ps.block().is_none();
        if !only_one {
            return None;
        }
        let arg = ps.requireds().iter().next()?;
        let name = arg.as_required_parameter_node()?.name();
        let body = single_statement(b.body()?)?;
        let call = body.as_call_node()?;
        if call.is_safe_navigation() || call.arguments().is_some() || call.block().is_some() {
            return None;
        }
        let recv = call.receiver()?.as_local_variable_read_node()?;
        (recv.name().as_slice() == name.as_slice()).then(|| call.name().as_slice().to_vec())
    }

    /// `negated_predicate?(node1, node2)`.
    fn negated_predicate(&self, n1: &Cand<'pr>, n2: &Cand<'pr>) -> bool {
        let (Some(b1), Some(b2)) = (&n1.block, &n2.block) else {
            return false;
        };
        let (p1, p2) = (self.params(b1), self.params(b2));
        if p1.kind() != p2.kind() {
            return false;
        }
        if matches!(p1, Params::Args(_)) && p1 != p2 {
            return false;
        }
        self.negated_body(b1, b2) || self.negated_body(b2, b1)
    }

    /// `negated_body?(body1, body2)`: `body1` is `(send X :!)` with `X ==
    /// body2`.
    fn negated_body(&self, b1: &BlockNode<'pr>, b2: &BlockNode<'pr>) -> bool {
        let Some(call) = b1
            .body()
            .and_then(single_statement)
            .and_then(|n| n.as_call_node())
        else {
            return false;
        };
        if call.is_safe_navigation()
            || call.name().as_slice() != b"!"
            || literal_block(&call).is_some()
        {
            return false;
        }
        self.sexp(call.receiver()) == self.body(b2)
    }

    /// `register_offense` with the corrector block.
    fn register_offense(
        &mut self,
        node: &Cand<'pr>,
        sibling: &Cand<'pr>,
        container: &Node<'pr>,
        sibling_container: &Node<'pr>,
    ) {
        let (begin, end) = range(container);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let message = format!(
            "Use `partition` instead of consecutive `{}` and `{}` calls.",
            String::from_utf8_lossy(sibling.method_name()),
            String::from_utf8_lossy(node.method_name()),
        );
        // `both_lvasgn?`: otherwise the corrector stays empty.
        let edits = match (
            container.as_local_variable_write_node(),
            sibling_container.as_local_variable_write_node(),
        ) {
            (Some(c), Some(s)) => Some(self.autocorrect(node, sibling, &c, &s)),
            _ => None,
        };
        let mut o = offense(COP_NAME, Severity::Convention, message, begin, end, edits);
        // A `ClobberingError` from the correction is reported at the node
        // the callback visited (the call or block, inside its container).
        let at = node.call.location().start() as usize;
        o.visited_at = (at != begin).then_some(at);
        self.offenses.push(o);
    }

    /// `autocorrect`: replace the sibling assignment, remove this one.
    fn autocorrect(
        &self,
        node: &Cand<'pr>,
        sibling: &Cand<'pr>,
        container: &LocalVariableWriteNode<'pr>,
        sibling_container: &LocalVariableWriteNode<'pr>,
    ) -> Vec<Edit> {
        // Names and the call are copied as upstream's buffer has them
        // (UTF-8, `\r\n` as `\n`).
        let text = |b: usize, e: usize| {
            let mut out = vec![];
            self.file.source.buffer_bytes(b, e, &mut out);
            out
        };
        let name_loc = |n: &LocalVariableWriteNode<'pr>| {
            let l = n.name_loc();
            text(l.start() as usize, l.end() as usize)
        };
        let (var, sibling_var) = (name_loc(container), name_loc(sibling_container));
        let (var, sibling_var) = (var.as_slice(), sibling_var.as_slice());
        let (select_var, reject_var, partition_node) = if complementary_pair(node, sibling) {
            // `complementary_variable_order` and `select_node_for`.
            if sibling.is_select() {
                (sibling_var, var, sibling)
            } else {
                (var, sibling_var, node)
            }
        } else {
            // `negation_partition_args`.
            let node_is_negated = match (&node.block, &sibling.block) {
                (Some(nb), Some(sb)) => self.negated_body(nb, sb),
                _ => false,
            };
            let node_is_truthy = node.is_select() != node_is_negated;
            let partition_node = if node_is_negated { sibling } else { node };
            if node_is_truthy {
                (var, sibling_var, partition_node)
            } else {
                (sibling_var, var, partition_node)
            }
        };
        let mut replacement = [select_var, b", ", reject_var, b" = "].concat();
        replacement.extend(build_partition_call(&partition_node.call, text));
        let (sb, se) = range(&sibling_container.as_node());
        let (begin, end) = range(&container.as_node());
        vec![
            Edit {
                begin: sb,
                end: se,
                replacement,
                replacement_json: None,
            },
            Edit {
                begin: self.left_surrounding_space(begin),
                end,
                replacement: vec![],
                replacement_json: None,
            },
        ]
    }

    /// `range_with_surrounding_space(range, side: :left)`'s begin: back over
    /// `[ \t]*`, then over newlines (with the `\r` of a `\r\n`).
    fn left_surrounding_space(&self, mut p: usize) -> usize {
        while p > 0 && matches!(self.src[p - 1], b' ' | b'\t') {
            p -= 1;
        }
        while p > 0 && self.src[p - 1] == b'\n' {
            p -= 1;
            if p > 0 && self.src[p - 1] == b'\r' {
                p -= 1;
            }
        }
        p
    }

    fn sexp(&self, n: Option<Node<'_>>) -> Option<Vec<u8>> {
        n.map(|n| self.sx(&n))
    }

    /// A block's `body` (`nil`, one statement, or a `begin`).
    fn body(&self, b: &BlockNode<'_>) -> Option<Vec<u8>> {
        b.body().map(|body| self.body_sx(&body))
    }

    fn body_sx(&self, body: &Node<'_>) -> Vec<u8> {
        match body.as_statements_node() {
            Some(st) if st.body().len() == 1 => {
                self.sx(&st.body().iter().next().expect("statement"))
            }
            Some(st) => {
                let mut out = b"(begin".to_vec();
                for x in &st.body() {
                    out.push(b' ');
                    out.extend(self.sx(&x));
                }
                out.push(b')');
                out
            }
            None => self.sx(body),
        }
    }

    /// Parser `==` of a node: `ParserEq`, except that calls (and the
    /// literal blocks `ParserEq` compares by source text) and parentheses
    /// are taken apart here, so `foo.map { |x| x }.select` equals
    /// `foo.map {|x| x}.select`.
    fn sx(&self, n: &Node<'_>) -> Vec<u8> {
        if let Some(p) = n.as_parentheses_node() {
            let mut out = b"(begin".to_vec();
            if let Some(b) = p.body() {
                match b.as_statements_node() {
                    Some(st) => {
                        for x in &st.body() {
                            out.push(b' ');
                            out.extend(self.sx(&x));
                        }
                    }
                    None => {
                        out.push(b' ');
                        out.extend(self.sx(&b));
                    }
                }
            }
            out.push(b')');
            return out;
        }
        if let Some(out) = self.sx_other(n) {
            return out;
        }
        let Some(c) = n.as_call_node() else {
            return self.eq.sexp(n);
        };
        if self.eq.fold_signed_numeric && signed_numeric(&c).is_some() {
            return self.eq.sexp(n);
        }
        let mut out = vec![];
        let block = literal_block(&c);
        if let Some(b) = &block {
            out.extend_from_slice(b"(block ");
            match self.params(b) {
                Params::Args(a) => out.extend(a),
                Params::Num(m) => out.extend_from_slice(format!("(num {m})").as_bytes()),
                Params::It => out.extend_from_slice(b"(it)"),
            }
            out.push(b' ');
            match self.body(b) {
                Some(body) => out.extend(body),
                None => out.extend_from_slice(b"nil"),
            }
            out.push(b' ');
        }
        out.extend_from_slice(if c.is_safe_navigation() {
            b"(csend "
        } else {
            b"(send "
        });
        match c.receiver() {
            Some(r) => out.extend(self.sx(&r)),
            None => out.extend_from_slice(b"nil"),
        }
        let name = c.name();
        out.extend_from_slice(format!(" {}:", name.as_slice().len()).as_bytes());
        out.extend_from_slice(name.as_slice());
        for a in parser_args(c.arguments(), c.block()) {
            out.push(b' ');
            out.extend(self.sx(&a));
        }
        out.push(b')');
        if block.is_some() {
            out.push(b')');
        }
        out
    }

    /// An optional body (`nil`, one statement, or a `begin`).
    fn opt_body(&self, out: &mut Vec<u8>, body: Option<Node<'_>>) {
        out.push(b' ');
        match body {
            Some(b) => out.extend(self.body_sx(&b)),
            None => out.extend_from_slice(b"nil"),
        }
    }

    /// `(block SEND ARGS BODY)` around `inner` for a literal block.
    fn wrap_block(
        &self,
        params: Option<Node<'_>>,
        body: Option<Node<'_>>,
        inner: Vec<u8>,
    ) -> Vec<u8> {
        let mut out = b"(block ".to_vec();
        match self.params_of(params) {
            Params::Args(a) => out.extend(a),
            Params::Num(m) => out.extend_from_slice(format!("(num {m})").as_bytes()),
            Params::It => out.extend_from_slice(b"(it)"),
        }
        self.opt_body(&mut out, body);
        out.push(b' ');
        out.extend(inner);
        out.push(b')');
        out
    }

    /// Node kinds `ParserEq` compares by source text that a block body
    /// often holds: conditionals, loops, `rescue` modifiers, `case`,
    /// `super`/`yield`, lambdas and `and`/`or`, as Parser builds them.
    fn sx_other(&self, n: &Node<'_>) -> Option<Vec<u8>> {
        let mut out = vec![];
        let tagged = |out: &mut Vec<u8>, tag: &[u8]| {
            out.push(b'(');
            out.extend_from_slice(tag);
        };
        if let Some(i) = n.as_if_node() {
            // `(if cond then else)`, also ternaries, modifiers and `elsif`.
            tagged(&mut out, b"if ");
            out.extend(self.sx(&i.predicate()));
            self.opt_body(&mut out, i.statements().map(|s| s.as_node()));
            match i.subsequent() {
                Some(e) => match e.as_else_node() {
                    Some(e) => self.opt_body(&mut out, e.statements().map(|s| s.as_node())),
                    None => {
                        out.push(b' ');
                        out.extend(self.sx(&e));
                    }
                },
                None => out.extend_from_slice(b" nil"),
            }
        } else if let Some(u) = n.as_unless_node() {
            // `(if cond else then)`.
            tagged(&mut out, b"if ");
            out.extend(self.sx(&u.predicate()));
            self.opt_body(
                &mut out,
                u.else_clause()
                    .and_then(|e| e.statements())
                    .map(|s| s.as_node()),
            );
            self.opt_body(&mut out, u.statements().map(|s| s.as_node()));
        } else if let Some(w) = n.as_while_node() {
            tagged(
                &mut out,
                if w.is_begin_modifier() {
                    b"while_post "
                } else {
                    b"while "
                },
            );
            out.extend(self.sx(&w.predicate()));
            self.opt_body(&mut out, w.statements().map(|s| s.as_node()));
        } else if let Some(w) = n.as_until_node() {
            tagged(
                &mut out,
                if w.is_begin_modifier() {
                    b"until_post "
                } else {
                    b"until "
                },
            );
            out.extend(self.sx(&w.predicate()));
            self.opt_body(&mut out, w.statements().map(|s| s.as_node()));
        } else if let Some(r) = n.as_rescue_modifier_node() {
            // `(rescue expr (resbody nil nil rescue) nil)`.
            tagged(&mut out, b"rescue ");
            out.extend(self.sx(&r.expression()));
            out.extend_from_slice(b" (resbody nil nil ");
            out.extend(self.sx(&r.rescue_expression()));
            out.extend_from_slice(b") nil");
        } else if let Some(c) = n.as_case_node() {
            tagged(&mut out, b"case");
            self.opt_body(&mut out, c.predicate());
            for w in &c.conditions() {
                let w = w.as_when_node()?;
                out.extend_from_slice(b" (when");
                for x in &w.conditions() {
                    out.push(b' ');
                    out.extend(self.sx(&x));
                }
                self.opt_body(&mut out, w.statements().map(|s| s.as_node()));
                out.push(b')');
            }
            self.opt_body(
                &mut out,
                c.else_clause()
                    .and_then(|e| e.statements())
                    .map(|s| s.as_node()),
            );
        } else if let Some(a) = n.as_and_node() {
            tagged(&mut out, b"and ");
            out.extend(self.sx(&a.left()));
            out.push(b' ');
            out.extend(self.sx(&a.right()));
        } else if let Some(o) = n.as_or_node() {
            tagged(&mut out, b"or ");
            out.extend(self.sx(&o.left()));
            out.push(b' ');
            out.extend(self.sx(&o.right()));
        } else if let Some(y) = n.as_yield_node() {
            tagged(&mut out, b"yield");
            for a in parser_args(y.arguments(), None) {
                out.push(b' ');
                out.extend(self.sx(&a));
            }
        } else if let Some(sp) = n.as_super_node() {
            tagged(&mut out, b"super");
            for a in parser_args(sp.arguments(), sp.block()) {
                out.push(b' ');
                out.extend(self.sx(&a));
            }
            out.push(b')');
            return Some(match sp.block().and_then(|b| b.as_block_node()) {
                Some(b) => self.wrap_block(b.parameters(), b.body(), out),
                None => out,
            });
        } else if let Some(sp) = n.as_forwarding_super_node() {
            out.extend_from_slice(b"(zsuper)");
            return Some(match sp.block() {
                Some(b) => self.wrap_block(b.parameters(), b.body(), out),
                None => out,
            });
        } else {
            // Parser reads `->` as a call of `lambda` (`lambda { }` equals it).
            let l = n.as_lambda_node()?;
            return Some(self.wrap_block(
                l.parameters(),
                l.body(),
                b"(send nil 6:lambda)".to_vec(),
            ));
        }
        out.push(b')');
        Some(out)
    }

    /// Parser's block type and `arguments` of a block.
    fn params(&self, block: &BlockNode<'_>) -> Params {
        self.params_of(block.parameters())
    }

    /// [`Self::params`] for a block's or a lambda's Prism parameters.
    fn params_of(&self, params: Option<Node<'_>>) -> Params {
        let mut out = b"(args".to_vec();
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() => {
                if self.cfg.numblock {
                    return Params::Num(p.as_numbered_parameters_node().unwrap().maximum());
                }
            }
            Some(p) if p.as_it_parameters_node().is_some() => {
                if self.cfg.itblock {
                    return Params::It;
                }
            }
            Some(p) => {
                if let Some(bp) = p.as_block_parameters_node() {
                    if let Some(ps) = bp.parameters() {
                        self.parameters(&ps, &mut out);
                    }
                    for l in &bp.locals() {
                        self.param(&l, &mut out);
                    }
                }
            }
            None => {}
        }
        out.push(b')');
        Params::Args(out)
    }

    fn parameters(&self, ps: &ruby_prism::ParametersNode<'_>, out: &mut Vec<u8>) {
        for n in &ps.requireds() {
            self.param(&n, out);
        }
        for n in &ps.optionals() {
            self.param(&n, out);
        }
        if let Some(n) = ps.rest() {
            self.param(&n, out);
        }
        for n in &ps.posts() {
            self.param(&n, out);
        }
        for n in &ps.keywords() {
            self.param(&n, out);
        }
        if let Some(n) = ps.keyword_rest() {
            self.param(&n, out);
        }
        if let Some(n) = ps.block() {
            self.param(&n, out);
        }
    }

    /// One Parser argument node (none for an implicit rest, `|a,|`).
    fn param(&self, n: &Node<'_>, out: &mut Vec<u8>) {
        let name = |out: &mut Vec<u8>, tag: &str, id: Option<ruby_prism::ConstantId<'_>>| {
            out.extend_from_slice(format!(" ({tag}").as_bytes());
            if let Some(id) = id {
                let id = id.as_slice();
                out.extend_from_slice(format!(" {}:", id.len()).as_bytes());
                out.extend_from_slice(id);
            }
        };
        if let Some(p) = n.as_required_parameter_node() {
            name(out, "arg", Some(p.name()));
        } else if let Some(p) = n.as_optional_parameter_node() {
            name(out, "optarg", Some(p.name()));
            out.push(b' ');
            out.extend(self.sx(&p.value()));
        } else if let Some(p) = n.as_rest_parameter_node() {
            name(out, "restarg", p.name());
        } else if let Some(p) = n.as_required_keyword_parameter_node() {
            name(out, "kwarg", Some(p.name()));
        } else if let Some(p) = n.as_optional_keyword_parameter_node() {
            name(out, "kwoptarg", Some(p.name()));
            out.push(b' ');
            out.extend(self.sx(&p.value()));
        } else if let Some(p) = n.as_keyword_rest_parameter_node() {
            name(out, "kwrestarg", p.name());
        } else if n.as_no_keywords_parameter_node().is_some() {
            name(out, "kwnilarg", None);
        } else if let Some(p) = n.as_block_parameter_node() {
            name(out, "blockarg", p.name());
        } else if let Some(p) = n.as_block_local_variable_node() {
            name(out, "shadowarg", Some(p.name()));
        } else if let Some(m) = n.as_multi_target_node() {
            name(out, "mlhs", None);
            for x in &m.lefts() {
                self.param(&x, out);
            }
            if let Some(r) = m.rest() {
                self.param(&r, out);
            }
            for x in &m.rights() {
                self.param(&x, out);
            }
        } else if let Some(s) = n.as_splat_node() {
            // `*a` inside a destructuring parameter.
            let id = s
                .expression()
                .and_then(|e| e.as_required_parameter_node())
                .map(|r| r.name());
            name(out, "restarg", id);
        } else if n.as_implicit_rest_node().is_some() {
            return;
        } else {
            name(out, "?", None);
            out.extend_from_slice(n.location().as_slice());
        }
        out.push(b')');
    }
}

/// `complementary_pair?(node1, node2)`.
fn complementary_pair(n1: &Cand<'_>, n2: &Cand<'_>) -> bool {
    (n1.is_select() && n2.method_name() == b"reject")
        || (n1.method_name() == b"reject" && n2.is_select())
}

/// `extract_candidate(container)`: `extract_block`, then
/// `extract_block_pass_send` (for a statement or an assignment's value).
fn extract_candidate<'pr>(container: &Node<'pr>) -> Option<Cand<'pr>> {
    match assignment_children(container) {
        Some(children) => as_cand(&children.into_iter().last()?),
        None => as_cand(container),
    }
}

/// The lone statement of a body (Parser's `body` when it is not a `begin`).
fn single_statement(body: Node<'_>) -> Option<Node<'_>> {
    let st = body.as_statements_node()?;
    if st.body().len() != 1 {
        return None;
    }
    st.body().iter().next()
}

/// `build_partition_call(node)`: the node's source with its selector
/// replaced by `partition`.
fn build_partition_call(call: &CallNode<'_>, text: impl Fn(usize, usize) -> Vec<u8>) -> Vec<u8> {
    let loc = call.location();
    let sel = call.message_loc().expect("selector");
    let mut out = text(loc.start() as usize, sel.start() as usize);
    out.extend_from_slice(b"partition");
    out.extend(text(sel.end() as usize, loc.end() as usize));
    out
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if node.rescue_clause().is_none()
            && node.ensure_clause().is_none()
            && let Some(s) = node.statements()
        {
            let l = s.location();
            self.kwbegin.insert((l.start() as usize, l.end() as usize));
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let l = node.location();
        if !self
            .kwbegin
            .contains(&(l.start() as usize, l.end() as usize))
        {
            let list: Vec<Node<'pr>> = node.body().iter().collect();
            if list.len() >= 2 {
                self.check_statements(&list);
            }
        }
        ruby_prism::visit_statements_node(self, node);
    }
}
