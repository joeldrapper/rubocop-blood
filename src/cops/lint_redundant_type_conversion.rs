//! `Lint/RedundantTypeConversion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `send`/`csend` named `to_s`,
//! `to_sym`, `to_i`, `to_f`, `to_r`, `to_c`, `to_a`, `to_h`, `to_set` or
//! `to_d` without arguments (a `&blk` counts as one). `to_h`/`to_set` are
//! skipped when the send's parent is any block. The receiver, unwrapped
//! through `begin`s with exactly one child, must be a literal of the type
//! (`str`/`dstr`, `sym`/`dsym`, `int`, `float`, `rational`, `complex`,
//! `array`, `hash`), a constructor of it (not passing exactly
//! `exception: false` as one hash argument), or a `send`/`csend` of the same
//! method (or of `inspect`/`to_json` for `to_s`). The offense is the
//! selector; the correction removes from the dot through the closing paren
//! (or the selector). Parser-vs-Prism mapping:
//!
//! * The sends = Prism CallNodes, plus the `send` Parser builds inside
//!   `op_asgn`/`or_asgn`/`and_asgn` (Call{Operator,Or,And}WriteNode with
//!   that read name; its parent is the assignment, never a block).
//! * The send's parent is a block when the CallNode has a literal block, or
//!   when it is the sole statement of a BlockNode's or LambdaNode's body
//!   (Parser puts a one-statement body straight under the block).
//! * `begin` = ParenthesesNode: no body is `(begin)` (no child), a body of
//!   one statement is unwrapped, more stop the unwrapping.
//! * `str` also covers `__FILE__`, `int` covers `__LINE__` (Parser emits
//!   them as literals). A receiver CallNode with a literal block is a Parser
//!   `block`, so it is neither a `call` nor a `send` constructor; the one
//!   block constructor is `(block (send Hash :new) ...)`, a BlockNode that
//!   is a Parser `block` (not a `numblock` at target >= 2.7, not an
//!   `itblock` at target >= 3.4).
//! * Under parser_whitequark `- 1` (a sign and whitespace before a numeric
//!   literal, Prism's `-@` CallNode) is one numeric literal.
//! * `exception: false` = a KeywordHashNode or HashNode argument with
//!   exactly one AssocNode, key a SymbolNode `exception`, value FalseNode
//!   (rubocop-ast emits keyword arguments as `hash`).

use super::util::{
    BlockKind, block_kind, has_parser_args, is_global_const, offense, signed_numeric,
};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node};

pub const COP_NAME: &str = "Lint/RedundantTypeConversion";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantTypeConversion),
    notes: "0 diffs: spec corpus, 10 corpus dirs (own/default config), TargetRubyVersion 2.6/3.2/3.4 and AutoCorrect false, edge files; autocorrect a/A 0 diffs",
};

pub struct RedundantTypeConversion;

pub struct Cfg {
    /// Target Ruby >= 2.7: `_1` blocks are `numblock`s.
    numblock: bool,
    /// Target Ruby >= 3.4: `it` blocks are `itblock`s.
    itblock: bool,
    /// parser_whitequark folds `- 1` into one numeric literal.
    whitequark: bool,
}

impl super::NativeCop for RedundantTypeConversion {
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
        let v = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: v >= 2.7,
            itblock: config.it_block(),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            block_bodies: vec![],
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::BlockNode,
            super::nodes::Kind::LambdaNode,
            super::nodes::Kind::CallNode,
            super::nodes::Kind::CallOperatorWriteNode,
            super::nodes::Kind::CallOrWriteNode,
            super::nodes::Kind::CallAndWriteNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker<'c> {
    cfg: &'c Cfg,
    /// Ranges of calls that are the sole statement of a block's body.
    block_bodies: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// One Parser `send` as the cop sees it.
struct Send<'pr, 'n> {
    receiver: Option<Node<'pr>>,
    dot: Option<Location<'pr>>,
    selector: Option<Location<'pr>>,
    closing: Option<Location<'pr>>,
    name: &'n [u8],
    has_args: bool,
    parent_is_block: bool,
}

const METHODS: &[&[u8]] = &[
    b"to_s", b"to_sym", b"to_i", b"to_f", b"to_r", b"to_c", b"to_a", b"to_h", b"to_set", b"to_d",
];

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// `find_receiver`: through `begin`s with exactly one child.
fn find_receiver<'pr>(mut node: Node<'pr>) -> Node<'pr> {
    while let Some(p) = node.as_parentheses_node() {
        let Some(body) = p.body() else {
            break;
        };
        match body.as_statements_node() {
            Some(s) => {
                let stmts = s.body();
                if stmts.len() != 1 {
                    break;
                }
                node = stmts.iter().next().unwrap();
            }
            None => node = body,
        }
    }
    node
}

/// A Parser `send` (not `csend`, not wrapped in a block).
fn plain_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    (!call.is_safe_navigation() && call.block().is_none_or(|b| b.as_block_node().is_none()))
        .then_some(call)
}

/// `(send (const {cbase nil?} :Name) {methods} ...)`.
fn const_send(call: &CallNode<'_>, consts: &[&[u8]], methods: &[&[u8]]) -> bool {
    methods.contains(&call.name().as_slice())
        && call.receiver().is_some_and(|r| is_global_const(&r, consts))
}

/// `type_constructor?`: `(send {nil? (const {cbase nil?} :Kernel)} :Name ...)`.
fn type_constructor(call: &CallNode<'_>, name: &[u8]) -> bool {
    call.name().as_slice() == name
        && call
            .receiver()
            .is_none_or(|r| is_global_const(&r, &[b"Kernel"]))
}

/// `(hash (pair (sym :exception) false))`.
fn exception_false(arg: &Node<'_>) -> bool {
    let elements: Vec<Node<'_>> = if let Some(h) = arg.as_keyword_hash_node() {
        h.elements().iter().collect()
    } else if let Some(h) = arg.as_hash_node() {
        h.elements().iter().collect()
    } else {
        return false;
    };
    let [el] = elements.as_slice() else {
        return false;
    };
    let Some(pair) = el.as_assoc_node() else {
        return false;
    };
    pair.key()
        .as_symbol_node()
        .is_some_and(|s| s.unescaped() == b"exception")
        && pair.value().as_false_node().is_some()
}

impl Walker<'_> {
    /// `(block (send (const {cbase nil?} :Hash) :new) ...)`.
    fn hash_new_block(&self, node: &Node<'_>) -> bool {
        let Some(call) = node.as_call_node() else {
            return false;
        };
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return false;
        };
        let parser_block = match block_kind(&block) {
            BlockKind::Block => true,
            BlockKind::Numblock => !self.cfg.numblock,
            BlockKind::Itblock => !self.cfg.itblock,
        };
        parser_block
            && !call.is_safe_navigation()
            && call.arguments().is_none()
            && const_send(&call, &[b"Hash"], &[b"new"])
    }

    fn constructor(&self, name: &[u8], receiver: &Node<'_>) -> bool {
        if name == b"to_h" && self.hash_new_block(receiver) {
            // A block's `arguments` are its parameters: never `exception: false`.
            return true;
        }
        let Some(call) = plain_send(receiver) else {
            return false;
        };
        let matched = match name {
            b"to_s" => {
                const_send(&call, &[b"String"], &[b"new"]) || type_constructor(&call, b"String")
            }
            b"to_i" => type_constructor(&call, b"Integer"),
            b"to_f" => type_constructor(&call, b"Float"),
            b"to_d" => type_constructor(&call, b"BigDecimal"),
            b"to_r" => type_constructor(&call, b"Rational"),
            b"to_c" => type_constructor(&call, b"Complex"),
            b"to_a" => {
                const_send(&call, &[b"Array"], &[b"new", b"[]"])
                    || type_constructor(&call, b"Array")
            }
            b"to_h" => {
                const_send(&call, &[b"Hash"], &[b"new", b"[]"]) || type_constructor(&call, b"Hash")
            }
            b"to_set" => const_send(&call, &[b"Set"], &[b"new", b"[]"]),
            _ => false,
        };
        matched
            && !call
                .arguments()
                .is_some_and(|a| a.arguments().iter().any(|arg| exception_false(&arg)))
    }

    fn check(&mut self, send: Send<'_, '_>) {
        let name = send.name;
        if !METHODS.contains(&name) || send.has_args {
            return;
        }
        if (name == b"to_h" || name == b"to_set") && send.parent_is_block {
            return;
        }
        let Some(receiver) = send.receiver.map(find_receiver) else {
            return;
        };
        let folded = if self.cfg.whitequark {
            receiver.as_call_node().and_then(|c| signed_numeric(&c))
        } else {
            None
        };
        let lit = folded.as_ref().unwrap_or(&receiver);
        let literal = match name {
            b"to_s" => {
                lit.as_string_node().is_some()
                    || lit.as_interpolated_string_node().is_some()
                    || lit.as_source_file_node().is_some()
            }
            b"to_sym" => {
                lit.as_symbol_node().is_some() || lit.as_interpolated_symbol_node().is_some()
            }
            b"to_i" => lit.as_integer_node().is_some() || lit.as_source_line_node().is_some(),
            b"to_f" => lit.as_float_node().is_some(),
            b"to_r" => lit.as_rational_node().is_some(),
            b"to_c" => lit.as_imaginary_node().is_some(),
            b"to_a" => lit.as_array_node().is_some(),
            b"to_h" => lit.as_hash_node().is_some(),
            _ => false,
        };
        // `call_type?`: a CallNode without a literal block.
        let recv_call = receiver
            .as_call_node()
            .filter(|c| c.block().is_none_or(|b| b.as_block_node().is_none()));
        let chained = recv_call.as_ref().is_some_and(|c| {
            let m = c.name();
            let m = m.as_slice();
            m == name || (name == b"to_s" && (m == b"inspect" || m == b"to_json"))
        });
        if !(literal || chained || self.constructor(name, &receiver)) {
            return;
        }
        let (Some(dot), Some(selector)) = (send.dot, send.selector) else {
            return;
        };
        let end = send.closing.as_ref().unwrap_or(&selector).end() as usize;
        let edit = Edit {
            begin: dot.start() as usize,
            end,
            replacement: vec![],
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("Redundant `{}` detected.", String::from_utf8_lossy(name)),
            selector.start() as usize,
            selector.end() as usize,
            Some(vec![edit]),
        ));
    }

    fn note_body(&mut self, body: Option<Node<'_>>) {
        if let Some(s) = body.as_ref().and_then(|b| b.as_statements_node()) {
            let stmts = s.body();
            if stmts.len() == 1 {
                let stmt = stmts.iter().next().unwrap();
                if stmt.as_call_node().is_some() {
                    self.block_bodies.push(range(&stmt));
                }
            }
        }
    }
}

impl Walker<'_> {
    /// The old walk's callbacks, each at its node in walk order.
    fn on_node(&mut self, node: &Node<'_>) {
        match node {
            Node::BlockNode { .. } => {
                let node = &node.as_block_node().unwrap();
                self.note_body(node.body());
            }
            Node::LambdaNode { .. } => {
                let node = &node.as_lambda_node().unwrap();
                self.note_body(node.body());
            }
            Node::CallNode { .. } => {
                let node = &node.as_call_node().unwrap();
                let r = range(&node.as_node());
                let parent_is_block = node.block().is_some_and(|b| b.as_block_node().is_some())
                    || self.block_bodies.contains(&r);
                let name = node.name();
                self.check(Send {
                    receiver: node.receiver(),
                    dot: node.call_operator_loc(),
                    selector: node.message_loc(),
                    closing: node.closing_loc(),
                    name: name.as_slice(),
                    has_args: has_parser_args(node),
                    parent_is_block,
                });
            }
            Node::CallOperatorWriteNode { .. } => {
                let node = &node.as_call_operator_write_node().unwrap();
                let name = node.read_name();
                self.check(Send {
                    receiver: node.receiver(),
                    dot: node.call_operator_loc(),
                    selector: node.message_loc(),
                    closing: None,
                    name: name.as_slice(),
                    has_args: false,
                    parent_is_block: false,
                });
            }
            Node::CallOrWriteNode { .. } => {
                let node = &node.as_call_or_write_node().unwrap();
                let name = node.read_name();
                self.check(Send {
                    receiver: node.receiver(),
                    dot: node.call_operator_loc(),
                    selector: node.message_loc(),
                    closing: None,
                    name: name.as_slice(),
                    has_args: false,
                    parent_is_block: false,
                });
            }
            Node::CallAndWriteNode { .. } => {
                let node = &node.as_call_and_write_node().unwrap();
                let name = node.read_name();
                self.check(Send {
                    receiver: node.receiver(),
                    dot: node.call_operator_loc(),
                    selector: node.message_loc(),
                    closing: None,
                    name: name.as_slice(),
                    has_args: false,
                    parent_is_block: false,
                });
            }
            _ => {}
        }
    }
}
