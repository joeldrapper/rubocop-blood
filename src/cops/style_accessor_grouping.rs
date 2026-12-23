//! `Style/AccessorGrouping`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_class`/`on_sclass`/`on_module` and looks
//! at the Parser `send` children of the body: the body's statements when it
//! is a `begin` (two or more statements), the body itself when it is a
//! single `send`, and otherwise the `send` children of whatever single node
//! the body is (an `if`, a block, `begin ... end`, ...). Everything the cop
//! asks about a send is relative to its Parser parent's `children`
//! (`left_siblings`, `right_siblings`, `each_child_node(:send)`), so this file
//! rebuilds that child list ([`Container`]) with Parser's shapes:
//!
//! * a single-`send` body's parent is the `class`/`module`/`sclass` node, whose
//!   children are the name, the superclass (or `nil`) and the body: a
//!   superclass call on the line just above (`class Foo < Struct.new(:a)`) is
//!   a "previous expression" that makes the accessor not groupable;
//! * a call with a literal block is a Parser `block` (its children: the
//!   `send`, the `args`, the body), numbered and
//!   `it` parameters make `numblock`/`itblock` (not `block_type?`);
//!   RuboCop's builder keeps Parser's legacy defaults, so `foo[i]` is a
//!   `send` and `->` is `(send nil :lambda)`; `&.` is `csend`;
//! * `in_macro_scope?` (for `access_modifier?`) holds inside `class`-likes,
//!   `begin`/`kwbegin`, blocks and the branches of an `if`.
//!
//! The `separated` correction reads `processed_source.ast_with_comments` for
//! each argument (Parser's `Comment::Associator`). The comments before the
//! send never reach its arguments (the send itself, or a node before it,
//! takes them); a node that ends on the send's first line before it (`foo;
//! attr_reader ...`, `class Foo; attr_reader ...`, the `foo` of `foo {
//! attr_reader ... }`) takes that line's comment as decorating, while a bare
//! keyword or bracket (`begin; `, `(`, `[`, `defined?(`) leaves it to the
//! first argument ([`parser_node_ends`]); the rest is the associator run
//! over the argument subtrees (Prism's children, with
//! `StatementsNode`/`ArgumentsNode` flattened).
//!
//! `left_siblings` counts non-node children too: when an accessor's left
//! sibling is a name (`x = attr_reader :a`, `X = ...`, `x += ...`,
//! `foo&.bar(attr_reader :a)`, an `itblock`'s `:it`) or a `numblock`'s
//! parameter count, `groupable_accessor?` calls `block_type?` on a Symbol or
//! an Integer and `on_class` raises `NoMethodError` ([`Ch::Sym`]); it is
//! reported as a cop error at the class node, keeping earlier offenses.
//!
//! Upstream quirks kept: `previous_line_comment?` reads `processed_source[-1]`
//! (the last line) for a send on line 1; `arg == node.first_argument` is
//! structural, so a repeated first argument is not indented; the grouped
//! correction may write the whole group at more than one accessor when
//! constants come between them (the correction loop then merges them); the
//! `separated` replacement runs to the end of a trailing argument comment,
//! so in `(attr_reader :a, :b) # c` it swallows the `)` as upstream does.

use crate::directives::{Comment, comments as file_comments};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/AccessorGrouping";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AccessorGrouping),
    notes: "verified 12-05, both EnforcedStyles native, 0 diffs: spec corpus + default/* + src/* copdiff, 5-repo difftest, spec suite (37), autocorrect -a/-A on repos + mini corpus, separated on src/* (offenses and -a/-A), Ruby 2.7/3.4 + parser_prism, edge files (visibility, comments/YARD, `#:` annotations, sigs, sclass, Struct.new/Class.new blocks, splat/string args, modifier if, CRLF, Shift_JIS). Upstream NoMethodError when an accessor's left sibling is a Symbol/Integer child reproduced as a cop error; processed_source[-1] read for a send on line 1; structural `arg == first_argument`; separated correction to a trailing argument comment swallows a closing `)`/`]`/`end`, as upstream",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct AccessorGrouping;

#[derive(Debug, Clone)]
pub struct Config {
    grouped: bool,
    /// Parser emits `numblock` (target Ruby 2.7+) and `itblock` (3.4+).
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for AccessorGrouping {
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
        let grouped = match cop_config.get("EnforcedStyle").map(|v| v.to_s()).as_deref() {
            Some("grouped") => true,
            Some("separated") => false,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let ruby = config.target_ruby_version();
        Ok(Box::new(Config {
            grouped,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let (offenses, errors) = run(
            file.source,
            file.parse,
            file.nodes(),
            self,
            super::util::ParserEq::for_file(file),
        );
        for e in errors {
            file.cop_error(e);
        }
        offenses
    }
}

/// Runs the cop over one parsed file: its offenses, and the errors
/// upstream's `on_class` raises (see [`Ch::Sym`]).
pub fn run(
    source: &SourceFile,
    parse: &ruby_prism::ParseResult<'_>,
    nodes: &super::nodes::NodeIndex<'_>,
    cfg: &Config,
    eq: super::util::ParserEq<'_>,
) -> (Vec<Offense>, Vec<super::CopError>) {
    // `processed_source.lines`: the buffer's lines up to a `__END__`.
    let nlines = match parse.data_loc() {
        Some(l) => source.line_index().line_of(l.start() as usize),
        None => source.line_count(),
    };
    let mut v = Checker {
        cfg,
        eq,
        nodes,
        ends: std::cell::OnceCell::new(),
        src: source,
        raw: &source.raw,
        comments: file_comments(parse),
        nlines,
        offenses: vec![],
        errors: vec![],
    };
    use super::nodes::Kind;
    let kinds = [Kind::ClassNode, Kind::ModuleNode, Kind::SingletonClassNode];
    for id in nodes.ids_of_any(&kinds) {
        let node = nodes.node(id);
        if let Some(node) = node.as_class_node() {
            let header = vec![
                Ch::N(node.constant_path()),
                node.superclass().map_or(Ch::Nil, Ch::N),
            ];
            v.on_class(node.location().start() as usize, header, node.body());
        } else if let Some(node) = node.as_module_node() {
            let begin = node.location().start() as usize;
            v.on_class(begin, vec![Ch::N(node.constant_path())], node.body());
        } else if let Some(node) = node.as_singleton_class_node() {
            let begin = node.location().start() as usize;
            v.on_class(begin, vec![Ch::N(node.expression())], node.body());
        }
    }
    (v.offenses, v.errors)
}

const ACCESSORS: [&[u8]; 4] = [b"attr_reader", b"attr_writer", b"attr_accessor", b"attr"];
const VISIBILITY_SCOPES: [&[u8]; 3] = [b"private", b"protected", b"public"];
const ACCESS_MODIFIERS: [&[u8]; 4] = [b"public", b"protected", b"private", b"module_function"];

/// One child of a Parser node.
enum Ch<'pr> {
    /// `nil`.
    Nil,
    /// A child that is not a node: a name (`Symbol`: the variable of an
    /// assignment, the operator of an `op_asgn`, the method of a `csend`,
    /// `itblock`'s `:it`) or `numblock`'s parameter count (`Integer`).
    /// `groupable_accessor?` calls `block_type?` on it when it is a send's
    /// left sibling, and upstream raises `NoMethodError`.
    Sym(&'static str),
    /// A Parser node that is none of the types the cop asks about (a
    /// `begin` of several statements, `args`, `rescue`, ...).
    Opaque,
    /// The Parser node for this Prism node.
    N(Node<'pr>),
    /// The `send` of a block call (the Parser `block`'s first child).
    SendPart(Node<'pr>),
    /// `(send nil :lambda)` of `->` (its range is the `->`).
    Lambda(usize, usize),
    /// The `send` target of `recv.m ||= v` / `recv[i] &&= v`.
    Target(usize, usize, &'pr [u8]),
}

/// A Parser node's children, and whether each is in macro scope.
struct Container<'pr> {
    kids: Vec<Ch<'pr>>,
    macro_scope: Vec<bool>,
}

impl<'pr> Container<'pr> {
    fn new(kids: Vec<Ch<'pr>>, macro_scope: bool) -> Self {
        let n = kids.len();
        Container {
            kids,
            macro_scope: vec![macro_scope; n],
        }
    }
}

/// A Parser `send`.
struct PSend<'pr> {
    begin: usize,
    end: usize,
    name: &'pr [u8],
    receiver: bool,
    /// Parser's arguments: Prism's, then a block pass.
    args: Vec<Node<'pr>>,
}

impl PSend<'_> {
    /// `attribute_accessor?`.
    fn attribute_accessor(&self) -> bool {
        !self.receiver && ACCESSORS.contains(&self.name) && !self.args.is_empty()
    }
}

fn psend_of<'pr>(call: &CallNode<'pr>, part: bool) -> Option<PSend<'pr>> {
    if call.is_safe_navigation() {
        return None;
    }
    let (begin, end) = if part {
        super::util::send_range(call)
    } else {
        (
            call.location().start() as usize,
            call.location().end() as usize,
        )
    };
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call
        .block()
        .filter(|b| b.as_block_argument_node().is_some())
    {
        args.push(b);
    }
    Some(PSend {
        begin,
        end,
        name: call.name().as_slice(),
        receiver: call.receiver().is_some(),
        args,
    })
}

/// The child as a Parser `send`, if it is one.
fn psend<'pr>(ch: &Ch<'pr>) -> Option<PSend<'pr>> {
    match ch {
        Ch::N(n) => {
            let call = n.as_call_node()?;
            if super::util::literal_block(&call).is_some() {
                return None;
            }
            psend_of(&call, false)
        }
        Ch::SendPart(n) => psend_of(&n.as_call_node()?, true),
        &Ch::Lambda(begin, end) => Some(PSend {
            begin,
            end,
            name: b"lambda",
            receiver: false,
            args: vec![],
        }),
        &Ch::Target(begin, end, name) => Some(PSend {
            begin,
            end,
            name,
            receiver: true,
            args: vec![],
        }),
        _ => None,
    }
}

/// A Prism body (statements) as one Parser child.
fn body_ch(body: Option<Node<'_>>) -> Ch<'_> {
    let Some(body) = body else {
        return Ch::Nil;
    };
    if let Some(s) = body.as_statements_node() {
        let mut it = s.body().iter();
        return match (it.next(), it.next()) {
            (None, _) => Ch::Nil,
            (Some(n), None) => Ch::N(n),
            _ => Ch::Opaque,
        };
    }
    if body.as_begin_node().is_some_and(|b| {
        b.begin_keyword_loc().is_none()
            && (b.rescue_clause().is_some() || b.ensure_clause().is_some())
    }) {
        // An implicit `begin` (a body with `rescue`/`ensure`).
        return Ch::Opaque;
    }
    Ch::N(body)
}

/// The Parser gem's builder (no `emit_lambda`) makes `->` a
/// `(send nil :lambda)` spanning the operator.
fn lambda_send<'pr>(l: &ruby_prism::LambdaNode<'pr>) -> Ch<'pr> {
    let op = l.operator_loc();
    Ch::Lambda(op.start() as usize, op.end() as usize)
}

fn stmts_ch(stmts: Option<ruby_prism::StatementsNode<'_>>) -> Ch<'_> {
    body_ch(stmts.map(|s| s.as_node()))
}

impl Config {
    /// The Parser block flavour of a Prism block's parameters is `block`.
    fn plain_block(&self, params: Option<Node<'_>>) -> bool {
        matches!(self.args_ch(params), Ch::Opaque)
    }

    /// A Parser block's second child: `args`, `numblock`'s parameter count
    /// or `itblock`'s `:it`.
    fn args_ch(&self, params: Option<Node<'_>>) -> Ch<'static> {
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() && self.numblock => {
                Ch::Sym("Integer")
            }
            Some(p) if p.as_it_parameters_node().is_some() && self.itblock => Ch::Sym("Symbol"),
            _ => Ch::Opaque,
        }
    }

    /// The block of a `super`/`zsuper` call, if it has a literal one.
    fn super_block<'pr>(n: &Node<'pr>) -> Option<ruby_prism::BlockNode<'pr>> {
        let block = if let Some(s) = n.as_super_node() {
            s.block()
        } else if let Some(s) = n.as_forwarding_super_node() {
            s.block().map(|b| b.as_node())
        } else {
            None
        };
        block?.as_block_node()
    }

    /// The children of a Parser `block` node (`block_type?`), if the child
    /// is one.
    fn block_children<'pr>(&self, ch: &Ch<'pr>) -> Option<Vec<Ch<'pr>>> {
        let Ch::N(n) = ch else {
            return None;
        };
        if let Some(call) = n.as_call_node() {
            let b = super::util::literal_block(&call)?;
            if !self.plain_block(b.parameters()) {
                return None;
            }
            return Some(vec![
                Ch::SendPart(call.as_node()),
                Ch::Opaque,
                body_ch(b.body()),
            ]);
        }
        if let Some(l) = n.as_lambda_node() {
            if !self.plain_block(l.parameters()) {
                return None;
            }
            return Some(vec![lambda_send(&l), Ch::Opaque, body_ch(l.body())]);
        }
        let b = Self::super_block(n)?;
        if !self.plain_block(b.parameters()) {
            return None;
        }
        Some(vec![Ch::Opaque, Ch::Opaque, body_ch(b.body())])
    }

    /// The Parser children of a class body that is a single node `x` (not a
    /// `send` or a `def`), and whether each is in macro scope; `None` for
    /// node types with no `send` children (and for a nested class-like
    /// node, whose single-`send` body its own `on_class` checks with the
    /// same parent, so upstream's duplicate offense is dropped).
    fn parser_children<'pr>(
        &self,
        x: Node<'pr>,
        eq: &super::util::ParserEq<'_>,
    ) -> Option<Container<'pr>> {
        let n = |o: Option<Node<'pr>>| o.map_or(Ch::Nil, Ch::N);
        if let Some(call) = x.as_call_node() {
            if let Some(b) = super::util::literal_block(&call) {
                let kids = vec![
                    Ch::SendPart(call.as_node()),
                    self.args_ch(b.parameters()),
                    body_ch(b.body()),
                ];
                return Some(Container::new(kids, true));
            }
            // A `csend` (a `send` body is the caller's): receiver, method
            // name, arguments.
            let mut kids = vec![n(call.receiver()), Ch::Sym("Symbol")];
            if let Some(a) = call.arguments() {
                kids.extend(a.arguments().iter().map(Ch::N));
            }
            if let Some(b) = call.block() {
                kids.push(Ch::N(b));
            }
            return Some(Container::new(kids, false));
        }
        if let Some(l) = x.as_lambda_node() {
            let kids = vec![
                lambda_send(&l),
                self.args_ch(l.parameters()),
                body_ch(l.body()),
            ];
            return Some(Container::new(kids, true));
        }
        if let Some(b) = Self::super_block(&x) {
            let kids = vec![Ch::Opaque, self.args_ch(b.parameters()), body_ch(b.body())];
            return Some(Container::new(kids, true));
        }
        if let Some(s) = x.as_super_node() {
            let kids = s
                .arguments()
                .map(|a| a.arguments().iter().map(Ch::N).collect())
                .unwrap_or_default();
            return Some(Container::new(kids, false));
        }
        if let Some(i) = x.as_if_node() {
            let els = match i.subsequent() {
                None => Ch::Nil,
                Some(s) => match s.as_else_node() {
                    Some(e) => stmts_ch(e.statements()),
                    None => Ch::N(s),
                },
            };
            let kids = vec![Ch::N(i.predicate()), stmts_ch(i.statements()), els];
            let is_branch = eq.condition_is_branch(&i.as_node());
            return Some(Container {
                kids,
                macro_scope: vec![is_branch, true, true],
            });
        }
        if let Some(u) = x.as_unless_node() {
            let els = u
                .else_clause()
                .map_or(Ch::Nil, |e| stmts_ch(e.statements()));
            let kids = vec![Ch::N(u.predicate()), els, stmts_ch(u.statements())];
            let is_branch = eq.condition_is_branch(&u.as_node());
            return Some(Container {
                kids,
                macro_scope: vec![is_branch, true, true],
            });
        }
        if let Some(w) = x.as_while_node() {
            return Some(Container::new(
                vec![Ch::N(w.predicate()), stmts_ch(w.statements())],
                false,
            ));
        }
        if let Some(w) = x.as_until_node() {
            return Some(Container::new(
                vec![Ch::N(w.predicate()), stmts_ch(w.statements())],
                false,
            ));
        }
        if let Some(p) = x.as_parentheses_node() {
            let kids = match p.body() {
                None => vec![],
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().map(Ch::N).collect(),
                    None => vec![Ch::N(b)],
                },
            };
            return Some(Container::new(kids, true));
        }
        if let Some(b) = x.as_begin_node() {
            if b.rescue_clause().is_some()
                || b.ensure_clause().is_some()
                || b.else_clause().is_some()
            {
                return Some(Container::new(vec![Ch::Opaque], true));
            }
            let kids = b
                .statements()
                .map(|s| s.body().iter().map(Ch::N).collect())
                .unwrap_or_default();
            return Some(Container::new(kids, true));
        }
        if let Some(d) = x.as_def_node() {
            let recv = d.receiver()?;
            return Some(Container::new(
                vec![
                    Ch::N(recv),
                    Ch::Sym("Symbol"),
                    Ch::Opaque,
                    body_ch(d.body()),
                ],
                false,
            ));
        }
        let kids = if let Some(a) = x.as_and_node() {
            vec![Ch::N(a.left()), Ch::N(a.right())]
        } else if let Some(o) = x.as_or_node() {
            vec![Ch::N(o.left()), Ch::N(o.right())]
        } else if let Some(r) = x.as_rescue_modifier_node() {
            vec![Ch::N(r.expression()), Ch::Opaque, Ch::Nil]
        } else if let Some(a) = x.as_array_node() {
            a.elements().iter().map(Ch::N).collect()
        } else if let Some(c) = x.as_case_node() {
            let mut kids = vec![n(c.predicate())];
            kids.extend(c.conditions().iter().map(|_| Ch::Opaque));
            kids.push(
                c.else_clause()
                    .map_or(Ch::Nil, |e| stmts_ch(e.statements())),
            );
            kids
        } else if let Some(c) = x.as_case_match_node() {
            let mut kids = vec![n(c.predicate())];
            kids.extend(c.conditions().iter().map(|_| Ch::Opaque));
            kids.push(
                c.else_clause()
                    .map_or(Ch::Nil, |e| stmts_ch(e.statements())),
            );
            kids
        } else if let Some(d) = x.as_defined_node() {
            vec![Ch::N(d.value())]
        } else if let Some(m) = x.as_match_predicate_node() {
            vec![Ch::N(m.value()), Ch::Opaque]
        } else if let Some(m) = x.as_match_required_node() {
            vec![Ch::N(m.value()), Ch::Opaque]
        } else if let Some(m) = x.as_match_write_node() {
            let call = m.call();
            let arg = call.arguments().and_then(|a| a.arguments().iter().next());
            vec![Ch::Opaque, n(arg)]
        } else if let Some(f) = x.as_for_node() {
            vec![Ch::Opaque, Ch::N(f.collection()), stmts_ch(f.statements())]
        } else if let Some(r) = x.as_range_node() {
            vec![n(r.left()), n(r.right())]
        } else if let Some(m) = x.as_multi_write_node() {
            vec![Ch::Opaque, Ch::N(m.value())]
        } else if let Some(c) = x.as_constant_write_node() {
            vec![Ch::Nil, Ch::Sym("Symbol"), Ch::N(c.value())]
        } else if let Some(c) = x.as_constant_path_write_node() {
            let scope = c.target().parent().map_or(Ch::Opaque, Ch::N);
            vec![scope, Ch::Sym("Symbol"), Ch::N(c.value())]
        } else if let Some(value) = assignment_value(&x) {
            vec![Ch::Sym("Symbol"), Ch::N(value)]
        } else if let Some(value) = op_assignment_value(&x) {
            vec![Ch::Opaque, Ch::Sym("Symbol"), Ch::N(value)]
        } else if let Some((target, value)) = logical_assignment(&x) {
            vec![target, Ch::N(value)]
        } else {
            return None;
        };
        Some(Container::new(kids, false))
    }

    /// The children of a class body with `rescue`/`ensure`: Parser's
    /// `(rescue body resbody... else)` or `(ensure body-or-rescue ensure)`.
    fn rescue_children<'pr>(&self, b: &ruby_prism::BeginNode<'pr>) -> Container<'pr> {
        let body = stmts_ch(b.statements());
        let kids = match (b.rescue_clause(), b.ensure_clause()) {
            (Some(_), Some(e)) => vec![Ch::Opaque, stmts_ch(e.statements())],
            (None, Some(e)) => vec![body, stmts_ch(e.statements())],
            (Some(r), None) => {
                let mut kids = vec![body, Ch::Opaque];
                let mut next = r.subsequent();
                while let Some(r) = next {
                    kids.push(Ch::Opaque);
                    next = r.subsequent();
                }
                kids.push(
                    b.else_clause()
                        .map_or(Ch::Nil, |e| stmts_ch(e.statements())),
                );
                kids
            }
            (None, None) => vec![body],
        };
        Container::new(kids, false)
    }
}

/// The value of a variable assignment (`lvasgn`, `ivasgn`, `gvasgn`,
/// `cvasgn`: a name and the value).
fn assignment_value<'pr>(x: &Node<'pr>) -> Option<Node<'pr>> {
    (x.as_local_variable_write_node().map(|w| w.value()))
        .or_else(|| x.as_instance_variable_write_node().map(|w| w.value()))
        .or_else(|| x.as_global_variable_write_node().map(|w| w.value()))
        .or_else(|| x.as_class_variable_write_node().map(|w| w.value()))
}

/// The value of an `op_asgn` (a target, the operator and the value).
fn op_assignment_value<'pr>(x: &Node<'pr>) -> Option<Node<'pr>> {
    (x.as_local_variable_operator_write_node().map(|w| w.value()))
        .or_else(|| {
            x.as_instance_variable_operator_write_node()
                .map(|w| w.value())
        })
        .or_else(|| {
            x.as_global_variable_operator_write_node()
                .map(|w| w.value())
        })
        .or_else(|| x.as_class_variable_operator_write_node().map(|w| w.value()))
        .or_else(|| x.as_constant_operator_write_node().map(|w| w.value()))
        .or_else(|| x.as_constant_path_operator_write_node().map(|w| w.value()))
        .or_else(|| x.as_call_operator_write_node().map(|w| w.value()))
        .or_else(|| x.as_index_operator_write_node().map(|w| w.value()))
}

/// The target and value of an `or_asgn`/`and_asgn`; a method target is a
/// `send` (a `csend` after `&.`).
fn logical_assignment<'pr>(x: &Node<'pr>) -> Option<(Ch<'pr>, Node<'pr>)> {
    macro_rules! var {
        ($($m:ident),*) => {
            $(if let Some(w) = x.$m() {
                return Some((Ch::Opaque, w.value()));
            })*
        };
    }
    var!(
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node
    );
    let target = |recv: Option<Node<'pr>>, safe: bool, end: usize, name: &'pr [u8]| match recv {
        Some(r) if !safe => Ch::Target(r.location().start() as usize, end, name),
        _ => Ch::Opaque,
    };
    if let Some(w) = x.as_call_or_write_node() {
        let end = w.message_loc().map_or(0, |m| m.end() as usize);
        let t = target(
            w.receiver(),
            w.is_safe_navigation(),
            end,
            w.read_name().as_slice(),
        );
        return Some((t, w.value()));
    }
    if let Some(w) = x.as_call_and_write_node() {
        let end = w.message_loc().map_or(0, |m| m.end() as usize);
        let t = target(
            w.receiver(),
            w.is_safe_navigation(),
            end,
            w.read_name().as_slice(),
        );
        return Some((t, w.value()));
    }
    if let Some(w) = x.as_index_or_write_node() {
        let end = w.closing_loc().end() as usize;
        let t = target(w.receiver(), w.is_safe_navigation(), end, b"[]");
        return Some((t, w.value()));
    }
    if let Some(w) = x.as_index_and_write_node() {
        let end = w.closing_loc().end() as usize;
        let t = target(w.receiver(), w.is_safe_navigation(), end, b"[]");
        return Some((t, w.value()));
    }
    None
}

struct Checker<'a> {
    /// Parser node equality, for conditions ([`super::util::ParserEq::condition_is_branch`]).
    eq: super::util::ParserEq<'a>,
    cfg: &'a Config,
    nodes: &'a super::nodes::NodeIndex<'a>,
    /// [`parser_node_ends`], computed on first use.
    ends: std::cell::OnceCell<Vec<usize>>,
    src: &'a SourceFile,
    raw: &'a [u8],
    comments: Vec<Comment>,
    nlines: usize,
    offenses: Vec<Offense>,
    errors: Vec<super::CopError>,
}

/// The class of the non-node `groupable_accessor?` called `block_type?` on.
type Raised = &'static str;

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        self.src.line_index().line_of(byte)
    }

    /// `class_send_elements`, with the Parser parent of the sends.
    fn on_class<'pr>(&mut self, begin: usize, mut header: Vec<Ch<'pr>>, body: Option<Node<'pr>>) {
        let Some(body) = body else {
            return;
        };
        let (container, only) = if let Some(s) = body.as_statements_node() {
            let mut stmts: Vec<Node<'pr>> = s.body().iter().collect();
            match stmts.len() {
                0 => return,
                1 => {
                    let x = stmts.pop().expect("one statement");
                    if x.as_def_node().is_some_and(|d| d.receiver().is_none()) {
                        return;
                    }
                    let ch = Ch::N(x);
                    if psend(&ch).is_some() {
                        // The body is the class node's last child.
                        header.push(ch);
                        let i = header.len() - 1;
                        (Container::new(header, true), Some(i))
                    } else {
                        let Ch::N(x) = ch else { unreachable!() };
                        match self.cfg.parser_children(x, &self.eq) {
                            Some(c) => (c, None),
                            None => return,
                        }
                    }
                }
                _ => (
                    Container::new(stmts.into_iter().map(Ch::N).collect(), true),
                    None,
                ),
            }
        } else if let Some(b) = body.as_begin_node() {
            (self.cfg.rescue_children(&b), None)
        } else {
            return;
        };
        let ctx = Ctx {
            ck: self,
            c: &container,
        };
        let sends: Vec<usize> = match only {
            Some(i) => vec![i],
            None => (0..container.kids.len())
                .filter(|&i| psend(&container.kids[i]).is_some())
                .collect(),
        };
        let mut found = vec![];
        let mut raised = None;
        for i in sends {
            let p = psend(&container.kids[i]).expect("a send");
            if !p.attribute_accessor() {
                continue;
            }
            match ctx.check(i, &p) {
                Ok(Some(o)) => found.push(o),
                Ok(None) => {}
                Err(class) => {
                    raised = Some(class);
                    break;
                }
            }
        }
        self.offenses.extend(found);
        if let Some(class) = raised {
            // `Commissioner` rescues it; the offenses added so far stay.
            self.errors.push(super::CopError {
                cop: COP_NAME,
                line: Some(super::util::line0(self.src, begin) as u64 + 1),
                column: Some(super::util::column(self.src, begin) as u64),
                class: "NoMethodError".into(),
                message: format!("undefined method `block_type?' for an instance of {class}"),
            });
        }
    }
}

struct Ctx<'a, 'b, 'pr> {
    ck: &'a Checker<'b>,
    c: &'a Container<'pr>,
}

impl<'pr> Ctx<'_, '_, 'pr> {
    fn line(&self, byte: usize) -> usize {
        self.ck.line(byte)
    }

    fn check(&self, i: usize, p: &PSend<'pr>) -> Result<Option<Offense>, Raised> {
        let cfg = self.ck.cfg;
        if self.previous_line_comment(p) || !self.groupable_accessor(i, p)? {
            return Ok(None);
        }
        let offense = if cfg.grouped {
            self.groupable_sibling_accessors(i, p)?.len() > 1
        } else {
            p.args.len() > 1
        };
        if !offense {
            return Ok(None);
        }
        let name = String::from_utf8_lossy(p.name);
        let message = if cfg.grouped {
            format!("Group together all `{name}` attributes.")
        } else {
            format!("Use one attribute per `{name}`.")
        };
        let edit = self.autocorrect(i, p)?;
        Ok(Some(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            p.begin,
            p.end,
            Some(vec![edit]),
        )))
    }

    fn autocorrect(&self, i: usize, p: &PSend<'pr>) -> Result<Edit, Raised> {
        let preferred = self.preferred_accessors(i, p)?;
        Ok(match preferred {
            Some(text) => {
                let end = if self.ck.cfg.grouped {
                    p.end
                } else {
                    self.trailing_argument_comment(p)
                        .map_or(p.end, |c| p.end.max(c.end))
                };
                Edit {
                    begin: p.begin,
                    end,
                    replacement: text,
                    replacement_json: None,
                }
            }
            None => Edit {
                begin: self.left_space_begin(p.begin),
                end: p.end,
                replacement: vec![],
                replacement_json: None,
            },
        })
    }

    /// `range_with_surrounding_space(side: :left)`: back over `[ \t]`, then
    /// over line breaks (a CRLF is one buffer `\n`).
    fn left_space_begin(&self, mut pos: usize) -> usize {
        let raw = self.ck.raw;
        while pos > 0 && matches!(raw[pos - 1], b' ' | b'\t') {
            pos -= 1;
        }
        while pos > 0 && raw[pos - 1] == b'\n' {
            pos -= 1;
            if pos > 0 && raw[pos - 1] == b'\r' {
                pos -= 1;
            }
        }
        pos
    }

    /// `comment_line?(processed_source[node.first_line - 2])`.
    fn previous_line_comment(&self, p: &PSend<'_>) -> bool {
        let n = self.ck.nlines;
        let first = self.line(p.begin);
        // `first_line - 2` is -1 for line 1: Ruby reads the last line.
        let idx = if first == 0 {
            n.checked_sub(1)
        } else {
            Some(first - 1)
        };
        let Some(idx) = idx.filter(|&i| i < n) else {
            return false;
        };
        let line = self.ck.src.line_bytes(idx);
        line.iter()
            .find(|&&b| !super::util::is_space(b))
            .is_some_and(|&b| b == b'#')
    }

    /// `groupable_accessor?`.
    fn groupable_accessor(&self, i: usize, p: &PSend<'_>) -> Result<bool, Raised> {
        if i == 0 {
            return Ok(true);
        }
        let prev = &self.c.kids[i - 1];
        if let Ch::Sym(class) = prev {
            return Err(class);
        }
        let macro_scope = self.c.macro_scope[i - 1];
        // Accessors with Sorbet `sig { ... }` blocks: the block's first
        // `send` child stands for it.
        let prev_send = match self.ck.cfg.block_children(prev) {
            Some(kids) => kids.iter().find_map(psend),
            None => psend(prev),
        };
        let Some(q) = prev_send else {
            return Ok(true);
        };
        // Accessors with RBS::Inline annotations.
        let q_line = self.line(q.begin);
        if self
            .ck
            .comments
            .iter()
            .any(|c| self.line(c.begin) == q_line && c.text(self.ck.raw).starts_with(b"#:"))
        {
            return Ok(false);
        }
        Ok(q.attribute_accessor()
            || (macro_scope && !q.receiver && ACCESS_MODIFIERS.contains(&q.name))
            || self.line(p.begin) as i64 - self.line(q.end) as i64 > 1)
    }

    /// `node_visibility` (`VisibilityHelp`) of a send.
    fn visibility(&self, i: usize) -> &'pr [u8] {
        for j in (0..i).rev() {
            if let Some(q) = psend(&self.c.kids[j])
                && !q.receiver
                && q.args.is_empty()
                && VISIBILITY_SCOPES.contains(&q.name)
            {
                return q.name;
            }
        }
        b"public"
    }

    /// `groupable_sibling_accessor?(node, sibling)`.
    fn groupable_sibling_accessor(
        &self,
        i: usize,
        p: &PSend<'_>,
        j: usize,
    ) -> Result<bool, Raised> {
        let Some(s) = psend(&self.c.kids[j]) else {
            return Ok(false);
        };
        Ok(s.attribute_accessor()
            && s.name == p.name
            && self.visibility(j) == self.visibility(i)
            && self.groupable_accessor(j, &s)?
            && !self.previous_line_comment(&s))
    }

    /// `groupable_sibling_accessors`: the parent's `send` children.
    fn groupable_sibling_accessors(&self, i: usize, p: &PSend<'_>) -> Result<Vec<usize>, Raised> {
        let mut out = vec![];
        for j in 0..self.c.kids.len() {
            if self.groupable_sibling_accessor(i, p, j)? {
                out.push(j);
            }
        }
        Ok(out)
    }

    fn preferred_accessors(&self, i: usize, p: &PSend<'pr>) -> Result<Option<Vec<u8>>, Raised> {
        if !self.ck.cfg.grouped {
            return Ok(Some(self.separate_accessors(p)));
        }
        if self.skip_for_grouping(i, p)? {
            return Ok(None);
        }
        let accessors = self.groupable_sibling_accessors(i, p)?;
        let first = accessors[0];
        let first_send = psend(&self.c.kids[first]).expect("a send");
        Ok(
            if first == i || self.skip_for_grouping(first, &first_send)? {
                Some(self.group_accessors(p, &accessors))
            } else {
                None
            },
        )
    }

    /// `skip_for_grouping?`: a constant and a groupable accessor follow.
    fn skip_for_grouping(&self, i: usize, p: &PSend<'_>) -> Result<bool, Raised> {
        let right = i + 1..self.c.kids.len();
        if !right.clone().any(|j| {
            matches!(&self.c.kids[j], Ch::N(n) if n.as_constant_write_node().is_some()
                || n.as_constant_path_write_node().is_some())
        }) {
            return Ok(false);
        }
        for j in right {
            if self.groupable_sibling_accessor(i, p, j)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn source(&self, begin: usize, end: usize) -> Vec<u8> {
        let mut out = vec![];
        self.ck.src.buffer_bytes(begin, end, &mut out);
        out
    }

    fn group_accessors(&self, p: &PSend<'_>, accessors: &[usize]) -> Vec<u8> {
        let mut names: Vec<Vec<u8>> = vec![];
        for &j in accessors {
            let s = psend(&self.c.kids[j]).expect("a send");
            for a in &s.args {
                let l = a.location();
                let text = self.source(l.start() as usize, l.end() as usize);
                if !names.contains(&text) {
                    names.push(text);
                }
            }
        }
        let mut out = p.name.to_vec();
        out.push(b' ');
        out.extend(names.join(&b", "[..]));
        out
    }

    fn separate_accessors(&self, p: &PSend<'pr>) -> Vec<u8> {
        let src = self.ck.raw;
        let comments = self.argument_comments(p);
        let first = super::util::parser_sexp(src, &p.args[0]);
        let column = super::util::column(self.ck.src, p.begin);
        let indent = vec![b' '; column];
        let mut lines: Vec<Vec<u8>> = vec![];
        for (k, arg) in p.args.iter().enumerate() {
            let mut arg_lines: Vec<Vec<u8>> = comments[k]
                .iter()
                .map(|&c| {
                    let c = self.ck.comments[c];
                    self.source(c.begin, c.end)
                })
                .collect();
            let l = arg.location();
            let mut decl = p.name.to_vec();
            decl.push(b' ');
            decl.extend(self.source(l.start() as usize, l.end() as usize));
            arg_lines.push(decl);
            // `arg == node.first_argument` compares structurally.
            let is_first = k == 0 || super::util::parser_sexp(src, arg) == first;
            for line in arg_lines {
                if is_first {
                    lines.push(line);
                } else {
                    let mut l = indent.clone();
                    l.extend(line);
                    lines.push(l);
                }
            }
        }
        lines.join(&b'\n')
    }

    /// `trailing_argument_comment`: the first argument comment (the last of
    /// each argument's) that starts after the send.
    fn trailing_argument_comment(&self, p: &PSend<'pr>) -> Option<Comment> {
        let comments = self.argument_comments(p);
        comments
            .iter()
            .filter_map(|cs| cs.last())
            .map(|&c| self.ck.comments[c])
            .find(|c| c.begin >= p.end)
    }

    /// `processed_source.ast_with_comments[arg]` for each argument (indices
    /// into the file's comments).
    fn argument_comments(&self, p: &PSend<'pr>) -> Vec<Vec<usize>> {
        let comments = &self.ck.comments;
        let mut out = vec![vec![]; p.args.len()];
        // The send (or a node before it) took every comment before it.
        let mut ptr = comments.partition_point(|c| c.begin < p.begin);
        let first_line = self.line(p.begin);
        let line_start = super::util::line_start_of(self.ck.src, p.begin);
        let ends = self.ck.ends.get_or_init(|| parser_node_ends(self.ck.nodes));
        let k = ends.partition_point(|&e| e < line_start);
        let node_before = ends.get(k).is_some_and(|&e| e <= p.begin);
        // A node that ends on this line before the send decorates itself
        // with this line's comment (a keyword or bracket before the send,
        // `begin; `, `(`, `[`, `defined?(`, does not).
        if node_before
            && comments
                .get(ptr)
                .is_some_and(|c| self.line(c.begin) == first_line)
        {
            ptr += 1;
        }
        let Some(c) = comments.get(ptr) else {
            return out;
        };
        if self.line(c.begin) > self.line(p.end) {
            return out;
        }
        let mut a = Associator {
            ck: self.ck,
            ptr,
            out: &mut out,
        };
        for (k, arg) in p.args.iter().enumerate() {
            a.visit(arg, Some(k));
        }
        out
    }
}

/// `Parser::Source::Comment::Associator#visit` over argument subtrees.
struct Associator<'a, 'b> {
    ck: &'a Checker<'b>,
    ptr: usize,
    out: &'a mut Vec<Vec<usize>>,
}

impl Associator<'_, '_> {
    fn current(&self) -> Option<Comment> {
        self.ck.comments.get(self.ptr).copied()
    }

    fn take(&mut self, top: Option<usize>) {
        if let Some(k) = top {
            self.out[k].push(self.ptr);
        }
        self.ptr += 1;
    }

    fn visit(&mut self, node: &Node<'_>, top: Option<usize>) {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        // A Parser `begin` takes no leading comments.
        if node.as_parentheses_node().is_none() {
            while self.current().is_some_and(|c| c.end <= begin) {
                self.take(top);
            }
        }
        let Some(c) = self.current() else {
            return;
        };
        let last_line = self.ck.line(end);
        if self.ck.line(c.begin) <= last_line || heredoc(node) {
            for kid in children(node) {
                self.visit(&kid, None);
            }
            while self.current().is_some_and(|c| c.end <= end) {
                self.take(top);
            }
            while self
                .current()
                .is_some_and(|c| self.ck.line(c.begin) == last_line)
            {
                self.take(top);
            }
        }
    }
}

/// The end offsets of the file's Parser nodes, sorted: Prism's nodes
/// (whose ends are Parser's, but for the parameters of numbered and `it`
/// blocks, which Parser does not have), plus the Parser-only `send` or
/// `super` of a call with a literal block and `->`'s `(send nil :lambda)`.
fn parser_node_ends(nodes: &super::nodes::NodeIndex<'_>) -> Vec<usize> {
    struct Ends(Vec<usize>);
    impl Ends {
        fn add(&mut self, node: &Node<'_>) {
            if node.as_numbered_parameters_node().is_some()
                || node.as_it_parameters_node().is_some()
            {
                return;
            }
            self.0.push(node.location().end() as usize);
            if let Some(call) = node.as_call_node() {
                if super::util::literal_block(&call).is_some() {
                    self.0.push(super::util::send_range(&call).1);
                }
            } else if let Some(l) = node.as_lambda_node() {
                self.0.push(l.operator_loc().end() as usize);
            } else if let Some(s) = node.as_super_node() {
                if s.block().is_some_and(|b| b.as_block_node().is_some()) {
                    self.0.push(s.keyword_loc().end() as usize);
                    if let Some(r) = s.rparen_loc() {
                        self.0.push(r.end() as usize);
                    }
                }
            } else if let Some(s) = node.as_forwarding_super_node()
                && s.block().is_some()
            {
                self.0.push(s.keyword_loc().end() as usize);
            }
        }
    }
    let mut e = Ends(vec![]);
    // The nodes the old walk's enter hooks saw (sorted below, so the
    // order is moot).
    for (id, node) in nodes.iter() {
        if nodes.entered(id) {
            e.add(node);
        }
    }
    e.0.sort_unstable();
    e.0.dedup();
    e.0
}

fn heredoc(node: &Node<'_>) -> bool {
    let opening = (node.as_string_node().and_then(|s| s.opening_loc()))
        .or_else(|| {
            node.as_interpolated_string_node()
                .and_then(|s| s.opening_loc())
        })
        .or_else(|| node.as_x_string_node().map(|s| s.opening_loc()))
        .or_else(|| {
            node.as_interpolated_x_string_node()
                .map(|s| s.opening_loc())
        });
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

/// A node's direct children, with `StatementsNode`/`ArgumentsNode` (which
/// Parser does not have) replaced by their own children.
fn children<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    struct Kids<'pr> {
        depth: usize,
        /// Per entered node: whether it was flattened (depth unchanged).
        stack: Vec<bool>,
        out: Vec<Node<'pr>>,
    }
    impl<'pr> Visit<'pr> for Kids<'pr> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            if self.depth == 1
                && (node.as_statements_node().is_some() || node.as_arguments_node().is_some())
            {
                self.stack.push(true);
                return;
            }
            if self.depth == 1 {
                self.out.push(node);
            }
            self.stack.push(false);
            self.depth += 1;
        }

        fn visit_branch_node_leave(&mut self) {
            if !self.stack.pop().unwrap_or(false) {
                self.depth -= 1;
            }
        }

        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            if self.depth == 1 {
                self.out.push(node);
            }
        }
    }
    let mut k = Kids {
        depth: 0,
        stack: vec![],
        out: vec![],
    };
    k.visit(node);
    k.out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(src: &str, grouped: bool) -> Vec<(usize, usize, String, String)> {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let cfg = Config {
            grouped,
            numblock: true,
            itblock: false,
        };
        let mut offs: Vec<_> = run(
            &source,
            &parse,
            &crate::cops::nodes::NodeIndex::build(&parse.node()),
            &cfg,
            crate::cops::util::ParserEq::plain(src.as_bytes()),
        )
        .0
        .into_iter()
        .map(|o| {
            let e = &o.edits[0];
            let mut fixed = src.as_bytes().to_vec();
            fixed.splice(e.begin..e.end, e.replacement.iter().copied());
            (o.begin, o.end, o.message, String::from_utf8(fixed).unwrap())
        })
        .collect();
        offs.sort();
        offs
    }

    #[test]
    fn grouped() {
        let src = "class Foo\n  attr_reader :a\n  attr_reader :b\nend\n";
        let o = check(src, true);
        assert_eq!(o.len(), 2);
        assert_eq!(o[0].2, "Group together all `attr_reader` attributes.");
        assert_eq!(
            o[0].3,
            "class Foo\n  attr_reader :a, :b\n  attr_reader :b\nend\n"
        );
        assert_eq!(o[1].3, "class Foo\n  attr_reader :a\nend\n");
    }

    #[test]
    fn separated_with_comments() {
        let src = "class Foo\n  attr_reader :a, # c1\n              :b\nend\n";
        let o = check(src, false);
        assert_eq!(o.len(), 1);
        assert_eq!(
            o[0].3,
            "class Foo\n  # c1\nattr_reader :a\n  attr_reader :b\nend\n"
        );
        let src = "class Foo\n  attr_reader :a, :b # c\nend\n";
        let o = check(src, false);
        assert_eq!(
            o[0].3,
            "class Foo\n  # c\nattr_reader :a\n  attr_reader :b\nend\n"
        );
        // No node ends before the send on its line: the comment is the
        // first argument's, and the replaced range swallows the `)`.
        let src = "class Foo\n  (attr_reader :a, :b) # c\nend\n";
        let o = check(src, false);
        assert_eq!(
            o[0].3,
            "class Foo\n  (# c\nattr_reader :a\n   attr_reader :b\nend\n"
        );
        // `Foo` ends before it and takes the comment.
        let src = "class Foo; attr_reader :a, :b; end # c\n";
        let o = check(src, false);
        assert_eq!(
            o[0].3,
            "class Foo; attr_reader :a\n           attr_reader :b; end # c\n"
        );
        // So does the `foo` of `foo { ... }`.
        let src = "class Foo\n  foo { attr_reader :a, :b } # c\nend\n";
        let o = check(src, false);
        assert_eq!(
            o[0].3,
            "class Foo\n  foo { attr_reader :a\n        attr_reader :b } # c\nend\n"
        );
    }

    #[test]
    fn symbol_sibling_raises() {
        let src = "class Foo\n  x = attr_reader :a, :b\nend\n";
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let cfg = Config {
            grouped: false,
            numblock: true,
            itblock: false,
        };
        let (offs, errs) = run(
            &source,
            &parse,
            &crate::cops::nodes::NodeIndex::build(&parse.node()),
            &cfg,
            crate::cops::util::ParserEq::plain(src.as_bytes()),
        );
        assert!(offs.is_empty());
        assert_eq!(errs.len(), 1);
        assert_eq!((errs[0].line, errs[0].column), (Some(1), Some(0)));
        assert_eq!(
            errs[0].message,
            "undefined method `block_type?' for an instance of Symbol"
        );
    }

    #[test]
    fn sig_and_superclass() {
        let src = "class Foo\n  sig { x }\n  attr_reader :a\n  attr_reader :b\nend\n";
        assert_eq!(check(src, true).len(), 0);
        let src = "class Foo < Struct.new(:x)\n  attr_reader :a, :b\nend\n";
        assert_eq!(check(src, false).len(), 0);
    }
}
