//! `Style/BisectedAttrAccessor`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_class`/`on_sclass`/`on_module` for
//! every class, singleton class and module. It takes the Parser node of the
//! body (`class_def`) and collects the macros (`attr_reader`, `attr_writer`,
//! `attr`, any receiver, by `method?`) among `[class_def]` when it is a
//! `send`, or else among `class_def.each_child_node(:send)`; a `def` body
//! (and an empty one) has none. The macros are grouped by
//! `VisibilityHelp#node_visibility`, and in each group the attribute sources
//! that both a reader (`attr_reader`/`attr`) and a writer name are reported,
//! at every macro that names them.
//!
//! Parser-vs-Prism mapping:
//!
//! * The body: Prism's `StatementsNode` is the one statement itself, or a
//!   `begin` whose children are the statements when there are several. A
//!   body with `rescue`/`ensure` (Prism's implicit `BeginNode`) is Parser's
//!   `(ensure (rescue body resbody... else) ensure_body)`: its direct
//!   children are the clause bodies, each again one statement or a `begin`.
//! * `each_child_node(:send)` on a body that is a single statement other
//!   than a `send` looks at that node's direct Parser children (never
//!   deeper: a `when` body is a child of the `when`, not of the `case`).
//!   They are rebuilt here for every node type that can have an expression
//!   child: `(...)` and `begin ... end` (the statements), `if`/`unless`/
//!   ternary (`unless` swaps its branches in Parser), `&&`/`||`,
//!   `while`/`until`, `for`, `case`/`case ... in` (subject and `else`),
//!   arrays, ranges, flip-flops, `return`/`next`/`break`/`yield`/`super`
//!   arguments, blocks and lambdas (`(block send args body)`, where the
//!   `send` is the call without its block), `&.` calls (receiver and
//!   arguments), `rescue` modifiers, `defined?`, splats, pattern matches,
//!   `=~` captures, assignments of every kind (their value; a `casgn` also
//!   its scope), `defs` (receiver and body) and nested class, module and
//!   singleton class bodies. Literals, variables and the like have no
//!   expression children.
//! * A Parser `send` is a `CallNode` without `&.` and without a literal
//!   block (that is a `block` node, whose `send` child is the call without
//!   the block). Its arguments include a `&blk` block pass.
//! * `node_visibility` of a `send` is the method name of the nearest left
//!   sibling that is `(send nil? {:private :protected :public})` (no
//!   arguments, no block), else `:public`; siblings are the Parser
//!   children of the macro's parent, in Parser order.
//!
//! Upstream quirks kept: attributes are keyed by their source text
//! (`:a`, `"a"` and `'a'` differ), and a macro naming one source twice only
//! reports the last occurrence (`to_h` keeps the last value).
//!
//! Autocorrect: the offenses are added without a corrector, so they are
//! not correctable. Upstream corrects separately in `after_class` (and
//! `after_sclass`/`after_module`), after the body's nested classes have
//! been visited, with one `Base#correct(range)` per macro to rewrite
//! ([`super::FileContext::correct`]: tied to no offense, so no directive
//! check). The macros come in `@macros_to_rewrite` set order: visibility
//! groups in order of first appearance, then the group's macros. `range` is
//! the macro's whole lines with the final newline:
//!
//! * a writer naming only bisected attributes: `remove(range)`;
//! * another writer: `replace(node, "attr_writer <rest>")`;
//! * a reader naming only bisected attributes:
//!   `replace(range, "<indent>attr_accessor <bisected>\n")`;
//! * another reader: `insert_before(node, "attr_accessor <bisected>\n")`,
//!   then `replace(node, "<indent>attr_reader <rest>")`.
//!
//! The names are the arguments' buffer bytes, joined with `, `; `<indent>`
//! is as many spaces as the macro's column. A clobbering `correct` ends its
//! class's corrections (a `ClobberingError` at the class node). Parser's
//! `unless` holds its `else` branch before its body, so the walk visits
//! them in that order.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{BeginNode, CallNode, Node, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/BisectedAttrAccessor";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BisectedAttrAccessor),
    notes: "0 diffs: spec corpus, 5 repos (default + src), adversarial body shapes; no options; corrects natively in `after_class` (tied to no offense)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct BisectedAttrAccessor;

impl super::NativeCop for BisectedAttrAccessor {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let source = file.autocorrect.then_some(file.source);
        let binary = file.source.encoding().is_binary();
        let (offenses, corrections) = run(&file.parse.node(), &file.source.raw, source, binary);
        for (visited_at, c) in corrections {
            file.correct(visited_at, c);
        }
        offenses
    }
}

/// Runs the cop over one parsed file (offenses only).
#[cfg(test)]
fn check(root: &Node<'_>, src: &[u8], binary: bool) -> Vec<Offense> {
    run(root, src, None, binary).0
}

/// The offenses, and with `source` the corrections `after_class` makes
/// (each with the start of its class node).
fn run(
    root: &Node<'_>,
    src: &[u8],
    source: Option<&SourceFile>,
    binary: bool,
) -> (Vec<Offense>, Vec<(usize, Corrector)>) {
    let mut v = Checker {
        src,
        source,
        binary,
        offenses: vec![],
        seen: HashSet::new(),
        corrections: vec![],
    };
    v.visit(root);
    (v.offenses, v.corrections)
}

struct Checker<'s> {
    src: &'s [u8],
    /// Set when correcting.
    source: Option<&'s SourceFile>,
    /// The source is `# encoding: binary`.
    binary: bool,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
    corrections: Vec<(usize, Corrector)>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        let rewrites = self.on_class(node.body());
        ruby_prism::visit_class_node(self, node);
        self.after_class(node.location().start() as usize, rewrites);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        let rewrites = self.on_class(node.body());
        ruby_prism::visit_module_node(self, node);
        self.after_class(node.location().start() as usize, rewrites);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        let rewrites = self.on_class(node.body());
        ruby_prism::visit_singleton_class_node(self, node);
        self.after_class(node.location().start() as usize, rewrites);
    }

    /// Parser's `(if cond else_body body)`: the walk (and so the order of
    /// the classes' `after_class`) takes the `else` branch first.
    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

/// A Prism subtree seen as one Parser node.
enum Parsed<'pr> {
    Nil,
    One(Node<'pr>),
    /// An implicit `begin` holding several statements.
    Begin(Vec<Node<'pr>>),
    /// A `rescue` or `ensure` node, with its Parser children.
    Clauses(Vec<Option<Node<'pr>>>),
}

/// One macro: its call and its visibility.
struct Macro<'pr> {
    call: CallNode<'pr>,
    visibility: &'static str,
}

/// A macro in `@macros_to_rewrite`, as byte ranges.
struct Rewrite {
    /// The `send` node.
    node: (usize, usize),
    writer: bool,
    /// `bisection`: the bisected attributes it names, in bisection order.
    bisected: Vec<(usize, usize)>,
    /// `rest`: its other attributes (`attr_names - bisected_names`).
    rest: Vec<(usize, usize)>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let loc = node.location();
    (loc.start() as usize, loc.end() as usize)
}

impl<'s> Checker<'s> {
    /// `on_class`: registers the offenses and returns the macros to
    /// rewrite.
    fn on_class(&mut self, body: Option<Node<'_>>) -> Vec<Rewrite> {
        let mut rewrites = vec![];
        let macros = find_macros(body_of(body));
        // `group_by(&:visibility)`: groups in order of first appearance.
        let mut groups: Vec<(&str, Vec<&Macro<'_>>)> = vec![];
        for m in &macros {
            match groups.iter_mut().find(|(v, _)| *v == m.visibility) {
                Some((_, g)) => g.push(m),
                None => groups.push((m.visibility, vec![m])),
            }
        }
        for (_, group) in groups {
            let attrs: Vec<Vec<(&[u8], Node<'_>)>> =
                group.iter().map(|m| attrs_of(&m.call, self.src)).collect();
            // `readers.flat_map(&:attr_names) & writers.flat_map(&:attr_names)`
            let mut bisected: Vec<&[u8]> = vec![];
            for (m, a) in group.iter().zip(&attrs) {
                if !is_reader(&m.call) {
                    continue;
                }
                for (name, _) in a {
                    let in_writer = group
                        .iter()
                        .zip(&attrs)
                        .any(|(w, wa)| is_writer(&w.call) && wa.iter().any(|(n, _)| n == name));
                    if in_writer && !bisected.contains(name) {
                        bisected.push(name);
                    }
                }
            }
            if bisected.is_empty() {
                continue;
            }
            for (m, a) in group.iter().zip(&attrs) {
                // `attrs.slice(*bisected).values`
                let mut bisection = vec![];
                for name in &bisected {
                    if let Some((_, node)) = a.iter().find(|(n, _)| n == name) {
                        self.register(node, name);
                        bisection.push(range(node));
                    }
                }
                if bisection.is_empty() {
                    continue;
                }
                let rest = a
                    .iter()
                    .filter(|(n, _)| !bisected.contains(n))
                    .map(|(_, node)| range(node))
                    .collect();
                rewrites.push(Rewrite {
                    node: super::util::send_range(&m.call),
                    writer: is_writer(&m.call),
                    bisected: bisection,
                    rest,
                });
            }
        }
        rewrites
    }

    /// `after_class`: one `correct(range)` per macro.
    fn after_class(&mut self, visited_at: usize, rewrites: Vec<Rewrite>) {
        let Some(source) = self.source else {
            return;
        };
        let src = self.src;
        for m in rewrites {
            let (begin, end) = m.node;
            let range = whole_lines(src, begin, end);
            let names = |ranges: &[(usize, usize)]| {
                let mut out = vec![];
                for (i, &(b, e)) in ranges.iter().enumerate() {
                    if i > 0 {
                        out.extend_from_slice(b", ");
                    }
                    source.buffer_bytes(b, e, &mut out);
                }
                out
            };
            let mut c = Corrector::new(src.len());
            let ok = if m.writer {
                if m.rest.is_empty() {
                    c.remove(range.0, range.1)
                } else {
                    let mut text = b"attr_writer ".to_vec();
                    text.extend(names(&m.rest));
                    c.replace(begin, end, text)
                }
            } else {
                let indent = " ".repeat(source.line_index().line_col(begin).1);
                let mut accessor = b"attr_accessor ".to_vec();
                accessor.extend(names(&m.bisected));
                accessor.push(b'\n');
                if m.rest.is_empty() {
                    let mut text = indent.into_bytes();
                    text.extend(accessor);
                    c.replace(range.0, range.1, text)
                } else {
                    let mut text = indent.into_bytes();
                    text.extend_from_slice(b"attr_reader ");
                    text.extend(names(&m.rest));
                    c.insert_before(begin, end, accessor)
                        .and_then(|()| c.replace(begin, end, text))
                }
            };
            if ok.is_ok() {
                self.corrections.push((visited_at, c));
            }
        }
    }

    fn register(&mut self, node: &Node<'_>, name: &[u8]) {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if !self.seen.insert((begin, end)) {
            return;
        }
        // `attr.source`
        let name = crate::source::Quote::of_bytes(name, self.binary);
        let message = format!("Combine both accessors into `attr_accessor {}`.", name.text);
        self.offenses.push(
            super::util::offense(COP_NAME, Severity::Convention, message, begin, end, None)
                .with_message_state(name.state(crate::rstring::State::FORMATTED_BINARY)),
        );
    }
}

/// `range_by_whole_lines(range, include_final_newline: true)`: from the
/// start of `begin`'s line through the newline ending `end`'s line, clipped
/// to the source (the `\r` of a `\r\n` is inside it).
fn whole_lines(src: &[u8], begin: usize, end: usize) -> (usize, usize) {
    let start = src[..begin]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    let stop = match src[end..].iter().position(|&b| b == b'\n') {
        Some(i) => end + i + 1,
        None => src.len(),
    };
    (start, stop)
}

/// `Macro#attrs`: `node.arguments.to_h { |attr| [attr.source, attr] }`, in
/// first-insertion order with the last node for each source.
fn attrs_of<'pr>(call: &CallNode<'pr>, src: &'pr [u8]) -> Vec<(&'pr [u8], Node<'pr>)> {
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
    let mut out: Vec<(&[u8], Node<'pr>)> = vec![];
    for arg in args {
        let loc = arg.location();
        let source = &src[loc.start() as usize..loc.end() as usize];
        match out.iter_mut().find(|(s, _)| *s == source) {
            Some(slot) => slot.1 = arg,
            None => out.push((source, arg)),
        }
    }
    out
}

fn is_reader(call: &CallNode<'_>) -> bool {
    matches!(call.name().as_slice(), b"attr_reader" | b"attr")
}

fn is_writer(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"attr_writer"
}

/// `Macro.macro?`
fn is_macro_name(call: &CallNode<'_>) -> bool {
    is_reader(call) || is_writer(call)
}

/// The call as a Parser `send` (not `csend`, not wrapped in a `block`).
fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    Some(call)
}

/// `visibility_block?`: `(send nil? {:private :protected :public})`.
fn visibility_block(call: &CallNode<'_>) -> Option<&'static str> {
    if call.receiver().is_some() || super::util::has_parser_args(call) {
        return None;
    }
    match call.name().as_slice() {
        b"private" => Some("private"),
        b"protected" => Some("protected"),
        b"public" => Some("public"),
        _ => None,
    }
}

/// Prism statements as one Parser node.
fn statements<'pr>(stmts: Option<StatementsNode<'pr>>) -> Parsed<'pr> {
    let Some(stmts) = stmts else {
        return Parsed::Nil;
    };
    let mut body: Vec<Node<'pr>> = stmts.body().iter().collect();
    match body.len() {
        0 => Parsed::Nil,
        1 => Parsed::One(body.pop().unwrap()),
        _ => Parsed::Begin(body),
    }
}

/// A class/module body or statements-holding node as one Parser node.
fn body_of(body: Option<Node<'_>>) -> Parsed<'_> {
    let Some(body) = body else {
        return Parsed::Nil;
    };
    if let Some(s) = body.as_statements_node() {
        return statements(Some(s));
    }
    if let Some(b) = body.as_begin_node() {
        return implicit_begin(&b);
    }
    Parsed::One(body)
}

/// A `BeginNode` without the `begin` keyword (a body with `rescue`, `else`
/// or `ensure` clauses): Parser's `rescue`/`ensure` node.
fn implicit_begin<'pr>(b: &BeginNode<'pr>) -> Parsed<'pr> {
    let main = statements(b.statements());
    let inner = match b.rescue_clause() {
        Some(r) => {
            let mut children = vec![single(main)];
            // `resbody` nodes are never `send`s.
            let mut clause = Some(r);
            while let Some(c) = clause {
                children.push(None);
                clause = c.subsequent();
            }
            children.push(single(statements(
                b.else_clause().and_then(|e| e.statements()),
            )));
            Parsed::Clauses(children)
        }
        None => main,
    };
    match b.ensure_clause() {
        Some(e) => {
            let ensure_body = statements(e.statements());
            let first = match inner {
                Parsed::Clauses(_) => None,
                other => single(other),
            };
            Parsed::Clauses(vec![first, single(ensure_body)])
        }
        None => inner,
    }
}

/// The node that a Parser child is when it can be a `send` (an implicit
/// `begin` or a `rescue` never is).
fn single(p: Parsed<'_>) -> Option<Node<'_>> {
    match p {
        Parsed::One(n) => Some(n),
        _ => None,
    }
}

/// `find_macros`: the macros among the body's `send` children.
fn find_macros<'pr>(class_def: Parsed<'pr>) -> Vec<Macro<'pr>> {
    let children: Vec<Option<CallNode<'pr>>> = match class_def {
        Parsed::Nil => return vec![],
        Parsed::Begin(v) => v.iter().map(as_send).collect(),
        Parsed::Clauses(c) => c.iter().map(|n| n.as_ref().and_then(as_send)).collect(),
        Parsed::One(node) => {
            // `def_type?` (a `defs` is not one).
            if node.as_def_node().is_some_and(|d| d.receiver().is_none()) {
                return vec![];
            }
            if let Some(call) = as_send(&node) {
                // `[class_def]`: the visibility is that of a lone macro, whose
                // left siblings are the class's name and superclass; a lone
                // macro is never bisected, so it does not matter.
                return if is_macro_name(&call) {
                    vec![Macro {
                        call,
                        visibility: "public",
                    }]
                } else {
                    vec![]
                };
            }
            parser_children(&node)
        }
    };
    let mut out = vec![];
    // The nearest left sibling that is a `visibility_block?`.
    let mut visibility = "public";
    for call in children.into_iter().flatten() {
        if is_macro_name(&call) {
            out.push(Macro { call, visibility });
        } else if let Some(v) = visibility_block(&call) {
            visibility = v;
        }
    }
    out
}

/// The Parser children of a node that is not a `send`, for the node types
/// that can have two or more expression children (see the module docs),
/// each as the `send` it is, if it is one.
fn parser_children<'pr>(node: &Node<'pr>) -> Vec<Option<CallNode<'pr>>> {
    if let Some(call) = node.as_call_node()
        && let Some(block) = super::util::literal_block(&call)
    {
        // `(block send args body)`; the `send` is the call without its
        // block (a `csend` when it uses `&.`).
        let body = body_single(block.body());
        let send = (!call.is_safe_navigation()).then_some(call);
        return vec![send, None, body.as_ref().and_then(as_send)];
    }
    expression_children(node)
        .iter()
        .map(|c| c.as_ref().and_then(as_send))
        .collect()
}

/// A `def`/block/lambda/class body as the Parser node it is, when that is
/// one statement (a `rescue` or several statements never are a `send`).
fn body_single(body: Option<Node<'_>>) -> Option<Node<'_>> {
    single(statements(body?.as_statements_node()))
}

/// The value of an assignment node (variables, constants, attributes and
/// index targets, plain or with an operator, `||=`, `&&=`).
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
    );
    None
}

fn expression_children<'pr>(node: &Node<'pr>) -> Vec<Option<Node<'pr>>> {
    let begin_children = |p: Parsed<'pr>| -> Vec<Option<Node<'pr>>> {
        match p {
            Parsed::Begin(v) => v.into_iter().map(Some).collect(),
            Parsed::One(n) => vec![Some(n)],
            _ => vec![],
        }
    };
    if let Some(p) = node.as_parentheses_node() {
        // `(begin ...)`, even around one statement.
        return match p.body() {
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().map(Some).collect(),
                None => vec![Some(b)],
            },
            None => vec![],
        };
    }
    if let Some(b) = node.as_begin_node() {
        // `kwbegin`: the statements, or a `rescue`/`ensure` node.
        if b.rescue_clause().is_some() || b.ensure_clause().is_some() || b.else_clause().is_some() {
            return vec![];
        }
        return begin_children(statements(b.statements()));
    }
    if let Some(n) = node.as_if_node() {
        let else_branch = n.subsequent().and_then(|s| match s.as_else_node() {
            Some(e) => single(statements(e.statements())),
            // `elsif`: a nested `if`.
            None => Some(s),
        });
        return vec![
            Some(n.predicate()),
            single(statements(n.statements())),
            else_branch,
        ];
    }
    if let Some(n) = node.as_unless_node() {
        let else_branch = n
            .else_clause()
            .and_then(|e| single(statements(e.statements())));
        return vec![
            Some(n.predicate()),
            else_branch,
            single(statements(n.statements())),
        ];
    }
    if let Some(n) = node.as_and_node() {
        return vec![Some(n.left()), Some(n.right())];
    }
    if let Some(n) = node.as_or_node() {
        return vec![Some(n.left()), Some(n.right())];
    }
    if let Some(n) = node.as_while_node() {
        return vec![Some(n.predicate()), single(statements(n.statements()))];
    }
    if let Some(n) = node.as_until_node() {
        return vec![Some(n.predicate()), single(statements(n.statements()))];
    }
    if let Some(n) = node.as_array_node() {
        return n.elements().iter().map(Some).collect();
    }
    if let Some(n) = node.as_range_node() {
        return vec![n.left(), n.right()];
    }
    if let Some(n) = node.as_flip_flop_node() {
        return vec![n.left(), n.right()];
    }
    // `(case subject when... else)`, `(case_match subject in_pattern... else)`:
    // `when`/`in` nodes are never `send`s.
    if let Some(n) = node.as_case_node() {
        let mut out = vec![n.predicate()];
        out.extend(n.conditions().iter().map(|_| None));
        out.push(
            n.else_clause()
                .and_then(|e| single(statements(e.statements()))),
        );
        return out;
    }
    if let Some(n) = node.as_case_match_node() {
        let mut out = vec![n.predicate()];
        out.extend(n.conditions().iter().map(|_| None));
        out.push(
            n.else_clause()
                .and_then(|e| single(statements(e.statements()))),
        );
        return out;
    }
    // Keywords whose children are their arguments.
    let args = |a: Option<ruby_prism::ArgumentsNode<'pr>>| -> Vec<Option<Node<'pr>>> {
        a.map(|a| a.arguments().iter().map(Some).collect())
            .unwrap_or_default()
    };
    if let Some(n) = node.as_return_node() {
        return args(n.arguments());
    }
    if let Some(n) = node.as_next_node() {
        return args(n.arguments());
    }
    if let Some(n) = node.as_break_node() {
        return args(n.arguments());
    }
    if let Some(n) = node.as_yield_node() {
        return args(n.arguments());
    }
    if let Some(n) = node.as_super_node() {
        return match n.block().and_then(|b| b.as_block_node()) {
            // `(block (super ...) args body)`
            Some(b) => vec![None, None, body_single(b.body())],
            // A `&blk` block pass is an argument, never a `send`.
            None => args(n.arguments()),
        };
    }
    if let Some(n) = node.as_forwarding_super_node() {
        return match n.block() {
            Some(b) => vec![None, None, body_single(b.body())],
            None => vec![],
        };
    }
    if let Some(n) = node.as_lambda_node() {
        // `(block (lambda) args body)`
        return vec![None, None, body_single(n.body())];
    }
    if let Some(n) = node.as_for_node() {
        return vec![
            None,
            Some(n.collection()),
            single(statements(n.statements())),
        ];
    }
    if let Some(n) = node.as_rescue_modifier_node() {
        // `(rescue expr (resbody nil nil rescue_expr) nil)`
        return vec![Some(n.expression()), None, None];
    }
    if let Some(n) = node.as_defined_node() {
        return vec![Some(n.value())];
    }
    if let Some(n) = node.as_splat_node() {
        return vec![n.expression()];
    }
    if let Some(n) = node.as_match_predicate_node() {
        return vec![Some(n.value()), None];
    }
    if let Some(n) = node.as_match_required_node() {
        return vec![Some(n.value()), None];
    }
    if let Some(n) = node.as_match_write_node() {
        // `(match_with_lvasgn regexp value)`
        let call = n.call();
        let mut out = vec![None];
        out.extend(args(call.arguments()));
        return out;
    }
    if let Some(n) = node.as_multi_write_node() {
        return vec![None, Some(n.value())];
    }
    if let Some(n) = node.as_def_node() {
        // `(defs receiver name args body)`; a plain `def` has none.
        return vec![n.receiver(), None, body_single(n.body())];
    }
    if let Some(n) = node.as_class_node() {
        return vec![None, n.superclass(), body_single(n.body())];
    }
    if let Some(n) = node.as_module_node() {
        return vec![None, body_single(n.body())];
    }
    if let Some(n) = node.as_singleton_class_node() {
        return vec![Some(n.expression()), body_single(n.body())];
    }
    if let Some(n) = node.as_constant_path_write_node() {
        // `(casgn scope name value)`
        return vec![n.target().parent(), None, Some(n.value())];
    }
    if let Some(value) = assignment_value(node) {
        // `(lvasgn name value)`, `(op_asgn target op value)` and the like:
        // the target is never a `send` with arguments.
        return vec![None, Some(value)];
    }
    if let Some(call) = node.as_call_node() {
        // `csend`: the receiver and the arguments.
        let mut out: Vec<Option<Node<'pr>>> = vec![call.receiver()];
        if let Some(a) = call.arguments() {
            out.extend(a.arguments().iter().map(Some));
        }
        return out;
    }
    vec![]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&result.node(), src.as_bytes(), false);
        crate::offense::sort(&mut offs);
        offs.into_iter()
            .map(|o| {
                let line = src[..o.begin].matches('\n').count() + 1;
                (
                    line,
                    o.begin - src[..o.begin].rfind('\n').map_or(0, |i| i + 1),
                    o.message,
                )
            })
            .collect()
    }

    fn cols(src: &str) -> Vec<(usize, usize)> {
        run(src).into_iter().map(|(l, c, _)| (l, c)).collect()
    }

    #[test]
    fn basic() {
        let src = "class Foo\n  attr_reader :bar\n  attr_writer :bar\nend\n";
        assert_eq!(
            run(src),
            vec![
                (
                    2,
                    14,
                    "Combine both accessors into `attr_accessor :bar`.".into()
                ),
                (
                    3,
                    14,
                    "Combine both accessors into `attr_accessor :bar`.".into()
                ),
            ]
        );
        assert_eq!(cols("class Foo\n  attr_reader :a\nend\n"), vec![]);
    }

    /// The source after merging the corrections in order, as the runner
    /// does (a clobbering one ends its class's corrections).
    fn correct(src: &str) -> String {
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        let (_, corrections) = super::run(&result.node(), src.as_bytes(), Some(&file), false);
        let mut all = Corrector::new(src.len());
        let mut clobbered = None;
        for (at, c) in corrections {
            if clobbered != Some(at) && all.merge(&c).is_err() {
                clobbered = Some(at);
            }
        }
        String::from_utf8(all.rewrite(src.as_bytes())).unwrap()
    }

    #[test]
    fn corrections() {
        let src = "class Foo\n  attr_reader :bar, :baz\n  attr_writer :bar\nend\n";
        assert_eq!(
            correct(src),
            "class Foo\n  attr_accessor :bar\n  attr_reader :baz\nend\n"
        );
        let src = "class Foo\n  attr :a\n  attr_writer :a, :b\nend\n";
        assert_eq!(
            correct(src),
            "class Foo\n  attr_accessor :a\n  attr_writer :b\nend\n"
        );
        let src = "class A\n  class << self\n    attr_reader :x\n    attr_writer :x\n  end\n  attr_writer :y\n  attr_reader :y\nend";
        assert_eq!(
            correct(src),
            "class A\n  class << self\n    attr_accessor :x\n  end\n  attr_accessor :y\nend"
        );
        // One line: the writer's removal clobbers the reader's replacement.
        let src = "x\nclass Foo; attr_reader :a; attr_writer :a; end\n";
        assert_eq!(correct(src), "x\n           attr_accessor :a\n");
    }

    #[test]
    fn visibility_and_shapes() {
        let src = "class Baz; private; attr_reader :a; public; attr_writer :a; private(); attr_writer :a; end\n";
        assert_eq!(cols(src), vec![(1, 32), (1, 83)]);
        let src = "module M; attr_reader :a, :b, :a; attr_writer \"a\", :a, :b; end\n";
        assert_eq!(cols(src), vec![(1, 26), (1, 30), (1, 51), (1, 55)]);
        let src = "class Bar < Base; attr_reader(:a) ? attr_writer(:a) : nil; end\n";
        assert_eq!(cols(src), vec![(1, 30), (1, 48)]);
        let src = "class Q; attr_reader :a; attr_writer :a; rescue; end\n";
        assert_eq!(cols(src), vec![]);
        let src = "class S; (attr_reader :q; attr_writer :q); end\n";
        assert_eq!(cols(src), vec![(1, 22), (1, 38)]);
        let src = "class T; x&.attr_reader :z; attr_writer :z; attr_reader :b do end; attr_writer :b; end\n";
        assert_eq!(cols(src), vec![]);
    }
}
