//! Small helpers shared by native cops: Parser-AST shapes reconstructed from
//! Prism, and RuboCop's `RangeHelp` ranges.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

/// Parser's `static_regexp_node`: a regexp literal whose parts are all
/// `str`. Below Ruby 3.3 (`legacy`) the Parser gem also folds
/// interpolations (`begin`s, nested ones included) of nothing but `str`s
/// (`/#{"x"}/`, `/#{}/`, `/#{("x")}/`, `/#{__FILE__}/`).
pub fn static_regexp(n: &Node<'_>, legacy: bool) -> bool {
    match n {
        Node::RegularExpressionNode { .. } => true,
        Node::InterpolatedRegularExpressionNode { .. } if legacy => n
            .as_interpolated_regular_expression_node()
            .expect("regexp")
            .parts()
            .iter()
            .all(|p| p.as_string_node().is_some() || static_part(&p)),
        _ => false,
    }
}

/// A `str`, or a `begin` (interpolation, parentheses) of `str`s only.
fn static_part(n: &Node<'_>) -> bool {
    if let Some(s) = n.as_string_node() {
        let opening = s.opening_loc().map(|l| l.as_slice()).unwrap_or(b"");
        return parser_str(opening, s.content_loc().as_slice().iter().copied());
    }
    // A `<<~` heredoc Prism splits at its line continuations.
    if let Some(s) = n.as_interpolated_string_node()
        && let Some(opening) = s.opening_loc()
        && opening.as_slice().starts_with(b"<<")
        && s.parts().iter().all(|p| p.as_string_node().is_some())
    {
        let parts = s.parts();
        let content = parts
            .iter()
            .flat_map(|p| p.location().as_slice().iter().copied());
        return parser_str(opening.as_slice(), content);
    }
    if n.as_source_file_node().is_some() {
        return true;
    }
    let body = if let Some(e) = n.as_embedded_statements_node() {
        e.statements().map(|s| s.as_node())
    } else if let Some(p) = n.as_parentheses_node() {
        p.body()
    } else {
        return false;
    };
    match body {
        None => true,
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().all(|x| static_part(&x)),
            None => static_part(&b),
        },
    }
}

fn parser_str(opening: &[u8], content: impl Iterator<Item = u8>) -> bool {
    let heredoc = opening.starts_with(b"<<");
    let mut bytes = content.peekable();
    if heredoc && bytes.peek().is_none() {
        return false;
    }
    let interpolating = !(opening.starts_with(b"'")
        || opening.starts_with(b"%q")
        || (heredoc && opening.contains(&b'\'')));
    while let Some(b) = bytes.next() {
        if b == b'\\' && interpolating {
            if bytes.next() == Some(b'\r') {
                bytes.next_if_eq(&b'\n');
            }
        } else if b == b'\n' && bytes.peek().is_some() {
            return false;
        }
    }
    true
}

/// A cop's offense with the defaults the runner expects.
pub fn offense(
    cop_name: &str,
    severity: Severity,
    message: String,
    begin: usize,
    end: usize,
    edits: Option<Vec<Edit>>,
) -> Offense {
    Offense {
        cop_name: cop_name.to_string(),
        severity,
        message,
        begin,
        end,
        correctable: edits.is_some(),
        edits: edits.unwrap_or_default(),
        ..Default::default()
    }
}

/// `edits` applied in order to a fresh corrector over `len` bytes, the
/// replacements `symbol` picks as Symbols (`corrector.replace(range,
/// :name)`): for an offense's `corrector` when upstream passes a Symbol.
/// `None` when the edits clobber each other.
pub fn symbol_corrector(
    len: usize,
    edits: &[Edit],
    symbol: impl Fn(&Edit) -> bool,
) -> Option<crate::corrector::Corrector> {
    let mut c = crate::corrector::Corrector::new(len);
    for e in edits {
        let r = e.replacement.clone();
        let done = if symbol(e) {
            c.replace_symbol(e.begin, e.end, r)
        } else {
            c.replace(e.begin, e.end, r)
        };
        done.ok()?;
    }
    Some(c)
}

/// The removal edit for `range_by_whole_lines(range, include_final_newline:
/// true)`: from the start of `begin`'s line through the newline ending
/// `end`'s line (or the end of the source). Parser's buffer drops the `\r`
/// of `\r\n`; removing through the `\n` covers it in the raw source.
pub fn whole_lines_removal(src: &[u8], begin: usize, end: usize) -> Edit {
    let start = src[..begin]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    // The range's last line is the one holding `end` (an `end` right after a
    // newline is column 0 of the next line).
    let stop = match src[end..].iter().position(|&b| b == b'\n') {
        Some(i) => end + i + 1,
        None => src.len(),
    };
    Edit {
        begin: start,
        end: stop,
        replacement: vec![],
        replacement_json: None,
    }
}

/// Byte range of the Parser `send` node for a call: without its literal
/// block (Parser wraps a call with a block in a `block` node), with a
/// block-pass argument (an argument in Parser).
pub fn send_range(call: &CallNode<'_>) -> (usize, usize) {
    let loc = call.location();
    let mut end = loc.start() as usize;
    if let Some(r) = call.receiver() {
        end = end.max(r.location().end() as usize);
    }
    if let Some(m) = call.message_loc() {
        end = end.max(m.end() as usize);
    }
    if let Some(a) = call.arguments() {
        end = end.max(a.location().end() as usize);
    }
    if let Some(c) = call.closing_loc() {
        end = end.max(c.end() as usize);
    }
    match call.block() {
        Some(b) if b.as_block_argument_node().is_some() => {
            end = end.max(b.location().end() as usize);
        }
        Some(_) => {}
        None => end = loc.end() as usize,
    }
    (loc.start() as usize, end)
}

/// Whether the call has arguments in Parser's sense (a `&blk` counts).
pub fn has_parser_args(call: &CallNode<'_>) -> bool {
    call.arguments().is_some()
        || call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
}

/// The call's literal block (`do ... end` / `{ ... }`), if any.
pub fn literal_block<'pr>(call: &CallNode<'pr>) -> Option<ruby_prism::BlockNode<'pr>> {
    call.block().and_then(|b| b.as_block_node())
}

/// Parser's block flavour for a Prism block's parameters.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BlockKind {
    Block,
    Numblock,
    Itblock,
}

pub fn block_kind(block: &ruby_prism::BlockNode<'_>) -> BlockKind {
    match block.parameters() {
        Some(p) if p.as_numbered_parameters_node().is_some() => BlockKind::Numblock,
        Some(p) if p.as_it_parameters_node().is_some() => BlockKind::Itblock,
        _ => BlockKind::Block,
    }
}

/// `(const {nil? cbase} :Name)`: a constant read or a `::Name` path.
pub fn is_global_const(node: &Node<'_>, names: &[&[u8]]) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return names.contains(&c.name().as_slice());
    }
    if let Some(p) = node.as_constant_path_node() {
        return p.parent().is_none() && p.name().is_some_and(|n| names.contains(&n.as_slice()));
    }
    false
}

/// A Parser `const` node (`Foo` or `Foo::Bar`, `::Foo`).
pub fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some() || node.as_constant_path_node().is_some()
}

/// `class_constructor?` on the `send` part: `Class.new`, `Module.new`,
/// `Struct.new`, `Data.define` (on global constants, not `&.`).
pub fn is_class_constructor_send(call: &CallNode<'_>) -> bool {
    if call.is_safe_navigation() {
        return false;
    }
    let Some(recv) = call.receiver() else {
        return false;
    };
    match call.name().as_slice() {
        b"new" => is_global_const(&recv, &[b"Class", b"Module", b"Struct"]),
        b"define" => is_global_const(&recv, &[b"Data"]),
        _ => false,
    }
}

/// The names `bare_access_modifier_declaration?` accepts.
pub const BARE_ACCESS_MODIFIERS: &[&[u8]] =
    &[b"public", b"protected", b"private", b"module_function"];

/// `bare_access_modifier_declaration?` on the call's Parser `send` (any
/// literal block is ignored): `(send nil? {:public :protected :private
/// :module_function})`. `bare_access_modifier?` adds `in_macro_scope?`.
pub fn is_bare_access_modifier_declaration(call: &CallNode<'_>) -> bool {
    !call.is_safe_navigation()
        && call.receiver().is_none()
        && !has_parser_args(call)
        && BARE_ACCESS_MODIFIERS.contains(&call.name().as_slice())
}

/// The children of the Parser `begin` a body (a class, module or program
/// `StatementsNode`) becomes: its statements when there are two or more,
/// the inner statements of a lone parenthesized statement (`(a; b)`, `(a)`
/// and `()` are `begin`s too), and `None` when the body is not a `begin`.
pub fn parser_begin_children<'pr>(body: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let stmts = body.as_statements_node()?.body();
    if stmts.len() >= 2 {
        return Some(stmts.iter().collect());
    }
    let paren = stmts.iter().next()?.as_parentheses_node()?;
    Some(match paren.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    })
}

#[test]
fn static_regexp_parts() {
    for (source, legacy, modern) in [
        ("/abc/", true, true),
        ("/#{}/", true, false),
        ("/#{__FILE__}/", true, false),
        ("/a\nb#{\"x\"}/", true, false),
        ("/#{\"x\"}a\nb/", true, false),
        (r#"/#{("a"; "b")}/"#, true, false),
        (r#"/#{"a" "b"}/"#, false, false),
        ("/#{\"a\nb\"}/", false, false),
        ("/#{\"a\\\nb\"}/", true, false),
        ("/#{\"a\\\r\nb\"}/", true, false),
        ("/#{\"a\r\nb\"}/", false, false),
        ("/#{\"a\\\\\r\nb\"}/", false, false),
        ("/#{'a\\\r\nb'}/", false, false),
        ("/#{value}/", false, false),
    ] {
        let parse = ruby_prism::parse(source.as_bytes());
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let regexp = program.statements().body().iter().next().unwrap();
        assert_eq!(static_regexp(&regexp, true), legacy, "{source}");
        assert_eq!(static_regexp(&regexp, false), modern, "{source}");
    }
}
