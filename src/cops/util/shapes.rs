//! Small helpers shared by native cops: Parser-AST shapes reconstructed from
//! Prism, and RuboCop's `RangeHelp` ranges.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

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
