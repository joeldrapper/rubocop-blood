//! Upstream's `ConfigurableFormatting` mixin
//! (`lib/rubocop/cop/mixin/configurable_formatting.rb`), shared by the
//! `ConfigurableNumbering` and `ConfigurableNaming` cops, plus the part of
//! `ConfigurableEnforcedStyle` they need (`style`).
//!
//! `check_name` is `valid_name?(node, name) ? correct_style_detected :
//! add_offense(...)`; the style detection only feeds `--auto-gen-config`.
//! `valid_name?` is `name.match?(FORMATS.fetch(style)) ||
//! class_emitter_method?(node, name)`; the format half lives with each
//! mixin (`configurable_numbering.rs`), the class emitter half here.

use crate::config::CopConfig;
use crate::config::value::Value;
use ruby_prism::Node;

/// `ConfigurableEnforcedStyle#style`: `EnforcedStyle`, which must be one of
/// `SupportedStyles` (upstream raises otherwise). `Err` for anything
/// upstream would not accept, so the cop falls back to the bridge.
pub fn enforced_style(cop_config: &CopConfig) -> Result<String, String> {
    let name = |v: &Value| match v {
        Value::Str(s) | Value::Sym(s) => Some(s.clone()),
        _ => None,
    };
    let style = cop_config
        .get("EnforcedStyle")
        .and_then(name)
        .ok_or("EnforcedStyle is not a string")?;
    let supported = match cop_config.get("SupportedStyles") {
        Some(Value::Array(a)) => a.iter().map(name).collect::<Option<Vec<_>>>(),
        _ => None,
    }
    .ok_or("SupportedStyles is not an array of strings")?;
    if !supported.contains(&style) {
        return Err(format!("Unknown style {style} selected!"));
    }
    Ok(style)
}

/// The Parser parent of a node, as `class_emitter_method?` sees it.
enum ParserParent<'pr> {
    /// The node is the root.
    Nil,
    /// A `defs`: the enclosing singleton method, at this ancestor index.
    Defs(usize),
    /// A `begin`/`kwbegin` holding the node among its statements.
    Begin(ruby_prism::StatementsNode<'pr>),
    /// Any other node.
    Other,
}

/// The Parser parent of `ancestors[i]` (`ancestors` runs from the root,
/// every Prism branch node down to the node itself).
///
/// A Prism `StatementsNode` of two or more statements is a `begin` (or the
/// `kwbegin` itself) in Parser. A single statement has no `begin`: its
/// parent is the statements' owner, which is the root for the program and
/// a `defs` for the body of a singleton method (unless a `rescue`/`ensure`
/// sits in between, Prism's `BeginNode`).
fn parser_parent<'pr>(ancestors: &[Node<'pr>], i: usize) -> ParserParent<'pr> {
    let Some(parent) = i.checked_sub(1).map(|p| &ancestors[p]) else {
        return ParserParent::Nil;
    };
    let Some(stmts) = parent.as_statements_node() else {
        return ParserParent::Other;
    };
    if stmts.body().iter().nth(1).is_some() {
        return ParserParent::Begin(stmts);
    }
    let Some(owner) = i.checked_sub(2).map(|o| &ancestors[o]) else {
        return ParserParent::Other;
    };
    if owner.as_program_node().is_some() {
        return ParserParent::Nil;
    }
    if let Some(def) = owner.as_def_node()
        && def.receiver().is_some()
        && def.body().is_some_and(|b| {
            b.as_statements_node().is_some()
                && b.location().start() as usize == stmts.location().start() as usize
                && b.location().end() as usize == stmts.location().end() as usize
        })
    {
        return ParserParent::Defs(i - 2);
    }
    ParserParent::Other
}

/// `class_emitter_method?(node, name)` for the singleton method definition
/// at the end of `ancestors` (only a `defs` can be one):
///
/// ```ruby
/// return false unless node.parent && node.defs_type?
/// node = node.parent while node.parent.defs_type?
/// node.parent.each_child_node(:class).any? { |c| c.loc.name.is?(name.to_s) }
/// ```
///
/// `Err(())` when upstream raises `NoMethodError` (undefined method
/// `defs_type?' for nil): a `defs` that is the only statement of a `defs`
/// that is the only statement of the file. The parent's `class` children
/// are only looked for in a `begin`, the one parent where a class and a
/// singleton method sit side by side in real code.
pub fn class_emitter_method(ancestors: &[Node<'_>], name: &[u8]) -> Result<bool, ()> {
    let Some(last) = ancestors.len().checked_sub(1) else {
        return Ok(false);
    };
    if ancestors[last]
        .as_def_node()
        .is_none_or(|d| d.receiver().is_none())
    {
        return Ok(false);
    }
    let mut parent = parser_parent(ancestors, last);
    if matches!(parent, ParserParent::Nil) {
        return Ok(false);
    }
    while let ParserParent::Defs(j) = parent {
        parent = parser_parent(ancestors, j);
        if matches!(parent, ParserParent::Nil) {
            return Err(());
        }
    }
    Ok(match parent {
        ParserParent::Begin(stmts) => stmts.body().iter().any(|c| {
            c.as_class_node()
                .is_some_and(|c| c.constant_path().location().as_slice() == name)
        }),
        _ => false,
    })
}
