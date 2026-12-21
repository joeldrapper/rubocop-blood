//! `Style/Alias`, matched on Prism's AST.
//!
//! Upstream walks Parser ancestors; here the visitor keeps the stack of
//! Prism nodes it is in and reads the same facts off it:
//!
//! - `scope_type`: the nearest `class`/`module` (lexical), `def`/`defs`
//!   (dynamic) or block. A Parser `block` holds its call's receiver and
//!   arguments too, so everything inside a Prism call with a literal block
//!   (and a `super` with one, and a lambda) is in that block; the block is
//!   `instance_eval` when its call is named so. `class << self` is not a
//!   scope, as upstream's `case` has no `sclass`.
//! - `node.each_ancestor(:def)`: a `def` without a receiver anywhere above.
//! - `argument?`: the parent is a Parser `send` (a call or index
//!   assignment that is not `&.`) holding the node among its arguments;
//!   `assignment?`: the node is the value of an `*asgn`/`masgn`/`op_asgn`/
//!   `or_asgn`/`and_asgn`, or the parent is a setter call (`foo.bar = v`,
//!   `foo&.bar = v`, `foo[k] = v`: `setter_method?`, which is
//!   `assignment?` on a `send`/`csend`), whatever the node's position.
//! - `sym_type?`: a Prism symbol whose content spans source lines is a
//!   `dsym` in Parser (a `\`-newline in `:"..."` does not split).

use super::nodes::{Kind, NodeIndex};
use super::style_string_literals::line_chunks;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{AliasMethodNode, CallNode, Node, SymbolNode};

pub const COP_NAME: &str = "Style/Alias";

const MSG_ALIAS: &str = "Use `alias_method` instead of `alias`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Alias),
    notes: "0 diffs: cargo test, clippy, spec corpus (both styles), src+default repos, prefer_alias_method on default repos, autocorrect -a/-A on rails/mastodon/discourse and -A on specs; `alias_method` corrects to `alias :new :old` (a second pass drops the colons), as upstream",
};

pub struct Alias;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    PreferAlias,
    PreferAliasMethod,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for Alias {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::PreferAlias,
            Some(v) => match v.as_str() {
                Some("prefer_alias") => Style::PreferAlias,
                Some("prefer_alias_method") => Style::PreferAliasMethod,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.source.raw, file.nodes(), self.style)
    }
}

fn check<'a, 'pr>(src: &'a [u8], nodes: &'a NodeIndex<'pr>, style: Style) -> Vec<Offense> {
    let mut v = Checker {
        src,
        style,
        stack: vec![],
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[Kind::CallNode, Kind::AliasMethodNode]) {
        // The old walk did its work in `visit_branch_node_enter`, which
        // ruby-prism calls only for nodes it enters generically.
        if !nodes.entered(id) {
            continue;
        }
        let node = nodes.node(id);
        // `on_alias_method_call` looks at nothing else.
        if let Some(call) = node.as_call_node()
            && (call.receiver().is_some() || call.name().as_slice() != b"alias_method")
        {
            continue;
        }
        // The old stack: every entered ancestor, outermost first, then the
        // node itself.
        v.stack.clear();
        v.stack.extend(
            nodes
                .ancestors(id)
                .filter(|&a| nodes.entered(a))
                .map(|a| nodes.node(a)),
        );
        v.stack.reverse();
        v.stack.push(node);
        if let Some(call) = node.as_call_node() {
            v.on_alias_method_call(&call);
        } else if let Some(alias) = node.as_alias_method_node() {
            v.on_alias(&alias);
        }
    }
    v.offenses
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Lexical,
    Dynamic,
    InstanceEval,
}

struct Checker<'a, 'pr> {
    src: &'a [u8],
    style: Style,
    /// The entered ancestors of the node at hand, outermost first, then
    /// the node itself (the old walk's stack).
    stack: Vec<&'a Node<'pr>>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn has_literal_block(block: Option<Node<'_>>) -> bool {
    block.is_some_and(|b| b.as_block_node().is_some())
}

impl<'pr> Checker<'_, 'pr> {
    /// `scope_type`, for the node on top of the stack. A call's own literal
    /// block is its Parser parent, so the node itself is looked at too.
    fn scope_type(&self) -> Scope {
        for n in self.stack.iter().rev() {
            match n {
                Node::ClassNode { .. } | Node::ModuleNode { .. } => return Scope::Lexical,
                Node::DefNode { .. } | Node::LambdaNode { .. } => return Scope::Dynamic,
                Node::CallNode { .. } => {
                    let call = n.as_call_node().unwrap();
                    if has_literal_block(call.block()) {
                        return if call.name().as_slice() == b"instance_eval" {
                            Scope::InstanceEval
                        } else {
                            Scope::Dynamic
                        };
                    }
                }
                Node::SuperNode { .. } if has_literal_block(n.as_super_node().unwrap().block()) => {
                    return Scope::Dynamic;
                }
                Node::ForwardingSuperNode { .. }
                    if n.as_forwarding_super_node().unwrap().block().is_some() =>
                {
                    return Scope::Dynamic;
                }
                _ => {}
            }
        }
        Scope::Lexical
    }

    /// `lexical_scope_type`.
    fn lexical_scope_type(&self) -> &'static str {
        for n in self.stack.iter().rev() {
            match n {
                Node::ClassNode { .. } => return "in a class body",
                Node::ModuleNode { .. } => return "in a module body",
                _ => {}
            }
        }
        "at the top level"
    }

    /// `node.each_ancestor(:def).any?`.
    fn in_def(&self) -> bool {
        self.stack
            .iter()
            .any(|n| n.as_def_node().is_some_and(|d| d.receiver().is_none()))
    }

    /// `alias_method_value_used?` for the call on top of the stack.
    fn value_used(&self, node: &Node<'pr>) -> bool {
        let n = self.stack.len();
        if n < 2 {
            return false;
        }
        let me = range(node);
        let mut parent = &self.stack[n - 2];
        if parent.as_arguments_node().is_some() && n >= 3 {
            parent = &self.stack[n - 3];
        }
        let in_args = |args: Option<ruby_prism::ArgumentsNode<'_>>| {
            args.is_some_and(|a| a.arguments().iter().any(|x| range(&x) == me))
        };
        let is_value = |v: Node<'_>| range(&v) == me;
        match parent {
            Node::CallNode { .. } => {
                let c = parent.as_call_node().unwrap();
                // A setter (`foo.bar = v`, `foo[k] = v`, `&.` too) is
                // `assignment?` (`setter_method?`), in any position.
                c.equal_loc().is_some() || (!c.is_safe_navigation() && in_args(c.arguments()))
            }
            Node::IndexOperatorWriteNode { .. } => {
                let c = parent.as_index_operator_write_node().unwrap();
                (!c.is_safe_navigation() && in_args(c.arguments())) || is_value(c.value())
            }
            Node::IndexOrWriteNode { .. } => {
                let c = parent.as_index_or_write_node().unwrap();
                (!c.is_safe_navigation() && in_args(c.arguments())) || is_value(c.value())
            }
            Node::IndexAndWriteNode { .. } => {
                let c = parent.as_index_and_write_node().unwrap();
                (!c.is_safe_navigation() && in_args(c.arguments())) || is_value(c.value())
            }
            Node::IndexTargetNode { .. } => {
                // `[]=` in an `mlhs` is a `send`.
                in_args(parent.as_index_target_node().unwrap().arguments())
            }
            _ => assignment_value(parent).is_some_and(is_value),
        }
    }

    fn on_alias_method_call(&mut self, call: &CallNode<'pr>) {
        if call.receiver().is_some() || call.name().as_slice() != b"alias_method" {
            return;
        }
        if self.style != Style::PreferAlias || self.scope_type() == Scope::Dynamic {
            return;
        }
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return; // a `block_pass` argument is not a `sym`
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args: Vec<Node<'pr>> = args.arguments().iter().collect();
        if args.len() != 2 {
            return;
        }
        let syms: Vec<SymbolNode<'pr>> = args.iter().filter_map(|a| a.as_symbol_node()).collect();
        if syms.len() != 2 || !syms.iter().all(|s| self.is_parser_sym(s)) {
            return;
        }
        if self.value_used(&call.as_node()) {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        let (begin, end) = super::util::send_range(call);
        let mut replacement = b"alias ".to_vec();
        replacement.extend(self.identifier(&args[0]));
        replacement.push(b' ');
        replacement.extend(self.identifier(&args[1]));
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Use `alias` instead of `alias_method` {}.",
                self.lexical_scope_type()
            ),
            begin: selector.start() as usize,
            end: selector.end() as usize,
            correctable: true,
            edits: vec![edit(begin, end, replacement)],
            ..Default::default()
        });
    }

    fn on_alias(&mut self, node: &AliasMethodNode<'pr>) {
        let scope = self.scope_type();
        if scope == Scope::InstanceEval || self.in_def() {
            return;
        }
        let (new, old) = (node.new_name(), node.old_name());
        if scope == Scope::Dynamic || self.style == Style::PreferAliasMethod {
            let kw = node.keyword_loc();
            let mut replacement = b"alias_method ".to_vec();
            replacement.extend(self.identifier(&new));
            replacement.extend_from_slice(b", ");
            replacement.extend(self.identifier(&old));
            let (begin, end) = range(&node.as_node());
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG_ALIAS.to_string(),
                begin: kw.start() as usize,
                end: kw.end() as usize,
                correctable: true,
                edits: vec![edit(begin, end, replacement)],
                ..Default::default()
            });
            return;
        }
        if !(!self.is_bareword(&new)
            && self.bareword_symbol(&new)
            && !self.is_bareword(&old)
            && self.bareword_symbol(&old))
        {
            return;
        }
        let (nb, ne) = range(&new);
        let (ob, oe) = range(&old);
        let value = |n: &Node<'_>| n.as_symbol_node().unwrap().unescaped().to_vec();
        let (new_value, old_value) = (value(&new), value(&old));
        let message = format!(
            "Use `alias {} {}` instead of `alias {} {}`.",
            String::from_utf8_lossy(&new_value),
            String::from_utf8_lossy(&old_value),
            String::from_utf8_lossy(&self.src[nb..ne]),
            String::from_utf8_lossy(&self.src[ob..oe]),
        );
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: nb.min(ob),
            end: ne.max(oe),
            correctable: true,
            edits: vec![edit(nb, ne, new_value), edit(ob, oe, old_value)],
            ..Default::default()
        });
    }

    /// A Prism symbol that Parser builds as a `sym` (not a `dsym`).
    fn is_parser_sym(&self, sym: &SymbolNode<'_>) -> bool {
        let value = sym.content_loc();
        let interpolating = sym.opening_loc().is_some_and(|o| o.as_slice() == b":\"");
        line_chunks(
            self.src,
            value.start() as usize,
            value.end() as usize,
            interpolating,
        )
        .len()
            <= 1
    }

    /// The Parser `sym` an alias argument is, if it is one.
    fn parser_sym<'n>(&self, node: &'n Node<'pr>) -> Option<SymbolNode<'pr>> {
        node.as_symbol_node().filter(|s| self.is_parser_sym(s))
    }

    /// `bareword?`: the source does not start with `:`, or a `dsym`.
    fn is_bareword(&self, node: &Node<'pr>) -> bool {
        let (b, _) = range(node);
        self.src.get(b) != Some(&b':') || self.parser_sym(node).is_none()
    }

    /// `bareword_symbol?`.
    fn bareword_symbol(&self, node: &Node<'pr>) -> bool {
        let Some(sym) = self.parser_sym(node) else {
            return false;
        };
        let value = sym.unescaped();
        if is_identifier(value) {
            return true;
        }
        let (b, e) = range(node);
        let source = &self.src[b..e];
        !source.starts_with(b":\"")
            && !source.starts_with(b":'")
            && !value.starts_with(b"@")
            && !value.starts_with(b"$")
    }

    /// `identifier`: `:value` for a bareword symbol, else the source.
    fn identifier(&self, node: &Node<'pr>) -> Vec<u8> {
        if self.bareword_symbol(node) {
            let mut v = b":".to_vec();
            v.extend_from_slice(node.as_symbol_node().unwrap().unescaped());
            v
        } else {
            let (b, e) = range(node);
            self.src[b..e].to_vec()
        }
    }
}

/// `/\A[A-Za-z_]\w*[?!=]?\z/` (`\w` is ASCII here).
fn is_identifier(v: &[u8]) -> bool {
    let Some((&first, rest)) = v.split_first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    let rest = match rest.last() {
        Some(b'?' | b'!' | b'=') => &rest[..rest.len() - 1],
        _ => rest,
    };
    rest.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

fn edit(begin: usize, end: usize, replacement: Vec<u8>) -> Edit {
    Edit {
        begin,
        end,
        replacement,
        replacement_json: None,
    }
}

/// The value of a Parser assignment (`*asgn`, `masgn`, `op_asgn`,
/// `or_asgn`, `and_asgn`) that `node` is.
fn assignment_value<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value {
        ($($as:ident),* $(,)?) => {
            $(if let Some(n) = node.$as() { return Some(n.value()); })*
        };
    }
    value!(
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
        as_multi_write_node,
    );
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &NodeIndex::build(&result.node()), style)
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    #[test]
    fn prefer_alias() {
        let s = Style::PreferAlias;
        assert_eq!(
            run("alias_method :a, :b", s),
            vec![(
                "alias_method".into(),
                "Use `alias` instead of `alias_method` at the top level.".into()
            )]
        );
        assert_eq!(run("class A; alias :a :b; end", s)[0].0, ":a :b");
        assert!(run("alias a b", s).is_empty());
        assert!(run("x = alias_method :a, :b", s).is_empty());
        assert!(run("foo(alias_method :a, :b)", s).is_empty());
        assert!(run("foo { alias_method :a, :b }", s).is_empty());
        assert_eq!(run("foo { alias a b }", s)[0].1, MSG_ALIAS);
        assert!(run("instance_eval { alias a b }", s).is_empty());
        assert_eq!(run("instance_eval { alias_method :a, :b }", s).len(), 1);
        assert!(run("def f; alias a b; end", s).is_empty());
        assert_eq!(run("def self.f; alias a b; end", s).len(), 1);
        assert!(run("alias_method :a, :\"b\nc\"", s).is_empty());
        assert_eq!(
            run("module M; class << self; alias_method :a, :b; end; end", s)[0].1,
            "Use `alias` instead of `alias_method` in a module body."
        );
    }

    #[test]
    fn prefer_alias_method() {
        let s = Style::PreferAliasMethod;
        assert!(run("alias_method :a, :b", s).is_empty());
        assert_eq!(run("alias a b", s)[0].0, "alias");
        assert!(run("alias $a $b", s).is_empty());
    }
}
