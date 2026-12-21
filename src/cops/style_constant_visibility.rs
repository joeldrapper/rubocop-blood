//! `Style/ConstantVisibility`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_casgn` flags a constant assignment whose
//! Parser parent is a `class` or `module`, possibly through a chain of
//! `begin` nodes, unless one of the parent's direct `send` children is a
//! receiverless `public_constant`/`private_constant` naming it (a leading
//! splat of a non-array counts as naming everything; a leading splat of an
//! array literal is replaced by its elements; only `sym`/`str` arguments
//! name anything). With `IgnoreModules`, a value that is a class
//! constructor (`Class.new`, `Module.new`, `Struct.new`, `Data.define`,
//! with or without a block) is skipped. Parser-vs-Prism mapping:
//!
//! * Parser `casgn` with a value = `ConstantWriteNode` and
//!   `ConstantPathWriteNode`. The value-less ones (multiple assignment
//!   targets, operator assignments, `rescue => X`, `for X in`) have a
//!   `mlhs`/`*_asgn`/`resbody`/`for` parent and are never in scope.
//! * Parser parents: a class or module body of one statement has the
//!   class/module itself as parent; one of several statements is a `begin`
//!   child; `( ... )` is a `begin` (Prism's `ParenthesesNode`) holding its
//!   statements, nested as written. A body with `rescue`/`ensure` (Prism's
//!   `BeginNode`) is a `rescue`/`ensure` node: out of scope.
//! * A class's superclass is a child too: `class Foo < X = 1` is a casgn
//!   whose parent is the class, `class Foo < (X = 1)` one inside a `begin`
//!   whose parent is the class. When the parent is a class, its children
//!   are the name, the superclass and the body (when the body is a single
//!   statement, that statement), any of which may be the `send`.
//! * Parser `send` = a `CallNode` without a literal block (`&blk` is an
//!   argument there, a `block_pass`); `sym` = `SymbolNode`, `str` =
//!   `StringNode` (incl. `?X` and line continuations; strings with real
//!   newlines are `dstr` in Parser but cannot name a constant anyway).
//!   Their `value` is Prism's unescaped content.
//! * The offense is the whole casgn. The message quotes the name as
//!   Parser's symbol holds it: re-encoded to UTF-8 from the magic
//!   comment's encoding, but the raw bytes of a `# encoding: binary`
//!   source (a binary message, as `format` builds it).

use super::nodes::{Kind, NodeIndex};
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use ruby_prism::Node;

pub const COP_NAME: &str = "Style/ConstantVisibility";

pub const COP: super::Cop = super::Cop {
    native: Some(&ConstantVisibility),
    status: super::Status::Verified,
    notes: "0 diffs: copdiff spec corpus+default+src, difftest corpus and --specs rubocop; IgnoreModules true/false/nil/'false' via -c on default repos and an edge file (splat/str/sym args, Struct/Class.new blocks, sclass, ::X, masgn, CRLF, latin-1/binary names) at 2.7 and 3.4 prism/whitequark; no autocorrect upstream",
};

pub struct ConstantVisibility;

pub struct Cfg {
    ignore_modules: bool,
}

impl super::NativeCop for ConstantVisibility {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config.fetch('IgnoreModules', false)`: Ruby truthiness.
        let ignore_modules = cop_config.get("IgnoreModules").is_some_and(|v| v.truthy());
        Ok(Box::new(Cfg { ignore_modules }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            ignore_modules: self.ignore_modules,
            hits: vec![],
        };
        w.scan_scopes(file.nodes());
        w.hits
            .into_iter()
            .map(|h| {
                let name = file.source.quote(h.name.0, h.name.1);
                let message = format!(
                    "Explicitly make `{}` public or private using either \
                     `#public_constant` or `#private_constant`.",
                    name.text
                );
                offense(
                    COP_NAME,
                    Severity::Convention,
                    message,
                    h.begin,
                    h.end,
                    None,
                )
                .with_message_state(name.state(State::FORMATTED_BINARY))
            })
            .collect()
    }
}

struct Walker {
    ignore_modules: bool,
    hits: Vec<Hit>,
}

/// An offending casgn: its range and its name's.
struct Hit {
    begin: usize,
    end: usize,
    name: (usize, usize),
}

/// The children of a class/module body as Parser sees them: a body of one
/// statement is that statement, several are wrapped in a `begin`.
fn body_statements<'pr>(body: Option<Node<'pr>>) -> Option<Vec<Node<'pr>>> {
    let stmts = body?.as_statements_node()?;
    Some(stmts.body().iter().collect())
}

impl Walker {
    /// The old walk's `visit_class_node` and `visit_module_node`.
    fn scan_scopes(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[Kind::ClassNode, Kind::ModuleNode]) {
            let node = nodes.node(id);
            match node.as_class_node() {
                Some(c) => self.scan_scope(c.superclass(), c.body()),
                None => self.scan_scope(None, node.as_module_node().unwrap().body()),
            }
        }
    }

    /// A Parser `begin` node's children (a statement list) whose parent
    /// chain reaches a class or module: every casgn among them is in scope,
    /// and its siblings are these children.
    fn scan_begin(&mut self, children: &[Node<'_>]) {
        for child in children {
            if is_casgn(child) {
                let siblings: Vec<&Node<'_>> = children.iter().collect();
                self.check(child, &siblings);
            } else if let Some(p) = child.as_parentheses_node() {
                self.scan_parens(&p);
            }
        }
    }

    fn scan_parens(&mut self, p: &ruby_prism::ParenthesesNode<'_>) {
        let children: Vec<Node<'_>> = match p.body() {
            None => return,
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![b],
            },
        };
        self.scan_begin(&children);
    }

    /// A node whose Parser parent is the class/module itself (`siblings`
    /// are that parent's children).
    fn scan_direct(&mut self, node: &Node<'_>, siblings: &[&Node<'_>]) {
        if is_casgn(node) {
            self.check(node, siblings);
        } else if let Some(p) = node.as_parentheses_node() {
            self.scan_parens(&p);
        }
    }

    fn scan_scope(&mut self, superclass: Option<Node<'_>>, body: Option<Node<'_>>) {
        let stmts = body_statements(body);
        // The parent's children other than the constant name (a `const`,
        // never a `send`). A body of several statements is a `begin`.
        let mut siblings: Vec<&Node<'_>> = vec![];
        if let Some(s) = &superclass {
            siblings.push(s);
        }
        if let Some(st) = &stmts
            && st.len() == 1
        {
            siblings.push(&st[0]);
        }
        if let Some(s) = &superclass {
            self.scan_direct(s, &siblings);
        }
        match &stmts {
            Some(st) if st.len() == 1 => self.scan_direct(&st[0], &siblings),
            Some(st) => self.scan_begin(st),
            None => {}
        }
    }

    fn check(&mut self, node: &Node<'_>, siblings: &[&Node<'_>]) {
        // `# shareable_constant_value:` wraps the write; Parser has a plain casgn.
        if let Some(w) = node.as_shareable_constant_node() {
            return self.check(&w.write(), siblings);
        }
        let (name, name_loc, value) = if let Some(w) = node.as_constant_write_node() {
            (w.name().as_slice().to_vec(), w.name_loc(), w.value())
        } else if let Some(w) = node.as_constant_path_write_node() {
            let name = match w.target().name() {
                Some(n) => n.as_slice().to_vec(),
                None => return,
            };
            (name, w.target().name_loc(), w.value())
        } else {
            return;
        };
        if siblings.iter().any(|s| declares(s, &name)) {
            return;
        }
        if self.ignore_modules && class_constructor(&value) {
            return;
        }
        let l = node.location();
        self.hits.push(Hit {
            begin: l.start() as usize,
            end: l.end() as usize,
            name: (name_loc.start() as usize, name_loc.end() as usize),
        });
    }
}

fn is_casgn(n: &Node<'_>) -> bool {
    if let Some(w) = n.as_shareable_constant_node() {
        return is_casgn(&w.write());
    }
    n.as_constant_write_node().is_some() || n.as_constant_path_write_node().is_some()
}

/// `visibility_declaration_for(child)` and the test on its arguments.
fn declares(sibling: &Node<'_>, name: &[u8]) -> bool {
    let Some(call) = sibling.as_call_node() else {
        return false;
    };
    if call.receiver().is_some()
        || call.block().is_some_and(|b| b.as_block_node().is_some())
        || !matches!(
            call.name().as_slice(),
            b"public_constant" | b"private_constant"
        )
    {
        return false;
    }
    let mut args: Vec<Node<'_>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(splat) = args.first().and_then(|a| a.as_splat_node()) {
        match splat.expression().and_then(|e| e.as_array_node()) {
            Some(array) => args = array.elements().iter().collect(),
            None => return true,
        }
    }
    args.iter().any(|a| {
        if let Some(s) = a.as_symbol_node() {
            s.unescaped() == name
        } else if let Some(s) = a.as_string_node() {
            s.unescaped() == name
        } else {
            false
        }
    })
}

/// `(const {nil? cbase} name)`.
fn global_const(n: &Node<'_>, names: &[&[u8]]) -> bool {
    if let Some(c) = n.as_constant_read_node() {
        return names.contains(&c.name().as_slice());
    }
    if let Some(c) = n.as_constant_path_node() {
        return c.parent().is_none() && c.name().is_some_and(|x| names.contains(&x.as_slice()));
    }
    false
}

/// `Node#class_constructor?`.
fn class_constructor(value: &Node<'_>) -> bool {
    let Some(call) = value.as_call_node() else {
        return false;
    };
    if call.is_safe_navigation() {
        return false;
    }
    let Some(recv) = call.receiver() else {
        return false;
    };
    match call.name().as_slice() {
        b"new" => global_const(&recv, &[b"Class", b"Module", b"Struct"]),
        b"define" => global_const(&recv, &[b"Data"]),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, ignore_modules: bool) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut w = Walker {
            ignore_modules,
            hits: vec![],
        };
        w.scan_scopes(&crate::cops::nodes::NodeIndex::build(&result.node()));
        w.hits
            .into_iter()
            .map(|h| src[h.begin..h.end].to_string())
            .collect()
    }

    #[test]
    fn scopes() {
        assert_eq!(
            run("class A\n  X = 1\n  Y = 2\nend", false),
            ["X = 1", "Y = 2"]
        );
        assert_eq!(run("module A; X = 1; end", false), ["X = 1"]);
        assert!(run("X = 1", false).is_empty());
        assert!(run("class << self; X = 1; end", false).is_empty());
        assert!(run("class A; X = 1; rescue; end", false).is_empty());
        assert!(run("class A; X = 1 if c; end", false).is_empty());
        assert!(run("class A; X ||= 1; A::B, C = 1; end", false).is_empty());
        assert_eq!(run("class A; a; (b; (X = 1)); end", false), ["X = 1"]);
        assert_eq!(run("class A < (X = 1); end", false), ["X = 1"]);
        assert_eq!(run("class A; self::X = 1; end", false), ["self::X = 1"]);
    }

    #[test]
    fn declarations() {
        assert!(run("class A; X = 1; private_constant :X; end", false).is_empty());
        assert!(run("class A; X = 1; public_constant 'X'; end", false).is_empty());
        assert!(run("class A; X = 1; private_constant *list; end", false).is_empty());
        assert!(run("class A; X = 1; private_constant *%i[Y X]; end", false).is_empty());
        assert_eq!(
            run("class A; X = 1; private_constant *%i[Y]; end", false).len(),
            1
        );
        assert_eq!(
            run("class A; X = 1; self.private_constant :X; end", false).len(),
            1
        );
        assert_eq!(
            run("class A; X = 1; private_constant(:X) { }; end", false).len(),
            1
        );
        assert_eq!(
            run("class A; X = 1; (private_constant :X); end", false).len(),
            1
        );
        assert_eq!(
            run("class A; (X = 1); private_constant :X; end", false).len(),
            1
        );
        assert!(run("class A; (X = 1; private_constant :X); end", false).is_empty());
        assert!(run("class A\n  X = 1\nend; private_constant :X", false).len() == 1);
    }

    #[test]
    fn ignore_modules() {
        let src = "class A; X = Struct.new; Y = ::Class.new { }; Z = Data.define; W = Foo::Struct.new; V = Struct&.new; end";
        assert_eq!(run(src, true), ["W = Foo::Struct.new", "V = Struct&.new"]);
        assert_eq!(run(src, false).len(), 5);
    }
}
