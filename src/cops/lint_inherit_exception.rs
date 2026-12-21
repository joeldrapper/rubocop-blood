//! `Lint/InheritException`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a class's parent class, and the single
//! argument of `Class.new`, when it is the constant `Exception`, replacing
//! it with `StandardError` or `RuntimeError` (`EnforcedStyle`). A class
//! whose parent is a bare `Exception` (not `::Exception`) is skipped when one
//! of its Parser left siblings is a `class`/`module`/`sclass` node whose
//! identifier is `Exception` (`class Exception; end` defined earlier in the
//! same scope). Parser-vs-Prism mapping:
//!
//! * `exception_class?` (`const_name == 'Exception'`) = a ConstantReadNode
//!   `Exception` or a ConstantPathNode `::Exception` (any other namespace
//!   gives `Ns::Exception`, or `::Exception` when the namespace is not a
//!   constant, never `Exception`).
//! * `on_class` = ClassNode with a superclass; `on_send` with
//!   `(send (const {cbase nil?} :Class) :new $(const {cbase nil?} _))` = a
//!   non-`&.` CallNode `new` on `Class`/`::Class` with exactly one Parser
//!   argument (a block-pass counts), a constant read or `::Name`. A literal
//!   block does not matter (the `send` inside Parser's `block` matches).
//! * `left_siblings` = the Parser children of the class node's parent before
//!   it. They are rebuilt per Prism container: a StatementsNode of two or
//!   more statements is Parser's `begin` (one statement is the statement
//!   itself, an ElseNode is its statements); `if` = predicate, then, else
//!   (`unless` swaps the branches, as Parser's `if` does); `case`/`case in`
//!   = subject, branches, else; `when` = conditions, body; `while`/`until`
//!   = condition, body; `and`/`or`, `..`, a hash pair = both operands; an
//!   array's elements; a call's receiver and arguments (and the arguments of
//!   `return`/`break`/`next`/`super`/`yield`); `class` = name, superclass,
//!   body; `module`/`sclass` = name or expression, body; `for` = variable,
//!   collection, body; `begin`/an implicit begin with `rescue` = Parser's
//!   `rescue` (body, resbodies, else) inside `ensure` (that, ensure body).
//!   A sibling responds to `identifier` when it is a ClassNode, ModuleNode
//!   or SingletonClassNode; its identifier (`class << Exception` too) must
//!   be `Exception`/`::Exception`. Any other parent has no such sibling
//!   (blocks, resbodies, assignments).
//! * The project-index path (`AllCops: UseProjectIndex`) goes to the bridge.

use super::nodes::Kind;
use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::Node;
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/InheritException";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&InheritException),
    notes: "Parser left siblings rebuilt on Prism; zero diffs on the spec corpus, 10 real-world runs, EnforcedStyle runtime_error and adversarial sibling shapes; -a/-A autocorrect verified; UseProjectIndex goes to the bridge",
};

pub struct InheritException;

pub struct Cfg {
    prefer: &'static str,
}

impl super::NativeCop for InheritException {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // With the project index, upstream also follows indirect
        // inheritance through other files: leave that to the bridge.
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s) | Value::Sym(s)) => s.as_str(),
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        // `style` raises unless `SupportedStyles` lists it.
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(items)) => items.iter().any(|v| match v {
                Value::Str(s) | Value::Sym(s) => s == style,
                _ => false,
            }),
            _ => false,
        };
        let prefer = match style {
            "standard_error" if supported => "StandardError",
            "runtime_error" if supported => "RuntimeError",
            _ => return Err(format!("unsupported EnforcedStyle {style}")),
        };
        Ok(Box::new(Cfg { prefer }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            prefer: self.prefer,
            shadowed: HashSet::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::ClassNode,
            Kind::CallNode,
            Kind::StatementsNode,
            Kind::ArgumentsNode,
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::CaseNode,
            Kind::CaseMatchNode,
            Kind::WhenNode,
            Kind::WhileNode,
            Kind::UntilNode,
            Kind::AndNode,
            Kind::OrNode,
            Kind::RangeNode,
            Kind::AssocNode,
            Kind::ArrayNode,
            Kind::ModuleNode,
            Kind::SingletonClassNode,
            Kind::ForNode,
            Kind::BeginNode,
        ]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_class_node() {
                w.visit_class_node(&node);
            } else if let Some(node) = node.as_call_node() {
                w.visit_call_node(&node);
            } else if let Some(node) = node.as_statements_node() {
                w.visit_statements_node(&node);
            } else if let Some(node) = node.as_arguments_node() {
                w.visit_arguments_node(&node);
            } else if let Some(node) = node.as_if_node() {
                w.visit_if_node(&node);
            } else if let Some(node) = node.as_unless_node() {
                w.visit_unless_node(&node);
            } else if let Some(node) = node.as_case_node() {
                w.visit_case_node(&node);
            } else if let Some(node) = node.as_case_match_node() {
                w.visit_case_match_node(&node);
            } else if let Some(node) = node.as_when_node() {
                w.visit_when_node(&node);
            } else if let Some(node) = node.as_while_node() {
                w.visit_while_node(&node);
            } else if let Some(node) = node.as_until_node() {
                w.visit_until_node(&node);
            } else if let Some(node) = node.as_and_node() {
                w.visit_and_node(&node);
            } else if let Some(node) = node.as_or_node() {
                w.visit_or_node(&node);
            } else if let Some(node) = node.as_range_node() {
                w.visit_range_node(&node);
            } else if let Some(node) = node.as_assoc_node() {
                w.visit_assoc_node(&node);
            } else if let Some(node) = node.as_array_node() {
                w.visit_array_node(&node);
            } else if let Some(node) = node.as_module_node() {
                w.visit_module_node(&node);
            } else if let Some(node) = node.as_singleton_class_node() {
                w.visit_singleton_class_node(&node);
            } else if let Some(node) = node.as_for_node() {
                w.visit_for_node(&node);
            } else if let Some(node) = node.as_begin_node() {
                w.visit_begin_node(&node);
            }
        }

        w.offenses
    }
}

/// `exception_class?`: `const_name == 'Exception'`.
fn exception_class(node: &Node<'_>) -> bool {
    super::util::is_global_const(node, &[b"Exception"])
}

/// A node as a Parser child: a one-statement body is that statement, an
/// `else` its body; a longer body is a `begin` (`None`: never a class).
fn flat<'pr>(node: Option<Node<'pr>>) -> Option<Node<'pr>> {
    let node = node?;
    if let Some(s) = node.as_statements_node() {
        let body = s.body();
        return if body.len() == 1 {
            body.iter().next()
        } else {
            None
        };
    }
    if let Some(e) = node.as_else_node() {
        return flat(e.statements().map(|s| s.as_node()));
    }
    Some(node)
}

/// `sibling.respond_to?(:identifier) && exception_class?(sibling.identifier)`.
fn exception_identifier(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_class_node() {
        return exception_class(&c.constant_path());
    }
    if let Some(m) = node.as_module_node() {
        return exception_class(&m.constant_path());
    }
    if let Some(s) = node.as_singleton_class_node() {
        return exception_class(&s.expression());
    }
    false
}

struct Walker {
    prefer: &'static str,
    /// Start offsets of class nodes with an `Exception` class or module
    /// among their Parser left siblings.
    shadowed: HashSet<usize>,
    offenses: Vec<Offense>,
}

impl Walker {
    /// Records the class nodes among one Parser node's `children` (in
    /// order) that follow a sibling named `Exception`.
    fn mark<'pr>(&mut self, children: impl IntoIterator<Item = Option<Node<'pr>>>) {
        let mut seen = false;
        for child in children.into_iter().flatten() {
            if seen && child.as_class_node().is_some() {
                self.shadowed.insert(child.location().start() as usize);
            }
            seen = seen || exception_identifier(&child);
        }
    }

    fn add(&mut self, node: &Node<'_>) {
        let (begin, end) = (
            node.location().start() as usize,
            node.location().end() as usize,
        );
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let edit = Edit {
            begin,
            end,
            replacement: self.prefer.as_bytes().to_vec(),
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("Inherit from `{}` instead of `Exception`.", self.prefer),
            begin,
            end,
            Some(vec![edit]),
        ));
    }
}

impl Walker {
    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'_>) {
        self.mark([
            Some(node.constant_path()),
            node.superclass(),
            flat(node.body()),
        ]);
        if let Some(parent) = node.superclass() {
            // `inherit_exception_class_with_omitted_namespace?`: only a
            // bare `Exception` consults the siblings.
            let cbase = parent.as_constant_path_node().is_some();
            if exception_class(&parent)
                && (cbase || !self.shadowed.contains(&(node.location().start() as usize)))
            {
                self.add(&parent);
            }
        }
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'_>) {
        let args: Vec<Node<'_>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        self.mark(
            std::iter::once(node.receiver()).chain(
                node.arguments()
                    .into_iter()
                    .flat_map(|a| a.arguments().iter().map(Some)),
            ),
        );
        let block_pass = node
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some());
        if node.name().as_slice() == b"new"
            && !node.is_safe_navigation()
            && node
                .receiver()
                .is_some_and(|r| super::util::is_global_const(&r, &[b"Class"]))
            && args.len() == 1
            && !block_pass
            && exception_class(&args[0])
        {
            self.add(&args[0]);
        }
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'_>) {
        let body = node.body();
        if body.len() >= 2 {
            self.mark(body.iter().map(Some));
        }
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'_>) {
        // `return`/`break`/`next`/`super`/`yield` take their arguments as
        // children (a call's are marked with its receiver).
        self.mark(node.arguments().iter().map(Some));
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'_>) {
        self.mark([
            Some(node.predicate()),
            flat(node.statements().map(|s| s.as_node())),
            flat(node.subsequent()),
        ]);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'_>) {
        self.mark([
            Some(node.predicate()),
            flat(node.else_clause().map(|e| e.as_node())),
            flat(node.statements().map(|s| s.as_node())),
        ]);
    }

    fn visit_case_node(&mut self, node: &ruby_prism::CaseNode<'_>) {
        self.mark(
            std::iter::once(node.predicate())
                .chain(node.conditions().iter().map(Some))
                .chain(std::iter::once(flat(
                    node.else_clause().map(|e| e.as_node()),
                ))),
        );
    }

    fn visit_case_match_node(&mut self, node: &ruby_prism::CaseMatchNode<'_>) {
        self.mark(
            std::iter::once(node.predicate())
                .chain(node.conditions().iter().map(Some))
                .chain(std::iter::once(flat(
                    node.else_clause().map(|e| e.as_node()),
                ))),
        );
    }

    fn visit_when_node(&mut self, node: &ruby_prism::WhenNode<'_>) {
        self.mark(
            node.conditions()
                .iter()
                .map(Some)
                .chain(std::iter::once(flat(
                    node.statements().map(|s| s.as_node()),
                ))),
        );
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'_>) {
        self.mark([
            Some(node.predicate()),
            flat(node.statements().map(|s| s.as_node())),
        ]);
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'_>) {
        self.mark([
            Some(node.predicate()),
            flat(node.statements().map(|s| s.as_node())),
        ]);
    }

    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'_>) {
        self.mark([Some(node.left()), Some(node.right())]);
    }

    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'_>) {
        self.mark([Some(node.left()), Some(node.right())]);
    }

    fn visit_range_node(&mut self, node: &ruby_prism::RangeNode<'_>) {
        self.mark([node.left(), node.right()]);
    }

    fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'_>) {
        self.mark([Some(node.key()), Some(node.value())]);
    }

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'_>) {
        self.mark(node.elements().iter().map(Some));
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'_>) {
        self.mark([Some(node.constant_path()), flat(node.body())]);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'_>) {
        self.mark([Some(node.expression()), flat(node.body())]);
    }

    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'_>) {
        self.mark([
            Some(node.index()),
            Some(node.collection()),
            flat(node.statements().map(|s| s.as_node())),
        ]);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'_>) {
        let body = flat(node.statements().map(|s| s.as_node()));
        let ensure_body = node
            .ensure_clause()
            .and_then(|e| flat(e.statements().map(|s| s.as_node())));
        if node.rescue_clause().is_some() {
            // (rescue body resbody... else); `ensure` then holds the
            // `rescue` node, never a class.
            self.mark([body, flat(node.else_clause().map(|e| e.as_node()))]);
        } else {
            self.mark([body, ensure_body]);
        }
    }
}
