//! `Style/StaticClass`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a `class` without a parent class whose
//! Parser body elements (`class_elements`: none for an empty body, the
//! children of a `begin` body, else the body itself) are not empty and are
//! all public `defs`, convertible `sclass`es, `equals_asgn?` nodes
//! (`lvasgn ivasgn cvasgn gvasgn casgn masgn`) or `extend` sends (any
//! receiver, not `&.`, no literal block). An `sclass` is convertible when
//! each of its elements is a public `def` or `equals_asgn?` (an empty one
//! is). Parser-vs-Prism mapping:
//!
//! * A body's Parser `begin` children come from
//!   [`super::util::parser_begin_children`]; any other body (a
//!   Prism `BeginNode` is Parser's `rescue`/`ensure`) is one element.
//! * `node_visibility` only matters where an element has a Parser left
//!   sibling that is a bare `private`/`protected`/`public` send that is not
//!   itself an element (any such element already fails the check): the
//!   single body element of `class << private` has the sclass expression as
//!   its left sibling, so it is not public. `defs` never get an inline
//!   visibility (`node_visibility_from_visibility_inline` is `def`-only).
//! * `def (expr).name` has a Prism `ParenthesesNode` receiver; Parser's
//!   receiver is the expression inside, so the correction removes from the
//!   inner expression's start to the name (upstream leaves a broken `def (`).
//! * The project-index path (`AllCops: UseProjectIndex`) goes to the bridge.
//!
//! The correction (a corrector, it inserts) replaces `class` with `module`,
//! inserts `"\nmodule_function\n"` after the name, removes each `defs`
//! receiver through its dot and each `sclass`'s `class << expr` and `end`.

use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};

pub const COP_NAME: &str = "Style/StaticClass";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StaticClass),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest --only), -a/-A difftests (corpus + spec mini corpus), fixtures at TargetRubyVersion 2.6/3.4 with -a/-A (defs/sclass/equals_asgn/extend shapes, `class << private/public/protected`, `def (x).y`, `self&.extend`, extend with block/block-pass, rescue/ensure/kwbegin bodies, nested classes, `::Const`/`A::B` names, operator defs, endless defs, heredocs, `_1`/`it`, disable directives, CRLF, Latin-1/UTF-8 magic encoding); UseProjectIndex goes to the bridge (0 diffs)",
};

const MSG: &str = "Prefer modules to classes with only class methods.";

pub struct StaticClass;

impl super::NativeCop for StaticClass {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            len: file.source.raw.len(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    len: usize,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.check(node);
        ruby_prism::visit_class_node(self, node);
    }
}

impl Walker {
    fn check(&mut self, node: &ruby_prism::ClassNode<'_>) {
        if node.superclass().is_some() {
            return;
        }
        let elements = class_elements(node.body());
        if elements.is_empty() || !elements.iter().all(convertible_element) {
            return;
        }
        let loc = node.location();
        let mut c = Corrector::new(self.len);
        if autocorrect(&mut c, node, &elements).is_err() {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        });
    }
}

/// `class_elements`: the Parser children of a class or sclass body.
fn class_elements<'pr>(body: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    let Some(body) = body else { return vec![] };
    if let Some(children) = super::util::parser_begin_children(&body) {
        return children;
    }
    if let Some(s) = body.as_statements_node() {
        return s.body().iter().collect();
    }
    vec![body]
}

/// Whether the body is a single element (its Parser parent is the class or
/// sclass node itself, not a `begin`).
fn single_element(body: &Option<Node<'_>>) -> bool {
    match body {
        None => false,
        Some(b) => super::util::parser_begin_children(b).is_none(),
    }
}

fn convertible_element(node: &Node<'_>) -> bool {
    // `defs` in a class body: always public here (see the module docs).
    node.as_def_node().is_some_and(|d| d.receiver().is_some())
        || sclass_convertible(node)
        || equals_asgn(node)
        || extend_call(node)
}

fn equals_asgn(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
    )
}

/// `node.send_type? && node.method?(:extend)`.
fn extend_call(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    !call.is_safe_navigation()
        && call.name().as_slice() == b"extend"
        && call.block().is_none_or(|b| b.as_block_node().is_none())
}

/// `(send nil? {:private :protected :public})`.
fn visibility_block(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    call.receiver().is_none()
        && !super::util::has_parser_args(&call)
        && call.block().is_none()
        && matches!(
            call.name().as_slice(),
            b"private" | b"protected" | b"public"
        )
}

fn sclass_convertible(node: &Node<'_>) -> bool {
    let Some(s) = node.as_singleton_class_node() else {
        return false;
    };
    let body = s.body();
    // The lone element's left sibling is the sclass expression.
    // Upstream's `node_visibility` is then that call's name, so only
    // `private`/`protected` make the lone element non-public.
    let expr = s.expression();
    let public = !(single_element(&body)
        && visibility_block(&expr)
        && expr
            .as_call_node()
            .is_some_and(|c| c.name().as_slice() != b"public"));
    class_elements(body).iter().all(|child| {
        public
            && (child.as_def_node().is_some_and(|d| d.receiver().is_none()) || equals_asgn(child))
    })
}

/// Parser's `defs` receiver start: inside `def (expr).name`'s parentheses.
fn receiver_begin(recv: &Node<'_>) -> usize {
    if let Some(p) = recv.as_parentheses_node()
        && let Some(b) = p.body()
    {
        if let Some(s) = b.as_statements_node()
            && let Some(first) = s.body().iter().next()
        {
            return first.location().start() as usize;
        }
        return b.location().start() as usize;
    }
    recv.location().start() as usize
}

fn autocorrect(
    c: &mut Corrector,
    node: &ruby_prism::ClassNode<'_>,
    elements: &[Node<'_>],
) -> Result<(), crate::corrector::CorrectorError> {
    let kw = node.class_keyword_loc();
    c.replace(kw.start() as usize, kw.end() as usize, "module")?;
    let name = node.constant_path().location();
    c.insert_after(
        name.start() as usize,
        name.end() as usize,
        "\nmodule_function\n",
    )?;
    for el in elements {
        if let Some(d) = el.as_def_node() {
            if let Some(recv) = d.receiver() {
                c.remove(receiver_begin(&recv), d.name_loc().start() as usize)?;
            }
        } else if let Some(s) = el.as_singleton_class_node() {
            let kw = s.class_keyword_loc();
            c.remove(
                kw.start() as usize,
                s.expression().location().end() as usize,
            )?;
            let end = s.end_keyword_loc();
            c.remove(end.start() as usize, end.end() as usize)?;
        }
    }
    Ok(())
}
