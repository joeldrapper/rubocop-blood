//! `Lint/MissingSuper`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a `def initialize` without a `super` call
//! when the def sits in a class with a stateful parent, and a lifecycle
//! callback (`inherited`, `method_added`, ...) without `super` when the def or
//! defs has any `class`/`sclass`/`module` ancestor. Parser-vs-Prism mapping:
//!
//! * `def` / `defs` = a Prism DefNode without / with a receiver. The offense
//!   covers the whole def (`DefNode#location`).
//! * `contains_super?` (any `super`/`zsuper` descendant of the def, its
//!   arguments included) = a SuperNode or ForwardingSuperNode anywhere in
//!   the DefNode.
//! * Ancestors are tracked as a stack while walking. Parser's `class`,
//!   `sclass` and `module` = ClassNode, SingletonClassNode and ModuleNode,
//!   each covering all of its children (superclass expression included).
//! * Parser's `any_block` wraps its call, so the call's receiver and
//!   arguments are inside the block too: a CallNode, SuperNode or
//!   ForwardingSuperNode whose `block` is a BlockNode is a block frame for
//!   the whole call, and so is a LambdaNode. Numbered and `it` blocks are
//!   BlockNodes as well.
//! * `class_new_block` (`(any_block (send (const {nil? cbase} :Class) :new
//!   $_) ...)`) = a block frame on a CallNode that is not `&.`, named `new`,
//!   whose receiver is `Class` or `::Class` (ConstantReadNode, or a
//!   ConstantPathNode without parent) and which has exactly one argument.
//! * `inside_class_with_stateful_parent?`: the nearest block frame decides if
//!   there is one at all (only a `Class.new` block with a non-allowed
//!   argument offends); otherwise the nearest class frame with a superclass
//!   that is not allowed.
//! * `const_name` (allowed classes are compared by it): `const`/`casgn` =
//!   ConstantReadNode, ConstantPathNode, ConstantWriteNode and
//!   ConstantPathWriteNode; a namespace that is not a constant (e.g.
//!   `self::Foo`) gives `"::Foo"`, as upstream's interpolation of `nil`
//!   does. Any other node has no name and is never allowed.
//! * The project index (`AllCops/UseProjectIndex`) needs the `rubydex` gem,
//!   which rubocop-native has no equivalent of, so upstream's
//!   `project_index` is always `nil` here, as it is upstream without the gem.

use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    CallNode, ClassNode, DefNode, ForwardingSuperNode, LambdaNode, ModuleNode, Node,
    SingletonClassNode, SuperNode, Visit,
};

pub const COP_NAME: &str = "Lint/MissingSuper";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MissingSuper),
    notes: "Verified: spec corpus, 5 repos (own and default config), \
            AllowedParentClasses. No project index (no rubydex).",
};

const CONSTRUCTOR_MSG: &str = "Call `super` to initialize state of the parent class.";
const CALLBACK_MSG: &str = "Call `super` to invoke callback defined in the parent class.";

const STATELESS_CLASSES: &[&str] = &["BasicObject", "Object"];

const CALLBACKS: &[&[u8]] = &[
    b"inherited",
    b"method_added",
    b"method_removed",
    b"method_undefined",
    b"singleton_method_added",
    b"singleton_method_removed",
    b"singleton_method_undefined",
];

pub struct MissingSuper;

pub struct Cfg {
    allowed: Vec<String>,
}

impl super::NativeCop for MissingSuper {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let mut allowed: Vec<String> = STATELESS_CLASSES.iter().map(|s| s.to_string()).collect();
        // `cop_config.fetch('AllowedParentClasses', [])`, added to an array:
        // anything but an array of strings raises or compares unlike a
        // string, so leave it to the bridge.
        match cop_config.get("AllowedParentClasses") {
            None => {}
            Some(Value::Array(items)) => {
                for item in items.iter() {
                    match item {
                        Value::Str(s) => allowed.push(s.clone()),
                        _ => return Err("AllowedParentClasses: non-string entry".into()),
                    }
                }
            }
            Some(_) => return Err("AllowedParentClasses: not an array".into()),
        }
        Ok(Box::new(Cfg { allowed }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            stack: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// An ancestor that upstream's `each_ancestor` looks for.
enum Frame {
    /// An `any_block`; `Some(arg)` when it is `Class.new(arg) { }`, with the
    /// argument's `const_name`.
    Block(Option<Option<String>>),
    /// A `class`, with its parent class's `const_name` when it has one.
    Class(Option<Option<String>>),
    /// An `sclass` or `module`.
    Scope,
}

struct Walker<'c> {
    cfg: &'c Cfg,
    stack: Vec<Frame>,
    offenses: Vec<Offense>,
}

/// rubocop-ast's `Node#const_name`.
fn const_name(node: &Node<'_>) -> Option<String> {
    if let Some(c) = node.as_constant_read_node() {
        return Some(String::from_utf8_lossy(c.name().as_slice()).into_owned());
    }
    if let Some(c) = node.as_constant_write_node() {
        return Some(String::from_utf8_lossy(c.name().as_slice()).into_owned());
    }
    if let Some(c) = node.as_constant_path_write_node() {
        return const_name(&c.target().as_node());
    }
    let c = node.as_constant_path_node()?;
    let short = c
        .name()
        .map(|n| String::from_utf8_lossy(n.as_slice()).into_owned())
        .unwrap_or_default();
    match c.parent() {
        None => Some(short),
        Some(parent) => Some(format!(
            "{}::{}",
            const_name(&parent).unwrap_or_default(),
            short
        )),
    }
}

/// `(const {nil? cbase} :Class)`.
fn global_class_const(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return c.name().as_slice() == b"Class";
    }
    node.as_constant_path_node()
        .is_some_and(|c| c.parent().is_none() && c.name().is_some_and(|n| n.as_slice() == b"Class"))
}

/// `class_new_block`'s captured argument, for a call with a literal block.
fn class_new_arg(call: &CallNode<'_>) -> Option<Option<String>> {
    if call.name().as_slice() != b"new"
        || call
            .call_operator_loc()
            .is_some_and(|l| l.as_slice() == b"&.")
        || !call.receiver().is_some_and(|r| global_class_const(&r))
    {
        return None;
    }
    let args = call.arguments()?;
    let mut args = args.arguments().iter();
    let arg = args.next()?;
    if args.next().is_some() {
        return None;
    }
    Some(const_name(&arg))
}

#[derive(Default)]
struct SuperFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for SuperFinder {
    fn visit_super_node(&mut self, _node: &SuperNode<'pr>) {
        self.found = true;
    }

    fn visit_forwarding_super_node(&mut self, _node: &ForwardingSuperNode<'pr>) {
        self.found = true;
    }
}

fn contains_super(node: &DefNode<'_>) -> bool {
    let mut f = SuperFinder::default();
    ruby_prism::visit_def_node(&mut f, node);
    f.found
}

impl Walker<'_> {
    fn allowed(&self, name: &Option<String>) -> bool {
        name.as_ref()
            .is_some_and(|n| self.cfg.allowed.iter().any(|a| a == n))
    }

    fn callback_method_def(&self, name: &[u8]) -> bool {
        CALLBACKS.contains(&name)
            && self
                .stack
                .iter()
                .any(|f| matches!(f, Frame::Class(_) | Frame::Scope))
    }

    fn inside_class_with_stateful_parent(&self) -> bool {
        if let Some(block) = self.stack.iter().rev().find_map(|f| {
            if let Frame::Block(b) = f {
                Some(b)
            } else {
                None
            }
        }) {
            return match block {
                Some(arg) => !self.allowed(arg),
                None => false,
            };
        }
        match self.stack.iter().rev().find_map(|f| {
            if let Frame::Class(p) = f {
                Some(p)
            } else {
                None
            }
        }) {
            Some(Some(parent)) => !self.allowed(parent),
            _ => false,
        }
    }

    fn on_def(&mut self, node: &DefNode<'_>) {
        let name = node.name();
        let name = name.as_slice();
        let message = if node.receiver().is_none() {
            let initialize = name == b"initialize";
            let callback = self.callback_method_def(name);
            if !(initialize || callback) || contains_super(node) {
                return;
            }
            if initialize && self.inside_class_with_stateful_parent() {
                CONSTRUCTOR_MSG
            } else if callback {
                CALLBACK_MSG
            } else {
                return;
            }
        } else {
            if !self.callback_method_def(name) || contains_super(node) {
                return;
            }
            CALLBACK_MSG
        };
        let loc = node.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message.to_string(),
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }

    fn with_frame(&mut self, frame: Frame, f: impl FnOnce(&mut Self)) {
        self.stack.push(frame);
        f(self);
        self.stack.pop();
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        let parent = node.superclass().map(|s| const_name(&s));
        self.with_frame(Frame::Class(parent), |w| {
            ruby_prism::visit_class_node(w, node)
        });
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.with_frame(Frame::Scope, |w| ruby_prism::visit_module_node(w, node));
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        self.with_frame(Frame::Scope, |w| {
            ruby_prism::visit_singleton_class_node(w, node)
        });
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            let frame = Frame::Block(class_new_arg(node));
            self.with_frame(frame, |w| ruby_prism::visit_call_node(w, node));
        } else {
            ruby_prism::visit_call_node(self, node);
        }
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            self.with_frame(Frame::Block(None), |w| {
                ruby_prism::visit_super_node(w, node)
            });
        } else {
            ruby_prism::visit_super_node(self, node);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if node.block().is_some() {
            self.with_frame(Frame::Block(None), |w| {
                ruby_prism::visit_forwarding_super_node(w, node)
            });
        } else {
            ruby_prism::visit_forwarding_super_node(self, node);
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.with_frame(Frame::Block(None), |w| {
            ruby_prism::visit_lambda_node(w, node)
        });
    }
}
