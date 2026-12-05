//! `Lint/IneffectiveAccessModifier`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_class`/`on_module` (not `sclass`, not
//! `Class.new` blocks) on the body, and only when it is a Parser `begin`
//! (`parser_begin_children`: two or more statements, or a lone
//! parenthesized one). It walks the `begin`'s children:
//!
//! * a `send` (a call without literal block or `&.`) that is a bare
//!   `public`/`protected`/`private` sets the current modifier (in such a
//!   body `in_macro_scope?` always holds, so `bare_access_modifier?` is the
//!   declaration check);
//! * a `defs` (`DefNode` with a receiver) under `private`/`protected` is an
//!   offense at its `def` keyword, unless `private_class_method` names it;
//! * a `kwbegin` (`BeginNode` with a `begin` keyword) is walked the same way
//!   with a copy of the current modifier; one holding `rescue`/`ensure` has
//!   a single `rescue`/`ensure` child in Parser, so nothing in it counts.
//!
//! The names come from every receiverless `private_class_method` call in
//! the body's subtree (blocks included), first needed at the first `defs`
//! or `kwbegin`: their basic-literal arguments' values, of which only
//! symbols can equal a method name. A `true`/`false`/`nil` argument has no
//! `value` upstream: the `NoMethodError` is recorded at the class/module and
//! that body reports nothing.

use super::util::{
    is_bare_access_modifier_declaration, literal_block, offense, parser_begin_children,
};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, ClassNode, ModuleNode, Node, Visit};

pub const COP_NAME: &str = "Lint/IneffectiveAccessModifier";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IneffectiveAccessModifier),
    notes: "0 diffs: spec corpus, 10 real-repo runs (own/default config), edge cases \
            (kwbegin nesting/rescue/ensure, lone paren body, private_class_method \
            names and nil/true/false error, blocks, nested classes); no options, \
            no autocorrect",
};

pub struct IneffectiveAccessModifier;

pub struct Cfg;

impl super::NativeCop for IneffectiveAccessModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

/// `private_class_method_names`: the symbol arguments, or `Err` when an
/// argument is `true`/`false`/`nil` (`value` raises).
#[derive(Default)]
struct PrivateClassMethods {
    names: Vec<Vec<u8>>,
    error: bool,
}

impl<'pr> Visit<'pr> for PrivateClassMethods {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.receiver().is_none()
            && node.name().as_slice() == b"private_class_method"
            && let Some(args) = node.arguments()
        {
            for arg in args.arguments().iter() {
                match arg {
                    Node::SymbolNode { .. } => self
                        .names
                        .push(arg.as_symbol_node().unwrap().unescaped().to_vec()),
                    Node::TrueNode { .. } | Node::FalseNode { .. } | Node::NilNode { .. } => {
                        self.error = true
                    }
                    _ => {}
                }
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}

/// The modifier in effect: its name and the 1-based line of its `send`.
type Modifier<'s> = Option<(&'s [u8], usize)>;

impl Walker<'_, '_> {
    /// `check_node(node.body)` for a class or module starting at `start`.
    fn check(&mut self, start: usize, body: Option<Node<'_>>) {
        let Some(body) = body else { return };
        let Some(children) = parser_begin_children(&body) else {
            return;
        };
        let mut ignored = None;
        let mut found = vec![];
        if self
            .ineffective(&body, &children, &mut ignored, None, &mut found)
            .is_err()
        {
            let (line, column) = self.file.source.line_index().line_col(start);
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `value' for an instance of RuboCop::AST::Node".into(),
            });
            return;
        }
        for (begin, end, modifier, line) in found {
            let alternative = if modifier == b"private" {
                "`private_class_method` or `private` inside a `class << self` block"
            } else {
                "`protected` inside a `class << self` block"
            };
            let m = String::from_utf8_lossy(modifier);
            let msg = format!(
                "`{m}` (on line {line}) does not make singleton methods {m}. Use {alternative} instead."
            );
            self.offenses
                .push(offense(COP_NAME, Severity::Warning, msg, begin, end, None));
        }
    }

    /// `ineffective_modifier`: collects `(def keyword range, modifier,
    /// line)` for each offense; `Err` when the names raise.
    fn ineffective<'s>(
        &self,
        body: &Node<'_>,
        children: &[Node<'s>],
        ignored: &mut Option<Vec<Vec<u8>>>,
        mut modifier: Modifier<'s>,
        found: &mut Vec<(usize, usize, &'s [u8], usize)>,
    ) -> Result<(), ()> {
        for child in children {
            match child {
                Node::CallNode { .. } => {
                    let call = child.as_call_node().unwrap();
                    if literal_block(&call).is_none()
                        && is_bare_access_modifier_declaration(&call)
                        && call.name().as_slice() != b"module_function"
                    {
                        let line = self
                            .file
                            .source
                            .line_index()
                            .line_of(call.location().start() as usize);
                        modifier = Some((call.name().as_slice(), line + 1));
                    }
                }
                Node::DefNode { .. } => {
                    let def = child.as_def_node().unwrap();
                    if def.receiver().is_none() {
                        continue;
                    }
                    let names = Self::names(body, ignored)?;
                    let Some((m, line)) = modifier else { continue };
                    if m == b"public" || names.iter().any(|n| n == def.name().as_slice()) {
                        continue;
                    }
                    let kw = def.def_keyword_loc();
                    found.push((kw.start() as usize, kw.end() as usize, m, line));
                }
                Node::BeginNode { .. } => {
                    let b = child.as_begin_node().unwrap();
                    if b.begin_keyword_loc().is_none() {
                        continue;
                    }
                    Self::names(body, ignored)?;
                    if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
                        continue;
                    }
                    let inner: Vec<Node<'s>> = b
                        .statements()
                        .map(|s| s.body().iter().collect())
                        .unwrap_or_default();
                    self.ineffective(body, &inner, ignored, modifier, found)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// `ignored_methods ||= private_class_method_names(node)`.
    fn names<'i>(
        body: &Node<'_>,
        ignored: &'i mut Option<Vec<Vec<u8>>>,
    ) -> Result<&'i [Vec<u8>], ()> {
        if ignored.is_none() {
            let mut p = PrivateClassMethods::default();
            p.visit(body);
            if p.error {
                return Err(());
            }
            *ignored = Some(p.names);
        }
        Ok(ignored.as_deref().unwrap())
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        self.check(node.location().start() as usize, node.body());
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.check(node.location().start() as usize, node.body());
        ruby_prism::visit_module_node(self, node);
    }
}
