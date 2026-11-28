//! `Style/ClassMethods`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at each `class`/`module` body: when the
//! body is itself a `defs` it is checked; when it is a `begin` each of its
//! direct `defs` children is checked. A `defs` is an offense when its
//! receiver is `==` (Parser's structural equality) to the class/module's
//! identifier; the offense is at the receiver's `loc.name` and the correction
//! replaces the whole receiver with `self`.
//!
//! Parser-vs-Prism mapping:
//!
//! * The body: Prism's `ClassNode`/`ModuleNode` body is a `StatementsNode`
//!   (Parser: the lone statement, or a `begin` of them when there are
//!   several), or a `BeginNode` when the body has `rescue`/`ensure` (Parser:
//!   a `rescue`/`ensure` node, neither `defs` nor `begin`, so nothing is
//!   checked).
//! * A lone parenthesized statement `(def Foo.x; end)` is a Parser `begin`
//!   too, so its own statements are checked (quirk reproduced: one level of
//!   parentheses only, and only when it is the whole body). Parentheses
//!   among several statements are `begin` children, not `defs`, and are not
//!   looked into.
//! * `defs` is a `DefNode` with a receiver. Parser's grammar drops one level
//!   of parentheses around a singleton (`def (Foo).x` has receiver
//!   `(const nil :Foo)`), so one `ParenthesesNode` is unwrapped; a second
//!   (`def ((Foo)).x`) stays a `begin` and never equals the identifier.
//! * The identifier is a `ConstantReadNode` (`(const nil :Foo)`) or a
//!   `ConstantPathNode` (`(const parent :Foo)`, `(cbase)` for `::Foo`); the
//!   comparison uses `util::parser_sexp`. `loc.name` of the receiver is the
//!   constant's name (`name_loc` for a path); the message's class is the
//!   identifier's source text.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Style/ClassMethods";
pub const COP: super::Cop = super::Cop {
    native: Some(&ClassMethods),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 real-world runs (own + default config; no options), autocorrect -a/-A on rails/mastodon/discourse and the spec corpus; edge cases (`def (Foo).x`, `def ((Foo)).x`, `::Foo`, `self::K`, lone parenthesized body, `rescue` body, nested classes)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ClassMethods;

impl super::NativeCop for ClassMethods {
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
        let mut v = Checker {
            src: &file.source.raw,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `on_class`/`on_module`.
    fn on_class(&mut self, name: &Node<'_>, body: Option<Node<'_>>) {
        let Some(body) = body else { return };
        let Some(stmts) = body.as_statements_node() else {
            return; // `rescue`/`ensure` body
        };
        let list: Vec<Node<'_>> = stmts.body().iter().collect();
        if let [only] = list.as_slice() {
            if let Some(d) = only.as_def_node().filter(|d| d.receiver().is_some()) {
                self.check_defs(name, &d);
            } else if let Some(p) = only.as_parentheses_node() {
                // A lone `(...)` body is a Parser `begin`.
                let Some(inner) = p.body() else { return };
                let children: Vec<Node<'_>> = match inner.as_statements_node() {
                    Some(s) => s.body().iter().collect(),
                    None => vec![inner],
                };
                for c in &children {
                    if let Some(d) = c.as_def_node().filter(|d| d.receiver().is_some()) {
                        self.check_defs(name, &d);
                    }
                }
            }
        } else {
            for c in &list {
                if let Some(d) = c.as_def_node().filter(|d| d.receiver().is_some()) {
                    self.check_defs(name, &d);
                }
            }
        }
    }

    fn check_defs(&mut self, name: &Node<'_>, node: &DefNode<'_>) {
        let Some(mut recv) = node.receiver() else {
            return;
        };
        // Parser's grammar drops one level of parentheses around a singleton.
        if let Some(p) = recv.as_parentheses_node() {
            let Some(inner) = p.body() else { return };
            recv = match inner.as_statements_node() {
                Some(s) => {
                    let list: Vec<Node<'_>> = s.body().iter().collect();
                    match <[Node<'_>; 1]>::try_from(list) {
                        Ok([only]) => only,
                        Err(_) => return,
                    }
                }
                None => inner,
            };
        }
        let name_loc = if let Some(c) = recv.as_constant_read_node() {
            c.location()
        } else if let Some(c) = recv.as_constant_path_node() {
            c.name_loc()
        } else {
            return; // never `==` to a constant
        };
        if super::util::parser_sexp(self.src, name) != super::util::parser_sexp(self.src, &recv) {
            return;
        }
        let message = format!(
            "Use `self.{m}` instead of `{c}.{m}`.",
            m = String::from_utf8_lossy(node.name().as_slice()),
            c = String::from_utf8_lossy(name.location().as_slice()),
        );
        let (begin, end) = (name_loc.start() as usize, name_loc.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let rl = recv.location();
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin: rl.start() as usize,
                end: rl.end() as usize,
                replacement: b"self".to_vec(),
                replacement_json: None,
            }]),
        ));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.on_class(&node.constant_path(), node.body());
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.on_class(&node.constant_path(), node.body());
        ruby_prism::visit_module_node(self, node);
    }
}
