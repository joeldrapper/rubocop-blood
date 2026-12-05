//! `Style/SignalException`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at `send` nodes (not `csend`) named
//! `raise`/`fail` that are commands (no receiver) or calls on
//! `(const {nil? cbase} :Kernel)`, and reports their selector; the
//! correction replaces the selector with the preferred name.
//!
//! * `only_raise`: every such `fail`, unless the file defines a method named
//!   `fail` anywhere (`def fail` or `def x.fail`), in which case nothing.
//! * `only_fail`: every such `raise`.
//! * `semantic`: `on_rescue` reports `raise` in the rescue's body and `fail`
//!   in each `resbody` (walking with `on_node(:send, node, :rescue)`, which
//!   stops at nested `rescue` nodes), and marks `raise` in each `resbody`
//!   ignored; `on_send` then reports every other `raise`. Each send is in
//!   the scope of at most its nearest enclosing Parser `rescue` node, so the
//!   result is: `raise` is reported unless the nearest rescue part holding
//!   it is a `resbody`, `fail` only when it is. A rescue's `else` belongs to
//!   no scope; its `ensure` (Parser's `ensure` wraps the `rescue`) keeps the
//!   outer scope.
//!
//! Parser shapes: a Prism `BeginNode` with a `rescue_clause` is a `rescue`
//! node (body: its statements; resbodies: each `RescueNode`'s exceptions,
//! reference and statements; else: its `else_clause`), and a
//! `RescueModifierNode` is a `rescue` with one `resbody`. Op-assignments on
//! a call (`Kernel.raise ||= x`, `&&=`, `+=`) hold a `send` named `raise` in
//! Parser: Prism's `Call{Or,And,Operator}WriteNode`, reported the same way.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node, Visit};

pub const COP_NAME: &str = "Style/SignalException";
pub const COP: super::Cop = super::Cop {
    native: Some(&SignalException),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff spec dirs + 10 repo runs (137), difftest repos (113) + full spec suite (82); repos with only_fail (8050) / semantic (7254) / semantic+parser_prism 3.4; edge file (all 3 styles x whitequark 2.7/3.4, prism 3.4; nested rescue/else/ensure, modifiers, numblock/itblock, heredoc, CRLF, multibyte, &., Kernel op-assigns, def fail) incl. -a/-A, Safe/SafeAutoCorrect/AutoCorrect false; autocorrect a/A 0 diffs on repos and mini spec corpus",
};

const FAIL_MSG: &str = "Use `fail` instead of `raise` to signal exceptions.";
const RAISE_MSG: &str = "Use `raise` instead of `fail` to rethrow exceptions.";
const ONLY_RAISE_MSG: &str = "Always use `raise` to signal exceptions.";
const ONLY_FAIL_MSG: &str = "Always use `fail` to signal exceptions.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct SignalException;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    OnlyRaise,
    OnlyFail,
    Semantic,
}

struct Configured {
    style: Style,
    safe: bool,
}

impl super::NativeCop for SignalException {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    /// `-a`/`-A` difftests: 0 diffs on the corpus and the cop's spec dirs.
    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::OnlyRaise,
            Some(v) => match v.as_str() {
                Some("only_raise") => Style::OnlyRaise,
                Some("only_fail") => Style::OnlyFail,
                Some("semantic") => Style::Semantic,
                // `style` raises for an unknown style: left to upstream.
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        // `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            style,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(&file.parse.node(), self.style);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// Runs the cop over one parsed file.
pub fn check(root: &Node<'_>, style: Style) -> Vec<Offense> {
    let mut v = Checker {
        style,
        scope: Scope::Outside,
        fail_defined: false,
        offenses: vec![],
    };
    v.visit(root);
    if style == Style::OnlyRaise && v.fail_defined {
        // `custom_fail_defined?`
        return vec![];
    }
    v.offenses
}

/// Which part of its nearest enclosing Parser `rescue` node a send is in.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    /// No rescue, or the rescue's `else`.
    Outside,
    Body,
    Resbody,
}

struct Checker {
    style: Style,
    scope: Scope,
    fail_defined: bool,
    offenses: Vec<Offense>,
}

impl Checker {
    /// A `send` named `name` with `receiver`: `command_or_kernel_call?`
    /// for `raise`/`fail`, then the style's verdict.
    fn on_send(
        &mut self,
        name: &[u8],
        receiver: Option<Node<'_>>,
        safe_nav: bool,
        selector: Option<Location<'_>>,
    ) {
        if safe_nav {
            return;
        }
        let raise = match name {
            b"raise" => true,
            b"fail" => false,
            _ => return,
        };
        if receiver.is_some_and(|r| !super::util::is_global_const(&r, &[b"Kernel"])) {
            return;
        }
        let Some(selector) = selector else {
            return;
        };
        let (message, replacement) = match (self.style, raise) {
            (Style::OnlyRaise, false) => (ONLY_RAISE_MSG, "raise"),
            (Style::OnlyFail, true) => (ONLY_FAIL_MSG, "fail"),
            (Style::Semantic, true) if self.scope != Scope::Resbody => (FAIL_MSG, "fail"),
            (Style::Semantic, false) if self.scope == Scope::Resbody => (RAISE_MSG, "raise"),
            _ => return,
        };
        let (begin, end) = (selector.start() as usize, selector.end() as usize);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: replacement.as_bytes().to_vec(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    fn with_scope(&mut self, scope: Scope, f: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.scope, scope);
        f(self);
        self.scope = outer;
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        self.on_send(
            node.name().as_slice(),
            node.receiver(),
            node.is_safe_navigation(),
            node.message_loc(),
        );
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.on_send(
            node.read_name().as_slice(),
            node.receiver(),
            node.is_safe_navigation(),
            node.message_loc(),
        );
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.on_send(
            node.read_name().as_slice(),
            node.receiver(),
            node.is_safe_navigation(),
            node.message_loc(),
        );
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.on_send(
            node.read_name().as_slice(),
            node.receiver(),
            node.is_safe_navigation(),
            node.message_loc(),
        );
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        // `{(def :fail ...) (defs _ :fail ...)}`
        if node.name().as_slice() == b"fail" {
            self.fail_defined = true;
        }
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        let Some(first) = node.rescue_clause() else {
            ruby_prism::visit_begin_node(self, node);
            return;
        };
        self.with_scope(Scope::Body, |v| {
            if let Some(s) = node.statements() {
                v.visit_statements_node(&s);
            }
        });
        let mut clause = Some(first);
        while let Some(rc) = clause {
            self.with_scope(Scope::Resbody, |v| {
                for e in rc.exceptions().iter() {
                    v.visit(&e);
                }
                if let Some(r) = rc.reference() {
                    v.visit(&r);
                }
                if let Some(s) = rc.statements() {
                    v.visit_statements_node(&s);
                }
            });
            clause = rc.subsequent();
        }
        if let Some(e) = node.else_clause() {
            self.with_scope(Scope::Outside, |v| v.visit_else_node(&e));
        }
        if let Some(e) = node.ensure_clause() {
            self.visit_ensure_node(&e);
        }
    }

    fn visit_rescue_modifier_node(&mut self, node: &ruby_prism::RescueModifierNode<'pr>) {
        self.with_scope(Scope::Body, |v| v.visit(&node.expression()));
        self.with_scope(Scope::Resbody, |v| v.visit(&node.rescue_expression()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        let mut out: Vec<_> = check(&result.node(), style)
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect();
        out.sort();
        out
    }

    #[test]
    fn style_signal_exception_semantic() {
        let src = "begin\n  raise\n  Kernel.fail\nrescue raise_it => e\n  fail\n  raise\nelse\n  fail\n  raise\nensure\n  raise\nend\n";
        let got = run(src, Style::Semantic);
        assert_eq!(got.len(), 4, "{got:?}");
        assert_eq!(got.iter().filter(|(_, m)| m == RAISE_MSG).count(), 1);
    }

    #[test]
    fn style_signal_exception_only_raise_custom_fail() {
        assert_eq!(
            run("fail\nKernel.fail\nx.fail\n", Style::OnlyRaise).len(),
            2
        );
        assert!(run("fail\ndef self.fail; end\n", Style::OnlyRaise).is_empty());
        assert_eq!(
            run("::Kernel.raise\nraise\nKernel&.raise\n", Style::OnlyFail).len(),
            2
        );
    }
}
