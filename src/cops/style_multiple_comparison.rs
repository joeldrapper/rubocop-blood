//! `Style/MultipleComparison`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_or` on the root of each chain of
//! directly nested `or` nodes (`a || b || c`, `or` included; parentheses
//! start a new chain, as Parser's `begin` breaks `root_of_or_node`'s walk).
//! In Prism: an `OrNode` that is not the `left`/`right` of another `OrNode`.
//!
//! * `nested_comparison?`: every leaf of the chain is a "simple comparison",
//!   `(send ${lvar call} :== $_)` or else `(send $_ :== ${lvar call})`: a
//!   Prism `CallNode` named `==`, not `&.`, without a literal block, with
//!   exactly one Parser argument (a `&blk` counts). With
//!   `AllowMethodComparison: false` a comparison whose variable is a call is
//!   no comparison (even when the other side is an `lvar`: the first pattern
//!   wins). `lvar` and `call` are Parser types, read off
//!   [`parser_eq::lower`]: an `it` read is `(lvar :it)` only for
//!   `Prism::Translation::Parser` at target 3.4+, else `(send nil :it)`;
//!   `- 1` is an `int` under parser_whitequark.
//! * `find_offending_var` walks the leaves left to right: `lvar == lvar` is
//!   skipped silently; with `AllowMethodComparison` a comparison whose value
//!   is a call is remembered as skipped; otherwise its variable goes into a
//!   `Set` (Parser `eql?`, reproduced by [`parser_eq::equal`]) and its value
//!   is collected while the set has one element.
//! * The offense spans the first to the last collected value's comparison,
//!   unless a skipped comparison lies within it or fewer values than
//!   `ComparisonsThreshold` were collected. The correction replaces it with
//!   `[values].include?(variable)` (the `lvar`'s name, or the call's
//!   source).
//!
//! Upstream quirk reproduced: an `lvar == lvar` comparison between collected
//! values is dropped by the correction (`a == 1 || a == b || a == 2` becomes
//! `[1, 2].include?(a)`).

use super::style_redundant_self_assignment::parser_eq;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Node, OrNode, Visit};

pub const COP_NAME: &str = "Style/MultipleComparison";
pub const COP: super::Cop = super::Cop {
    native: Some(&MultipleComparison),
    status: super::Status::Verified,
    notes: "Verified 0 diffs: spec corpus, 5 default repos, AllowMethodComparison false, ComparisonsThreshold 1/3, Ruby 2.7/3.4 (signed literals, it/_1), edge files; acdiff -a/-A incl. variants.",
};

const MSG: &str = "Avoid comparing a variable with multiple items in a conditional, use `Array#include?` instead.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultipleComparison;

impl super::NativeCop for MultipleComparison {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // `cop_config.fetch('AllowMethodComparison', true)`, used for its
        // truthiness.
        let allow_method_comparison = cop_config
            .get("AllowMethodComparison")
            .is_none_or(|v| v.truthy());
        // `cop_config.fetch('ComparisonsThreshold', 2)`, compared with
        // `values.size <`; anything but a number raises upstream.
        let threshold = match cop_config.get("ComparisonsThreshold") {
            None => 2.0,
            Some(Value::Int(i)) => *i as f64,
            Some(Value::Float(f)) => *f,
            Some(v) => return Err(format!("unsupported ComparisonsThreshold {v:?}")),
        };
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            allow_method_comparison,
            threshold,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            engine: parser_eq::Engine::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    allow_method_comparison: bool,
    threshold: f64,
    safe: bool,
    engine: parser_eq::Engine,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let path = file.path.as_os_str().as_bytes();
        let mut v = Checker {
            cfg: self,
            source: file.source,
            eq: parser_eq::Options {
                source: &file.source.raw,
                path,
                engine: self.engine,
                forwarding: 0,
            },
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// A node's Parser type, as far as the patterns care.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Lvar,
    Call,
    Other,
}

struct Checker<'a> {
    cfg: &'a Configured,
    source: &'a SourceFile,
    /// How variables are compared; `forwarding` follows the enclosing method.
    eq: parser_eq::Options<'a>,
    offenses: Vec<Offense>,
}

/// What `find_offending_var` collects.
struct Found<'pr> {
    /// `variables.first`.
    variable: Option<Node<'pr>>,
    /// `variables.size > 1`.
    diverged: bool,
    /// The collected values with their comparison's range.
    values: Vec<(Node<'pr>, (usize, usize))>,
    /// Ranges of the skipped (method) comparisons.
    skipped: Vec<(usize, usize)>,
}

impl Checker<'_> {
    fn kind(&self, node: &Node<'_>) -> Kind {
        if node.as_local_variable_read_node().is_some() {
            return Kind::Lvar;
        }
        if node.as_call_node().is_none() && node.as_it_local_variable_read_node().is_none() {
            return Kind::Other;
        }
        match parser_eq::lower(&self.eq, node) {
            parser_eq::Val::Node(n) => match n.ty {
                "lvar" => Kind::Lvar,
                "send" | "csend" => Kind::Call,
                _ => Kind::Other,
            },
            _ => Kind::Other,
        }
    }

    /// The receiver and the one Parser argument of a `(send _ :== _)`.
    fn comparison_parts<'pr>(node: &Node<'pr>) -> Option<(Node<'pr>, Node<'pr>)> {
        let call = node.as_call_node()?;
        if call.name().as_slice() != b"==" || call.is_safe_navigation() {
            return None;
        }
        if call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return None;
        }
        // `==` always has a receiver (`==(a)` is a syntax error).
        let receiver = call.receiver()?;
        let mut args = super::util::parser_args(call.arguments(), call.block());
        if args.len() != 1 {
            return None;
        }
        Some((receiver, args.pop().expect("one argument")))
    }

    /// `simple_comparison`: `[var, obj]`.
    fn simple_comparison<'pr>(&self, node: &Node<'pr>) -> Option<(Node<'pr>, Node<'pr>)> {
        let (receiver, arg) = Self::comparison_parts(node)?;
        let (var, var_kind, obj) = match self.kind(&receiver) {
            k @ (Kind::Lvar | Kind::Call) => (receiver, k, arg),
            Kind::Other => match self.kind(&arg) {
                k @ (Kind::Lvar | Kind::Call) => (arg, k, receiver),
                Kind::Other => return None,
            },
        };
        if var_kind == Kind::Call && !self.cfg.allow_method_comparison {
            return None;
        }
        Some((var, obj))
    }

    /// `simple_double_comparison?`: `(send lvar :== lvar)`.
    fn simple_double_comparison(&self, node: &Node<'_>) -> bool {
        Self::comparison_parts(node)
            .is_some_and(|(r, a)| self.kind(&r) == Kind::Lvar && self.kind(&a) == Kind::Lvar)
    }

    fn nested_comparison(&self, node: &OrNode<'_>) -> bool {
        self.comparison(&node.left()) && self.comparison(&node.right())
    }

    fn comparison(&self, node: &Node<'_>) -> bool {
        self.simple_comparison(node).is_some()
            || node
                .as_or_node()
                .is_some_and(|o| self.nested_comparison(&o))
    }

    fn find_offending_var<'pr>(&self, node: &Node<'pr>, found: &mut Found<'pr>) {
        if let Some(or) = node.as_or_node() {
            self.find_offending_var(&or.left(), found);
            self.find_offending_var(&or.right(), found);
        } else if self.simple_double_comparison(node) {
        } else if let Some((var, obj)) = self.simple_comparison(node) {
            let call = node.as_call_node().expect("a comparison");
            let range = super::util::send_range(&call);
            if self.cfg.allow_method_comparison && self.kind(&obj) == Kind::Call {
                found.skipped.push(range);
                return;
            }
            match &found.variable {
                None => found.variable = Some(var),
                Some(_) if found.diverged => return,
                Some(first) => {
                    if !parser_eq::equal(&self.eq, Some(first), Some(&var)) {
                        found.diverged = true;
                        return;
                    }
                }
            }
            found.values.push((obj, range));
        }
    }

    fn source_of(&self, node: &Node<'_>) -> Vec<u8> {
        let loc = node.location();
        let mut out = vec![];
        self.source
            .buffer_bytes(loc.start() as usize, loc.end() as usize, &mut out);
        out
    }

    fn on_or(&mut self, node: &OrNode<'_>) {
        if !self.nested_comparison(node) {
            return;
        }
        let mut found = Found {
            variable: None,
            diverged: false,
            values: vec![],
            skipped: vec![],
        };
        self.find_offending_var(&node.as_node(), &mut found);
        let Some(variable) = &found.variable else {
            return;
        };
        if (found.values.len() as f64) < self.cfg.threshold {
            return;
        }
        let begin = found.values[0].1.0;
        let end = found.values[found.values.len() - 1].1.1;
        if found.skipped.iter().any(|&(b, e)| b >= begin && e <= end) {
            return;
        }
        let mut replacement = b"[".to_vec();
        for (i, (value, _)) in found.values.iter().enumerate() {
            if i > 0 {
                replacement.extend_from_slice(b", ");
            }
            replacement.extend(self.source_of(value));
        }
        replacement.extend_from_slice(b"].include?(");
        // An `lvar`'s name is its source.
        replacement.extend(self.source_of(variable));
        replacement.push(b')');
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            correction_safe: self.cfg.safe,
            edits: vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    /// Visits the children of a chain's `or` nodes without treating the
    /// nested `or`s as roots.
    fn visit_or_chain<'pr>(&mut self, node: &OrNode<'pr>) {
        for child in [node.left(), node.right()] {
            match child.as_or_node() {
                Some(or) => self.visit_or_chain(&or),
                None => self.visit(&child),
            }
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_or_node(&mut self, node: &OrNode<'pr>) {
        self.on_or(node);
        self.visit_or_chain(node);
    }

    // `forwarding`: a method's anonymous parameters, none in class bodies.
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        let outer = self.eq.forwarding;
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(p) = node.parameters() {
            self.visit(&p.as_node());
        }
        self.eq.forwarding = parser_eq::def_forwarding(node.parameters());
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.visit(&node.constant_path());
        if let Some(s) = node.superclass() {
            self.visit(&s);
        }
        let outer = std::mem::take(&mut self.eq.forwarding);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        let outer = std::mem::take(&mut self.eq.forwarding);
        ruby_prism::visit_module_node(self, node);
        self.eq.forwarding = outer;
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.visit(&node.expression());
        let outer = std::mem::take(&mut self.eq.forwarding);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }
}
