//! `Naming/PredicatePrefix`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `def`/`defs` name and the symbol
//! given to a method definition macro (`define_method(:is_x)`): for each
//! `NamePrefix` the name starts with (followed, per `/^#{prefix}[^0-9]/`, by
//! a non-digit), unless the name already is the expected one, is a setter or
//! is in `AllowedMethods`, it reports `Rename `x` to `y`.`, where `y` drops
//! the prefix when it is in `ForbiddenPrefixes` and gains a `?`. There is no
//! autocorrection. Parser-vs-Prism mapping:
//!
//! * `def`/`defs` = Prism's DefNode; `loc.name` = `name_loc`. Parser's
//!   `method_name` is that token's source: Prism's `name` turns `~@`/`!@`
//!   into `~`/`!`.
//! * `(send nil? #method_definition_macro? (sym $_) ...)` = a CallNode with
//!   no receiver whose first argument is a SymbolNode (Parser's `sym`; an
//!   interpolated symbol is `dsym`, Prism's InterpolatedSymbolNode). The
//!   symbol's value is Prism's `unescaped`, the offense its whole range.
//! * `add_offense` keeps one offense per range: with several matching
//!   prefixes only the first prefix's message is reported.
//! * `UseSorbetSigs`: `node.left_sibling` is the Parser child just before
//!   the `def` in its parent. A Prism StatementsNode of two or more
//!   statements is Parser's `begin`/`kwbegin`, whose children are those
//!   statements. A single statement is the parent's child directly: the
//!   rebuilt cases are `and`/`or` (`[lhs, rhs]`), call, `super` and `yield`
//!   arguments (`[recv, :meth, args...]`), array elements, `pair`
//!   (`[key, value]`), `class` (`[name, superclass, body]`), `sclass` (`[expr, body]`), `if` (`[cond,
//!   then, else]`; `unless` swaps the branches, so its body follows the
//!   `else` body), `while`/`until` (`[cond, body]`), `when` (`[conds...,
//!   body]`), `return`/`next`/`break` arguments, `irange`/`erange`
//!   (`[lhs, rhs]`), `for` (`[var, iter, body]`), `ensure` without a
//!   `rescue` (`[body, ensure_body]`) and `rescue`'s exception list (an
//!   `array`). Bracket indexing stays a `send` (`[recv, :[], args...]`). Any other parent puts a non-node or a non-block before the
//!   body, which never matches. The sig is `(block (send nil? :sig) args
//!   (send _ :returns $_type))`: a receiverless, argumentless `sig` with a
//!   literal block whose parameters are not numbered/`it` and whose body is
//!   one non-safe-navigation `returns` call with exactly one argument (no
//!   block-pass, no literal block), whose source must be `T::Boolean`.
//! * `AllCops: UseProjectIndex` sends the cop to the bridge (see
//!   `docs/project-index.md`); without an index `overrides_inherited_method?`
//!   is false, which is what runs here.
//! * `validate_config` raises when a `ForbiddenPrefixes` entry is missing
//!   from `NamePrefix`: that configuration goes to the bridge, as do
//!   non-array or non-string prefix/macro settings and prefixes whose
//!   interpolated regexp Onigmo rejects.

use super::mixins::allowed_methods::AllowedMethods;
use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, DefNode, Node, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Naming/PredicatePrefix";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PredicatePrefix),
    notes: "zero diffs on the spec corpus, 10 real-world runs (own and default config), NamePrefix/ForbiddenPrefixes (incl. regexp metacharacters and an empty prefix), AllowedMethods (plus deprecated IgnoredMethods/ExcludedMethods), MethodDefinitionMacros and UseSorbetSigs variants, and adversarial sig/left-sibling shapes; no autocorrect; misconfigured ForbiddenPrefixes and UseProjectIndex go to the bridge",
};

pub struct PredicatePrefix;

struct Prefix {
    text: String,
    /// `/^#{prefix}[^0-9]/`.
    regex: onig::Regex,
    forbidden: bool,
}

pub struct Cfg {
    prefixes: Vec<Prefix>,
    macros: Vec<String>,
    use_sorbet_sigs: bool,
    allowed: AllowedMethods,
}

/// An array of strings, or `Err` for anything else.
fn string_list(cop_config: &CopConfig, key: &str) -> Result<Vec<String>, String> {
    match cop_config.get(key) {
        Some(Value::Array(items)) => items
            .iter()
            .map(|v| match v {
                Value::Str(s) => Ok(s.clone()),
                other => Err(format!("{key} item {}", other.inspect())),
            })
            .collect(),
        other => Err(format!("{key} {other:?}")),
    }
}

impl super::NativeCop for PredicatePrefix {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        let names = string_list(cop_config, "NamePrefix")?;
        let forbidden = string_list(cop_config, "ForbiddenPrefixes")?;
        // `validate_config`.
        if let Some(f) = forbidden.iter().find(|f| !names.contains(f)) {
            return Err(format!("ForbiddenPrefixes {f} not in NamePrefix"));
        }
        // `cop_config['MethodDefinitionMacros'].include?(name)`: a string
        // value would be a substring test.
        let macros = match cop_config.get("MethodDefinitionMacros") {
            Some(Value::Array(items)) => items
                .iter()
                .filter_map(|v| match v {
                    Value::Str(s) => Some(s.clone()),
                    _ => None,
                })
                .collect(),
            other => return Err(format!("MethodDefinitionMacros {other:?}")),
        };
        let prefixes = names
            .into_iter()
            .map(|text| {
                let regex = crate::config::regex::compile(&format!("^{text}[^0-9]"), 0)
                    .map_err(|e| format!("NamePrefix {text}: {e}"))?;
                Ok(Prefix {
                    forbidden: forbidden.contains(&text),
                    text,
                    regex,
                })
            })
            .collect::<Result<_, String>>()?;
        Ok(Box::new(Cfg {
            prefixes,
            macros,
            use_sorbet_sigs: cop_config.get("UseSorbetSigs").is_some_and(Value::truthy),
            allowed: AllowedMethods::from_config(cop_config)?,
        }))
    }
}

impl Cfg {
    /// `expected_name(method_name, prefix)`; only called for names that
    /// start with the prefix, so `sub(prefix, '')` drops the leading one.
    fn expected_name(&self, name: &str, prefix: &Prefix) -> String {
        let mut new_name = if prefix.forbidden {
            name[prefix.text.len()..].to_string()
        } else {
            name.to_string()
        };
        if !name.ends_with('?') {
            new_name.push('?');
        }
        new_name
    }

    /// `allowed_method_name?(method_name, prefix)`.
    fn allowed_method_name(&self, name: &str, prefix: &Prefix) -> bool {
        !(name.starts_with(&prefix.text) && prefix.regex.find(name).is_some())
            || name == self.expected_name(name, prefix)
            || name.ends_with('=')
            || self.allowed.allowed_method(name)
    }

    fn message(&self, name: &str, prefix: &Prefix) -> String {
        format!("Rename `{name}` to `{}`.", self.expected_name(name, prefix))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            source: file.source,
            offenses: vec![],
            boolean_sig_defs: HashSet::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'c> {
    cfg: &'c Cfg,
    /// Decodes names from the source encoding, as Parser's buffer does.
    source: &'c crate::source::SourceFile,
    offenses: Vec<Offense>,
    /// Start offsets of the defs whose Parser left sibling is a
    /// `sig { returns(T::Boolean) }` block.
    boolean_sig_defs: HashSet<usize>,
}

/// The single statement of a body (Parser's body node when it is not a
/// `begin`).
fn single_statement<'pr>(statements: Option<StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let body = statements?.body();
    if body.len() == 1 {
        body.iter().next()
    } else {
        None
    }
}

/// [`single_statement`] of a `class`/`sclass` body (a BeginNode body is a
/// Parser `rescue`/`ensure`/`kwbegin`).
fn single_body_statement<'pr>(body: Option<Node<'pr>>) -> Option<Node<'pr>> {
    single_statement(body?.as_statements_node())
}

/// `sorbet_return_type(node)` matched and the type's source is
/// `T::Boolean`.
fn boolean_sig(node: &Node<'_>) -> bool {
    let Some(sig) = node.as_call_node() else {
        return false;
    };
    if sig.name().as_slice() != b"sig" || sig.receiver().is_some() || sig.arguments().is_some() {
        return false;
    }
    let Some(block) = sig.block().and_then(|b| b.as_block_node()) else {
        return false;
    };
    if block
        .parameters()
        .is_some_and(|p| p.as_block_parameters_node().is_none())
    {
        return false;
    }
    let Some(ret) = single_statement(block.body().and_then(|b| b.as_statements_node()))
        .and_then(|s| s.as_call_node())
    else {
        return false;
    };
    if ret.name().as_slice() != b"returns" || ret.is_safe_navigation() || ret.block().is_some() {
        return false;
    }
    let Some(args) = ret.arguments() else {
        return false;
    };
    let args = args.arguments();
    args.len() == 1
        && args
            .iter()
            .next()
            .is_some_and(|t| t.location().as_slice() == b"T::Boolean")
}

impl Walker<'_> {
    fn add(&mut self, begin: usize, end: usize, message: String) {
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            None,
        ));
    }

    /// Records `cur` when it is a def whose Parser left sibling is `prev`.
    fn pair(&mut self, prev: Option<&Node<'_>>, cur: Option<&Node<'_>>) {
        if let (Some(prev), Some(cur)) = (prev, cur)
            && cur.as_def_node().is_some()
            && boolean_sig(prev)
        {
            self.boolean_sig_defs
                .insert(cur.location().start() as usize);
        }
    }

    /// Records the defs among consecutive Parser children.
    fn pairs<'pr>(&mut self, nodes: impl Iterator<Item = Node<'pr>>) {
        if !self.cfg.use_sorbet_sigs {
            return;
        }
        let mut prev: Option<Node<'pr>> = None;
        for node in nodes {
            self.pair(prev.as_ref(), Some(&node));
            prev = Some(node);
        }
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.receiver().is_some() {
            return;
        }
        let macro_name = self.source.decode_bytes(call.name().as_slice());
        if !self.cfg.macros.iter().any(|m| *m == macro_name) {
            return;
        }
        let Some(sym) = call
            .arguments()
            .and_then(|a| a.arguments().iter().next())
            .and_then(|a| a.as_symbol_node())
        else {
            return;
        };
        let name = self.source.decode_bytes(sym.unescaped()).into_owned();
        let loc = sym.location();
        for prefix in &self.cfg.prefixes {
            if self.cfg.allowed_method_name(&name, prefix) {
                continue;
            }
            let message = self.cfg.message(&name, prefix);
            self.add(loc.start() as usize, loc.end() as usize, message);
        }
    }

    fn on_def(&mut self, def: &DefNode<'_>) {
        // Parser's `method_name` is the name token (`~@`, `!@`), which
        // Prism's `name` normalizes (`~`, `!`).
        let name = self.source.decode_bytes(def.name_loc().as_slice()).into_owned();
        let prefixes: Vec<&Prefix> = self
            .cfg
            .prefixes
            .iter()
            .filter(|p| !self.cfg.allowed_method_name(&name, p))
            .collect();
        if prefixes.is_empty()
            || (self.cfg.use_sorbet_sigs
                && !self
                    .boolean_sig_defs
                    .contains(&(def.location().start() as usize)))
        {
            return;
        }
        let loc = def.name_loc();
        for prefix in prefixes {
            let message = self.cfg.message(&name, prefix);
            self.add(loc.start() as usize, loc.end() as usize, message);
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        if let Some(args) = node.arguments() {
            self.pairs(args.arguments().iter());
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if let Some(args) = node.arguments() {
            self.pairs(args.arguments().iter());
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_yield_node(&mut self, node: &ruby_prism::YieldNode<'pr>) {
        if let Some(args) = node.arguments() {
            self.pairs(args.arguments().iter());
        }
        ruby_prism::visit_yield_node(self, node);
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        if node.body().len() >= 2 {
            self.pairs(node.body().iter());
        }
        ruby_prism::visit_statements_node(self, node);
    }

    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'pr>) {
        self.pairs([node.left(), node.right()].into_iter());
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'pr>) {
        self.pairs([node.left(), node.right()].into_iter());
        ruby_prism::visit_or_node(self, node);
    }

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        self.pairs(node.elements().iter());
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'pr>) {
        self.pairs([node.key(), node.value()].into_iter());
        ruby_prism::visit_assoc_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        if self.cfg.use_sorbet_sigs {
            self.pair(
                node.superclass().as_ref(),
                single_body_statement(node.body()).as_ref(),
            );
        }
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        if self.cfg.use_sorbet_sigs {
            self.pair(
                Some(&node.expression()),
                single_body_statement(node.body()).as_ref(),
            );
        }
        ruby_prism::visit_singleton_class_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        if self.cfg.use_sorbet_sigs {
            // `(if cond then else)`.
            let then = single_statement(node.statements());
            self.pair(Some(&node.predicate()), then.as_ref());
            if let Some(els) = node.subsequent().and_then(|s| s.as_else_node()) {
                self.pair(then.as_ref(), single_statement(els.statements()).as_ref());
            }
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        if self.cfg.use_sorbet_sigs {
            // `(if cond else_body body)`.
            let els = node
                .else_clause()
                .and_then(|e| single_statement(e.statements()));
            self.pair(Some(&node.predicate()), els.as_ref());
            self.pair(els.as_ref(), single_statement(node.statements()).as_ref());
        }
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        if self.cfg.use_sorbet_sigs {
            self.pair(
                Some(&node.predicate()),
                single_statement(node.statements()).as_ref(),
            );
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        if self.cfg.use_sorbet_sigs {
            self.pair(
                Some(&node.predicate()),
                single_statement(node.statements()).as_ref(),
            );
        }
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_when_node(&mut self, node: &ruby_prism::WhenNode<'pr>) {
        // `(when conds... body)`.
        self.pairs(
            node.conditions()
                .iter()
                .chain(single_statement(node.statements())),
        );
        ruby_prism::visit_when_node(self, node);
    }

    fn visit_return_node(&mut self, node: &ruby_prism::ReturnNode<'pr>) {
        if let Some(args) = node.arguments() {
            self.pairs(args.arguments().iter());
        }
        ruby_prism::visit_return_node(self, node);
    }

    fn visit_next_node(&mut self, node: &ruby_prism::NextNode<'pr>) {
        if let Some(args) = node.arguments() {
            self.pairs(args.arguments().iter());
        }
        ruby_prism::visit_next_node(self, node);
    }

    fn visit_break_node(&mut self, node: &ruby_prism::BreakNode<'pr>) {
        if let Some(args) = node.arguments() {
            self.pairs(args.arguments().iter());
        }
        ruby_prism::visit_break_node(self, node);
    }

    fn visit_range_node(&mut self, node: &ruby_prism::RangeNode<'pr>) {
        // `(irange lhs rhs)`.
        if self.cfg.use_sorbet_sigs {
            self.pair(node.left().as_ref(), node.right().as_ref());
        }
        ruby_prism::visit_range_node(self, node);
    }

    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'pr>) {
        // `(for var iter body)`.
        if self.cfg.use_sorbet_sigs {
            self.pair(
                Some(&node.collection()),
                single_statement(node.statements()).as_ref(),
            );
        }
        ruby_prism::visit_for_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        // Without a `rescue`, `(ensure body ensure_body)`.
        if self.cfg.use_sorbet_sigs
            && node.rescue_clause().is_none()
            && let Some(ensure) = node.ensure_clause()
        {
            self.pair(
                single_statement(node.statements()).as_ref(),
                single_statement(ensure.statements()).as_ref(),
            );
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        // `rescue a, b` is `(resbody (array a b) ...)`.
        self.pairs(node.exceptions().iter());
        ruby_prism::visit_rescue_node(self, node);
    }
}
