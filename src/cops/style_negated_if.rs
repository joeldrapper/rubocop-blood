//! `Style/NegatedIf`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `if` node that is an
//! `if` (not `unless`, `elsif` or a ternary), skips it when `EnforcedStyle`
//! is `prefix` and the node is a modifier or `postfix` and it is not, and
//! then runs `NegativeConditional#check_negative_conditional` (ported below
//! as [`negative_conditional`], for `Style/NegatedUnless` and
//! `Style/NegatedWhile` to reuse).
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `if` is Prism's `IfNode`: `if`/modifier `if` (keyword `if`),
//!   `elsif` (keyword `elsif`, reached through `subsequent`) and the ternary
//!   (no keyword). `unless` is a separate `UnlessNode`, never checked here.
//!   An `IfNode`/`UnlessNode` that is an `InNode`'s pattern is Parser's
//!   `if_guard`/`unless_guard`, not an `if`, so it is skipped (its children
//!   are still visited).
//! * `modifier_form?` (`loc.end` is nil) is a missing `end_keyword_loc`.
//! * `node.else?` (`loc.else`, also set by an `elsif`) is a `subsequent`.
//! * Parser's `begin` (a parenthesized expression) is a `ParenthesesNode`:
//!   its children are the `StatementsNode` body's statements (none for
//!   `()`). Parser's `(send recv :!)` is a `CallNode` named `!` without `&.`,
//!   arguments, a block argument (Parser's `block_pass` argument) or a
//!   literal block (Parser wraps the send in a `block` node). Prism gives
//!   `not()` and `!()` a `ParenthesesNode` receiver, Parser `(begin)`; Prism
//!   drops the parentheses of `not(x)` from the receiver, as Parser does.
//! * The offense is the whole `IfNode` (for a modifier, from the body to the
//!   end of the condition; heredoc bodies are outside both ranges).
//!
//! Upstream quirk reproduced: a condition whose innermost parentheses are
//! empty but nested (`x if (())`, `x if (a; ())`) makes the unwrapping loop
//! call `begin_type?` on `nil`; upstream's `NoMethodError` is reported as a
//! cop error at the `if` node, with no offense.

use crate::offense::{Offense, Severity};
use negative_conditional::{Negation, Style};
use ruby_prism::{IfNode, InNode, Visit};

pub const COP_NAME: &str = "Style/NegatedIf";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NegatedIf),
    notes: "zero diffs (offenses + corrections): spec corpus, 5 repos default/src, EnforcedStyle prefix/postfix on default repos, autocorrect -a/-A on rails/mastodon/discourse and -A on rubocop specs, adversarial inputs incl. the `if (())` NoMethodError",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NegatedIf;

struct Config {
    style: Style,
}

impl super::NativeCop for NegatedIf {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config {
            style: negative_conditional::enforced_style(cop_config)?,
        }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            style: self.style,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    style: Style,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    /// `on_if`.
    fn check(&mut self, node: &IfNode<'_>) {
        // `unless` is an `UnlessNode`; a ternary has no keyword.
        let Some(keyword) = node.if_keyword_loc() else {
            return;
        };
        if keyword.as_slice() != b"if" {
            return; // `elsif`
        }
        if self.style.correct_style(node.end_keyword_loc().is_none()) {
            return;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        match negative_conditional::check_negative_conditional(
            node.predicate(),
            node.subsequent().is_some(),
        ) {
            Negation::None => {}
            Negation::Error => {
                self.file.cop_error(negative_conditional::begin_type_error(
                    COP_NAME,
                    self.file.source,
                    begin,
                ));
            }
            Negation::Single(call) => {
                let edits = negative_conditional::correct_negative_condition(
                    self.file.source,
                    (keyword.start() as usize, keyword.end() as usize),
                    "unless",
                    &call,
                );
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: negative_conditional::message("unless", "if"),
                    begin,
                    end,
                    correctable: true,
                    edits,
                    ..Default::default()
                });
            }
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.check(node);
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        // A guard is Parser's `if_guard`/`unless_guard`, not an `if`.
        let pattern = node.pattern();
        if let Some(guard) = pattern.as_if_node() {
            ruby_prism::visit_if_node(self, &guard);
        } else if let Some(guard) = pattern.as_unless_node() {
            ruby_prism::visit_unless_node(self, &guard);
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

/// Upstream's `NegativeConditional` mixin (shared by `Style/NegatedIf`,
/// `Style/NegatedUnless` and `Style/NegatedWhile`), the `EnforcedStyle`
/// part of `ConfigurableEnforcedStyle` that `NegatedIf`/`NegatedUnless`
/// read, and `ConditionCorrector.correct_negative_condition`.
///
/// For `Style/NegatedWhile`: Parser's `while`/`until` are Prism's
/// `WhileNode`/`UntilNode` without the `begin_modifier` flag (`begin ... end
/// while x` is Parser's `while_post`, which `on_while` never sees); pass
/// `has_else: false` (`node.if_type?` is false there).
/// For `Style/NegatedUnless`: Parser's `unless` is an `if` node, so pass
/// whether the `UnlessNode` has an `else_clause`.
pub mod negative_conditional {
    use crate::offense::Edit;
    use crate::source::SourceFile;
    use ruby_prism::{CallNode, Node};

    /// `NegativeConditional::MSG`, formatted.
    pub fn message(inverse: &str, current: &str) -> String {
        format!("Favor `{inverse}` over `{current}` for negative conditions.")
    }

    /// `EnforcedStyle` (`both`, `prefix`, `postfix`). A style the cop's
    /// `SupportedStyles` lists but the cop does not know makes
    /// `correct_style?` false for every node, as `both` does.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Style {
        Both,
        Prefix,
        Postfix,
    }

    impl Style {
        /// `correct_style?(node)`: `(style == :prefix && node.modifier_form?)
        /// || (style == :postfix && !node.modifier_form?)`.
        pub fn correct_style(self, modifier_form: bool) -> bool {
            match self {
                Style::Prefix => modifier_form,
                Style::Postfix => !modifier_form,
                Style::Both => false,
            }
        }
    }

    /// Reads `EnforcedStyle` as `ConfigurableEnforcedStyle#style` does:
    /// `Err` when upstream would raise (`Unknown style ... selected!`, or a
    /// value without `to_sym`), so the runner bridges that configuration.
    pub fn enforced_style(cop_config: &crate::config::CopConfig) -> Result<Style, String> {
        use crate::config::Value;
        let sym = |v: &Value| match v {
            Value::Str(s) | Value::Sym(s) => Some(s.clone()),
            _ => None,
        };
        let style = cop_config
            .get("EnforcedStyle")
            .and_then(sym)
            .ok_or("EnforcedStyle is not a string")?;
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(a)) => a
                .iter()
                .map(sym)
                .collect::<Option<Vec<String>>>()
                .ok_or("SupportedStyles holds a non-string")?,
            _ => return Err("SupportedStyles is not an array".into()),
        };
        if !supported.contains(&style) {
            return Err(format!("Unknown style {style} selected!"));
        }
        Ok(match style.as_str() {
            "prefix" => Style::Prefix,
            "postfix" => Style::Postfix,
            _ => Style::Both,
        })
    }

    /// What `check_negative_conditional` decides for a node.
    pub enum Negation<'pr> {
        /// No offense.
        None,
        /// An offense: the innermost condition, a single `!` send (the
        /// node `ConditionCorrector` rewrites).
        Single(CallNode<'pr>),
        /// Upstream raises `NoMethodError` (`begin_type?` on `nil`): the
        /// innermost parentheses of a nested condition are empty. Report it
        /// with [`begin_type_error`].
        Error,
    }

    /// `check_negative_conditional(node, ...)` for a node whose `condition`
    /// is `condition` and whose `node.if_type? && node.else?` is `has_else`.
    pub fn check_negative_conditional<'pr>(condition: Node<'pr>, has_else: bool) -> Negation<'pr> {
        // `empty_condition?`: `(begin)`.
        if let Some(p) = condition.as_parentheses_node()
            && p.body().is_none()
        {
            return Negation::None;
        }
        // `condition = condition.children.last while condition.begin_type?`
        let mut cond = condition;
        while let Some(p) = cond.as_parentheses_node() {
            let last = match p.body() {
                None => None,
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().last(),
                    None => Some(b),
                },
            };
            match last {
                Some(n) => cond = n,
                None => return Negation::Error,
            }
        }
        let Some(call) = cond.as_call_node() else {
            return Negation::None;
        };
        if !single_negative(&call) {
            return Negation::None;
        }
        if has_else {
            return Negation::None;
        }
        Negation::Single(call)
    }

    /// `(send !(send _ :!) :!)`.
    fn single_negative(call: &CallNode<'_>) -> bool {
        if !bare_not(call) {
            return false;
        }
        match call.receiver() {
            Some(r) => !r.as_call_node().is_some_and(|c| bare_not(&c)),
            // Prism always gives `!` a receiver; Parser's nil would pass.
            None => true,
        }
    }

    /// `(send _ :!)`: a `!` send with no arguments, not `&.` nor a block.
    fn bare_not(call: &CallNode<'_>) -> bool {
        call.name().as_slice() == b"!"
            && !call.is_safe_navigation()
            && call.arguments().is_none()
            && call.block().is_none()
    }

    /// The cop error upstream reports for [`Negation::Error`], at the node
    /// starting at byte `begin`.
    pub fn begin_type_error(
        cop: &'static str,
        source: &SourceFile,
        begin: usize,
    ) -> crate::cops::CopError {
        let (line, column) = source.line_index().line_col(begin);
        crate::cops::CopError {
            cop,
            line: Some(line as u64),
            column: Some(column as u64),
            class: "NoMethodError".into(),
            message: "undefined method `begin_type?' for nil".into(),
        }
    }

    /// `ConditionCorrector.correct_negative_condition`: the keyword becomes
    /// `inverse_keyword` and the `!` send its receiver's source.
    pub fn correct_negative_condition(
        source: &SourceFile,
        keyword: (usize, usize),
        inverse_keyword: &str,
        condition: &CallNode<'_>,
    ) -> Vec<Edit> {
        let loc = condition.location();
        let mut replacement = vec![];
        if let Some(r) = condition.receiver() {
            let rl = r.location();
            source.buffer_bytes(rl.start() as usize, rl.end() as usize, &mut replacement);
        }
        vec![
            Edit {
                begin: keyword.0,
                end: keyword.1,
                replacement: inverse_keyword.as_bytes().to_vec(),
                replacement_json: None,
            },
            Edit {
                begin: loc.start() as usize,
                end: loc.end() as usize,
                replacement,
                replacement_json: None,
            },
        ]
    }
}
