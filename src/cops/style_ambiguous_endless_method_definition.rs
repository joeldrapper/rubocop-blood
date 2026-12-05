//! `Style/AmbiguousEndlessMethodDefinition`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every endless `def`/`defs` whose parent
//! matches `^${(if _ <any_def _>) ({and or} any_def _) ({while until} _
//! any_def)}`, is a modifier form (`and`/`or` always are, `&&`/`||`
//! included), and whose body holds no heredoc. The offense is the parent
//! node; the correction (`EndlessMethodRewriter#correct_to_multiline`)
//! replaces the def with a multi-line one.
//!
//! The pattern only asks for *a* def among the parent's children, not the
//! visited one, so a def in the condition (`def a() end if def b = 1`) or
//! on the right of `and` matches as soon as the other child is a def. Every
//! def under one parent reports at the parent's range, so the first one in
//! Parser's visiting order (condition first, then the body; left, then
//! right) that passes the checks wins and its correction is kept; the
//! others are duplicates `add_offense` drops.
//!
//! Prism ↔ Parser: a modifier `if` (`IfNode` with an `if` keyword and no
//! `end`) is `(if cond body nil)`, a modifier `UnlessNode` is `(if cond nil
//! body)`, a modifier `WhileNode`/`UntilNode` (no closing `end`, not
//! `begin ... end while`, which is Parser's `while_post`) is `(while cond
//! body)`; their single statement is the Parser child. `AndNode`/`OrNode`
//! map onto `and`/`or` with their operator as the keyword.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Style/AmbiguousEndlessMethodDefinition";

pub const COP: super::Cop = super::Cop {
    native: Some(&AmbiguousEndlessMethodDefinition),
    status: super::Status::Ported,
    notes: "zero diffs (offenses + corrections): spec corpus, corpus src/default with --only, IndentationWidth variants, adversarial inputs (defs in conditions / right of and, &&, heredocs, CRLF, multibyte, receivers, operator names)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct AmbiguousEndlessMethodDefinition;

pub struct Config {
    width: usize,
}

impl super::NativeCop for AmbiguousEndlessMethodDefinition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config {
            width: super::style_trailing_body_on_method_definition::trailing_body::configured_indentation_width(
                cop_config, config,
            )?,
        }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            width: self.width,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    width: usize,
    offenses: Vec<Offense>,
}

/// The single statement of a modifier form's body.
fn single<'pr>(s: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let s = s?;
    let mut it = s.body().iter();
    let first = it.next()?;
    it.next().is_none().then_some(first)
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let modifier = node.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
            && node.end_keyword_loc().is_none();
        if modifier && let Some(body) = single(node.statements()) {
            self.check(
                &node.as_node(),
                "if",
                body.as_def_node().is_some(),
                &[Some(node.predicate()), Some(body)],
            );
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        if node.end_keyword_loc().is_none()
            && let Some(body) = single(node.statements())
        {
            self.check(
                &node.as_node(),
                "unless",
                body.as_def_node().is_some(),
                &[Some(node.predicate()), Some(body)],
            );
        }
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        if node.end_keyword_loc().is_none()
            && !node.is_begin_modifier()
            && let Some(body) = single(node.statements())
        {
            self.check(
                &node.as_node(),
                "while",
                body.as_def_node().is_some(),
                &[Some(node.predicate()), Some(body)],
            );
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        if node.end_keyword_loc().is_none()
            && !node.is_begin_modifier()
            && let Some(body) = single(node.statements())
        {
            self.check(
                &node.as_node(),
                "until",
                body.as_def_node().is_some(),
                &[Some(node.predicate()), Some(body)],
            );
        }
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'pr>) {
        let keyword = self.file.source.text(
            node.operator_loc().start() as usize,
            node.operator_loc().end() as usize,
        );
        self.check(
            &node.as_node(),
            &keyword,
            node.left().as_def_node().is_some(),
            &[Some(node.left()), Some(node.right())],
        );
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'pr>) {
        let keyword = self.file.source.text(
            node.operator_loc().start() as usize,
            node.operator_loc().end() as usize,
        );
        self.check(
            &node.as_node(),
            &keyword,
            node.left().as_def_node().is_some(),
            &[Some(node.left()), Some(node.right())],
        );
        ruby_prism::visit_or_node(self, node);
    }
}

impl Checker<'_, '_> {
    /// `on_def` for each child of `operation` (in Parser's visiting order)
    /// when the pattern matches it (`matches`); the first def that passes
    /// reports, the rest would be duplicates at the same range.
    fn check(
        &mut self,
        operation: &Node<'_>,
        keyword: &str,
        matches: bool,
        children: &[Option<Node<'_>>],
    ) {
        if !matches {
            return;
        }
        let loc = operation.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        for child in children.iter().flatten() {
            let Some(def) = child.as_def_node() else {
                continue;
            };
            if def.equal_loc().is_none() || heredoc_in_body(&def) {
                continue;
            }
            let edit = self.correct_to_multiline(&def);
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: format!("Avoid using `{keyword}` statements with endless methods."),
                begin,
                end,
                correctable: true,
                edits: vec![edit],
                ..Default::default()
            });
            return;
        }
    }

    fn correct_to_multiline(&self, def: &DefNode<'_>) -> Edit {
        let src = self.file.source;
        let text = |b: u32, e: u32| src.text(b as usize, e as usize).into_owned();
        let name = def.name_loc();
        let receiver = if def.receiver().is_some() {
            text(def.def_keyword_loc().end(), name.start())
                .trim_start_matches([' ', '\t', '\n', '\x0b', '\x0c', '\r', '\0'])
                .to_string()
        } else {
            String::new()
        };
        let arguments = match (def.parameters(), def.lparen_loc(), def.rparen_loc()) {
            (Some(_), Some(l), Some(r)) => text(l.start(), r.end()),
            (Some(p), _, _) => text(p.location().start(), p.location().end()),
            _ => String::new(),
        };
        let body = def
            .body()
            .map(|b| text(b.location().start(), b.location().end()))
            .unwrap_or_default();
        let loc = def.location();
        let column = super::util::column(src, loc.start() as usize);
        let replacement = format!(
            "def {receiver}{}{arguments}\n{}{body}\n{}end",
            text(name.start(), name.end()),
            " ".repeat(column + self.width),
            " ".repeat(column),
        );
        Edit {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            replacement: replacement.into_bytes(),
            replacement_json: None,
        }
    }
}

/// `node.body.each_node(:any_str).any?(&:heredoc?)`.
fn heredoc_in_body(def: &DefNode<'_>) -> bool {
    struct Finder(bool);
    impl<'pr> Visit<'pr> for Finder {
        fn visit_string_node(&mut self, n: &ruby_prism::StringNode<'pr>) {
            self.0 |= n
                .opening_loc()
                .is_some_and(|o| o.as_slice().starts_with(b"<<"));
            ruby_prism::visit_string_node(self, n);
        }
        fn visit_interpolated_string_node(&mut self, n: &ruby_prism::InterpolatedStringNode<'pr>) {
            self.0 |= n
                .opening_loc()
                .is_some_and(|o| o.as_slice().starts_with(b"<<"));
            ruby_prism::visit_interpolated_string_node(self, n);
        }
        fn visit_x_string_node(&mut self, n: &ruby_prism::XStringNode<'pr>) {
            self.0 |= n.opening_loc().as_slice().starts_with(b"<<");
            ruby_prism::visit_x_string_node(self, n);
        }
        fn visit_interpolated_x_string_node(
            &mut self,
            n: &ruby_prism::InterpolatedXStringNode<'pr>,
        ) {
            self.0 |= n.opening_loc().as_slice().starts_with(b"<<");
            ruby_prism::visit_interpolated_x_string_node(self, n);
        }
    }
    let Some(body) = def.body() else {
        return false;
    };
    let mut f = Finder(false);
    f.visit(&body);
    f.0
}
