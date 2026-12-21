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

use super::nodes::Kind;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Style/AmbiguousEndlessMethodDefinition";

pub const COP: super::Cop = super::Cop {
    native: Some(&AmbiguousEndlessMethodDefinition),
    status: super::Status::Verified,
    notes: "Verified 0 diffs (offenses + -a/-A): spec corpus (13), corpus src/default and repo difftest with --only, spec-suite difftest (13), -a/-A difftests (repos + mini corpus, 26); adversarial (defs in conditions / right of and/or, &&, heredocs, CRLF, multibyte, binary, Shift_JIS, tabs, receivers, operator names, rescue, line continuations, _1/it, &.) at TargetRubyVersion 3.0-3.2 whitequark, 3.3/3.4 prism, 3.4 whitequark, IndentationWidth variants; -a/-A with all default cops x Style/EndlessMethod styles match upstream except where other cops diverge (native == bridged for this cop)",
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

    fn native_autocorrect(&self) -> bool {
        true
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
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::WhileNode,
            Kind::UntilNode,
            Kind::AndNode,
            Kind::OrNode,
        ]) {
            v.on_node(nodes.node(id));
        }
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

impl<'pr> Checker<'_, '_> {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'pr>) {
        if let Some(node) = n.as_if_node() {
            let node = &node;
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
        } else if let Some(node) = n.as_unless_node() {
            let node = &node;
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
        } else if let Some(node) = n.as_while_node() {
            let node = &node;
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
        } else if let Some(node) = n.as_until_node() {
            let node = &node;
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
        } else if let Some(node) = n.as_and_node() {
            let node = &node;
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
        } else if let Some(node) = n.as_or_node() {
            let node = &node;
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
        }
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
        // Built from the buffer's bytes (`Range#source` of a binary or
        // re-encoded source), not lossy UTF-8 text.
        let push =
            |out: &mut Vec<u8>, b: u32, e: u32| src.buffer_bytes(b as usize, e as usize, out);
        let name = def.name_loc();
        let mut out = b"def ".to_vec();
        if def.receiver().is_some() {
            let mut receiver = vec![];
            push(&mut receiver, def.def_keyword_loc().end(), name.start());
            let lead = receiver
                .iter()
                .take_while(|b| {
                    matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' | b'\0')
                })
                .count();
            out.extend_from_slice(&receiver[lead..]);
        }
        push(&mut out, name.start(), name.end());
        match (def.parameters(), def.lparen_loc(), def.rparen_loc()) {
            (Some(_), Some(l), Some(r)) => push(&mut out, l.start(), r.end()),
            (Some(p), _, _) => push(&mut out, p.location().start(), p.location().end()),
            _ => {}
        }
        let loc = def.location();
        let column = super::util::column(src, loc.start() as usize);
        out.push(b'\n');
        out.extend(std::iter::repeat_n(b' ', column + self.width));
        if let Some(b) = def.body() {
            push(&mut out, b.location().start(), b.location().end());
        }
        out.push(b'\n');
        out.extend(std::iter::repeat_n(b' ', column));
        out.extend_from_slice(b"end");
        Edit {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            replacement: out,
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
