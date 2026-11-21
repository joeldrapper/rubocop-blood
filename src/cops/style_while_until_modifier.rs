//! `Style/WhileUntilModifier`, matched on Prism's AST.
//!
//! Upstream is `StatementModifier#single_line_as_modifier?` on every
//! keyword `while`/`until` (Parser's `while`/`until`: Prism's loops but the
//! `begin ... end while` ones, which are `while_post`/`until_post`), with
//! `non_eligible_body?` also rejecting a conditional (`if`, ternary and
//! modifier forms included, `while`, `until`, `case`, `case`/`in`) or a
//! `kwbegin` body. The correction replaces the loop with its modifier form.
//!
//! The mixin is the one `Style/IfUnlessModifier` ports
//! (`style_if_unless_modifier.rs`): this cop runs its [`Walker`] with
//! [`Target::WhileUntil`], which calls [`Walker::on_while`] on each loop.
//! Unlike `IfUnlessModifier` there is no "too long" check, no `ignore_node`
//! and no `chained?`/nested-conditional/collection exclusions.

use super::style_if_unless_modifier::{
    Body, IfLike, Target, Walker, parser_body, range, settings, walk,
};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::Node;

pub const COP_NAME: &str = "Style/WhileUntilModifier";

const MSG: &str = "Favor modifier `%s` usage when having a single-line body.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    native: Some(&WhileUntilModifier),
    status: super::Status::Ported,
    notes: "zero diffs: spec corpus, real-world corpus, Layout/LineLength stress; native autocorrect",
};

pub struct WhileUntilModifier;

struct Configured(super::style_if_unless_modifier::Settings);

impl super::NativeCop for WhileUntilModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured(settings(cop_config, config)?)))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        walk(
            file.source,
            file.parse,
            &self.0,
            file.comment_config,
            file.ignore_disable_comments,
            Target::WhileUntil,
        )
    }
}

impl<'pr> Walker<'_, 'pr> {
    /// `on_while` / `on_until` for the node on top of the stack.
    pub(super) fn on_while(&mut self) {
        let k = self.stack.len() - 1;
        let node = match &self.stack[k] {
            Node::WhileNode { .. } => {
                let w = self.stack[k].as_while_node().expect("while");
                if w.is_begin_modifier() {
                    return;
                }
                IfLike::While(w)
            }
            Node::UntilNode { .. } => {
                let u = self.stack[k].as_until_node().expect("until");
                if u.is_begin_modifier() {
                    return;
                }
                IfLike::Until(u)
            }
            _ => return,
        };
        let body = parser_body(node.statements());
        let cond = node.predicate();
        let Body::One(body) = body else {
            // No body (`nil`) or several statements (a `begin`).
            return;
        };
        if self.loop_non_eligible_node(k, &node)
            || self.loop_non_eligible_body(&body)
            || super::style_if_unless_modifier::non_eligible_condition(&cond)
            || !self.modifier_fits_on_single_line(k, &node, &body, &cond)
        {
            return;
        }
        let kw = node.keyword_loc().expect("keyword");
        if !self.seen.insert(kw) {
            return;
        }
        let keyword = String::from_utf8_lossy(&self.raw[kw.0..kw.1]);
        let message = MSG.replace("%s", &keyword);
        let src = self.src;
        let get = |b: usize, e: usize| {
            let mut out = vec![];
            src.buffer_bytes(b, e, &mut out);
            out
        };
        let parens = self.parenthesize(k);
        let replacement = self.to_modifier_form(k, &node, &body, &cond, parens, &get);
        let nr = node.range();
        let edits = vec![Edit {
            begin: nr.0,
            end: nr.1,
            replacement,
            replacement_json: None,
        }];
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            kw.0,
            kw.1,
            Some(edits),
        ));
    }

    /// `non_eligible_node?`.
    fn loop_non_eligible_node(&self, k: usize, node: &IfLike<'pr>) -> bool {
        // `modifier_form?`: no `end`.
        if node.end_loc().is_none() {
            return true;
        }
        let r = node.range();
        self.nonempty_lines_over_3(r)
            || self.comment_at(self.line(r.1)).is_some()
            || (self.first_line_comment(k).is_some() && self.code_after(node).is_some())
    }

    /// `non_eligible_body?` (the body is one Parser node).
    fn loop_non_eligible_body(&self, body: &Node<'pr>) -> bool {
        let conditional = match body {
            Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::CaseNode { .. }
            | Node::CaseMatchNode { .. } => true,
            Node::WhileNode { .. } => !body.as_while_node().expect("while").is_begin_modifier(),
            Node::UntilNode { .. } => !body.as_until_node().expect("until").is_begin_modifier(),
            _ => false,
        };
        // `kwbegin_type?`: `begin ... end`, with or without `rescue`.
        let kwbegin = body
            .as_begin_node()
            .is_some_and(|b| b.begin_keyword_loc().is_some());
        if conditional || kwbegin || body.as_parentheses_node().is_some() {
            return true;
        }
        let r = range(body);
        self.comment_in_lines(self.line(r.0), self.line(r.1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceFile;
    use std::path::PathBuf;

    type Found = Vec<(String, String, Vec<(usize, usize, String)>)>;

    fn run(src: &str, max: Option<i64>) -> Found {
        let cfg = super::super::style_if_unless_modifier::Settings {
            max,
            tab_width: 2,
            allowed_patterns: vec![],
            allow_cop_directives: true,
            uri: None,
            space_inside_parens: false,
        };
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let mut offs = walk(&file, &parse, &cfg, None, false, Target::WhileUntil);
        offs.sort_by_key(|o| o.begin);
        offs.into_iter()
            .map(|o| {
                (
                    src[o.begin..o.end].to_string(),
                    o.message,
                    o.edits
                        .into_iter()
                        .map(|e| (e.begin, e.end, String::from_utf8(e.replacement).unwrap()))
                        .collect(),
                )
            })
            .collect()
    }

    #[test]
    fn simple_loops() {
        let o = run("while x < 10\n  x += 1\nend\n", Some(80));
        assert_eq!(
            o,
            vec![(
                "while".to_string(),
                "Favor modifier `while` usage when having a single-line body.".to_string(),
                vec![(0, 25, "x += 1 while x < 10".to_string())]
            )]
        );
        let o = run("until x\n  y\nend\n", Some(80));
        assert_eq!(o[0].0, "until");
        assert_eq!(o[0].2[0].2, "y until x");
    }

    #[test]
    fn non_eligible() {
        for src in [
            "while x\n  y if z\nend\n",
            "while x\n  z ? a : b\nend\n",
            "while x\n  a while b\nend\n",
            "while x\n  case a; when 1 then b; end\nend\n",
            "while x\n  begin a end\nend\n",
            "while x\n  (a)\nend\n",
            "while x\n  a; b\nend\n",
            "while x\nend\n",
            "while (a = b)\n  c\nend\n",
            "while x\n  a # c\nend\n",
            "while x # c\n  a\nend; b\n",
            "begin\n  a\nend while x\n",
            "a while x\n",
        ] {
            assert!(run(src, Some(80)).is_empty(), "{src}");
        }
        // A `begin ... end while` body is not a conditional.
        assert_eq!(
            run("while x\n  begin; a; end while y\nend\n", Some(80)).len(),
            1
        );
    }

    #[test]
    fn line_length_and_parens() {
        let src = format!("while x\n  {}\nend\n", "a".repeat(40));
        assert!(run(&src, Some(40)).is_empty());
        assert_eq!(run(&src, Some(50)).len(), 1);
        assert_eq!(run(&src, None).len(), 1);
        let o = run("y = while a\n  b\nend\n", Some(80));
        assert_eq!(o[0].2[0].2, "(b while a)");
        let o = run("while a # note\n  b\nend\n", Some(80));
        assert_eq!(o[0].2[0].2, "b while a # note");
        assert!(
            run(
                "while a # rubocop:disable Style/WhileUntilModifier\n  b\nend; c\n",
                Some(80)
            )
            .len()
                == 1
        );
    }
}
