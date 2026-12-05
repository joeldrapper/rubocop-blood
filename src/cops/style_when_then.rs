//! `Style/WhenThen`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `when` that is on one line, has
//! a body and is not written with `then`, and flags its `loc.begin` (the
//! `;` that separates the conditions from the body), replacing it with
//! `" then"`.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `when` is Prism's `WhenNode`; `conditions` are the same nodes
//!   with the same source (a splat condition is a `SplatNode` with `*`).
//! * `body` is `statements()`: Parser's body is `nil` exactly when Prism
//!   has no statements (`when b;` or `when b; ;`).
//! * `then?` is `then_keyword_loc()`: Prism records only a `then` keyword
//!   there, never a `;`.
//! * `multiline?` is the `when` expression (keyword to the end of the body,
//!   which is the end of Prism's `WhenNode` location when there are
//!   statements) spanning more than one line, i.e. a line break inside the
//!   raw bytes of that range.
//! * `loc.begin` is the first `;` after the last condition: on a single-line
//!   `when` with a body and no `then`, only spaces and that `;` can follow
//!   the last condition (a newline or comment would make it multiline).
//!   Parser keeps the first `;` of `when b;; c` as `loc.begin`.
//! * The message joins the conditions' sources with `, `, as Parser's
//!   range sources read (decoded, CRLF normalised).

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Visit, WhenNode};

pub const COP_NAME: &str = "Style/WhenThen";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&WhenThen),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            edge and ISO-8859-1/Shift_JIS/CRLF fixtures, autocorrect -a/-A on rails, \
            mastodon, discourse and the spec corpus",
};

pub struct WhenThen;

struct Configured;

impl super::NativeCop for WhenThen {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node())
    }
}

pub fn check(source: &SourceFile, root: &ruby_prism::Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_when(&mut self, node: &WhenNode<'_>) {
        let src = &self.source.raw;
        let Some(body) = node.statements() else {
            return;
        };
        if node.then_keyword_loc().is_some() {
            return;
        }
        let start = node.location().start() as usize;
        let end = body.location().end() as usize;
        if src[start..end].contains(&b'\n') {
            return;
        }
        let mut sources = vec![];
        let mut cond_end = start;
        for cond in node.conditions().iter() {
            let loc = cond.location();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            sources.push(self.source.text(b, e).into_owned());
            cond_end = e;
        }
        let Some(semi) = src[cond_end..end].iter().position(|&b| b == b';') else {
            return;
        };
        let begin = cond_end + semi;
        let expression = sources.join(", ");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Do not use `when {expression};`. Use `when {expression} then` instead."
            ),
            begin,
            end: begin + 1,
            correctable: true,
            edits: vec![Edit {
                begin,
                end: begin + 1,
                replacement: b" then".to_vec(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_when_node(&mut self, node: &WhenNode<'pr>) {
        self.on_when(node);
        ruby_prism::visit_when_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&file, &result.node())
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    #[test]
    fn offenses() {
        assert_eq!(
            run("case a\nwhen b; c\nend\n"),
            vec![(
                ";".into(),
                "Do not use `when b;`. Use `when b then` instead.".into()
            )]
        );
        assert_eq!(
            run("case a\nwhen b, *c ;; d\nend\n")[0].1,
            "Do not use `when b, *c;`. Use `when b, *c then` instead."
        );
        assert_eq!(run("case a; when b; c; end\n").len(), 1);
    }

    #[test]
    fn no_offenses() {
        assert!(run("case a\nwhen b then c; d\nend\n").is_empty());
        assert!(run("case a\nwhen b\n  c; d\nend\n").is_empty());
        assert!(run("case a\nwhen b;\n  c\nend\n").is_empty());
        assert!(run("case a\nwhen b\nend\n").is_empty());
        assert!(run("case a\nwhen b; ;\nend\n").is_empty());
        assert!(run("case a\nwhen b,\n c; d\nend\n").is_empty());
    }
}
