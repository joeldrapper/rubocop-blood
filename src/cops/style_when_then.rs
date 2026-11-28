//! `Style/WhenThen`, matched on Prism's AST.
//!
//! Upstream flags every `when` with a body that fits on one line and whose
//! `loc.begin` is not `then`, at `loc.begin`, and replaces it with ` then`.
//! A single-line `when` with a body and no `then` keyword separates them
//! with `;`: Parser's `then_t` is that `term` token, and Prism's
//! translation (target >= 3.3) finds it as the first `;` after the last
//! condition, past whitespace (`srange_semicolon`). `multiline?` is the
//! `when` node's range, from the keyword to the end of its body (a heredoc
//! body counts with its opening only).
//!
//! The message quotes each condition's `source`, transcoded to UTF-8 as
//! Parser's buffer is. In a binary (ASCII-8BIT) source upstream's message
//! keeps non-UTF-8 bytes as they are, which an `Offense` message (a
//! `String`) cannot: those bytes become U+FFFD (the correction is exact).

use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, Visit, WhenNode};

pub const COP_NAME: &str = "Style/WhenThen";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&WhenThen),
    notes: "0 diffs incl. -a/-A: spec corpus (2), 5 repos x default/own config (77), generated `when x;` corpus (263 at 3.3/3.4, 255 corrected at 2.7; CRLF, BOM, Latin-1, Shift_JIS); no options. Known diff: a non-ASCII condition in a `# encoding: binary` file (upstream's message keeps raw bytes, ours has U+FFFD)",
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
        let mut v = Checker {
            source: file.source,
            src: &file.source.raw,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    offenses: Vec<Offense>,
}

/// Ruby's `\s`.
fn ruby_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r' | b'\x0b' | b'\x0c')
}

impl Checker<'_> {
    fn check(&mut self, node: &WhenNode<'_>) {
        // `!node.body`
        let Some(body) = node.statements() else {
            return;
        };
        // `node.then?`
        if node.then_keyword_loc().is_some() {
            return;
        }
        let start = node.when_keyword_loc().start() as usize;
        let end = body.location().end() as usize;
        // `node.multiline?`
        if self.src[start..end].contains(&b'\n') {
            return;
        }
        let conditions: Vec<Node<'_>> = node.conditions().iter().collect();
        let Some(last) = conditions.last() else {
            return;
        };
        // `loc.begin`: the `;` between the conditions and the body.
        let from = last.location().end() as usize;
        let to = body.location().start() as usize;
        let Some(semi) = (from..to)
            .find(|&i| !ruby_space(self.src[i]))
            .filter(|&i| self.src[i] == b';')
        else {
            return;
        };
        let expression = conditions
            .iter()
            .map(|c| {
                // `source`: transcoded to UTF-8 as Parser's buffer is.
                let l = c.location();
                self.source
                    .text(l.start() as usize, l.end() as usize)
                    .into_owned()
            })
            .collect::<Vec<_>>()
            .join(", ");
        let message =
            format!("Do not use `when {expression};`. Use `when {expression} then` instead.");
        let edits = vec![Edit {
            begin: semi,
            end: semi + 1,
            replacement: b" then".to_vec(),
            replacement_json: None,
        }];
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            semi,
            semi + 1,
            Some(edits),
        ));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_when_node(&mut self, node: &WhenNode<'pr>) {
        self.check(node);
        ruby_prism::visit_when_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offenses(src: &str) -> Vec<(usize, usize, String, Vec<u8>)> {
        let parse = ruby_prism::parse(src.as_bytes());
        let source = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut v = Checker {
            source: &source,
            src: src.as_bytes(),
            offenses: vec![],
        };
        v.visit(&parse.node());
        v.offenses
            .into_iter()
            .map(|o| (o.begin, o.end, o.message, o.edits[0].replacement.clone()))
            .collect()
    }

    #[test]
    fn flags_semicolon() {
        let o = offenses("case a\nwhen b, c; d\nend\n");
        assert_eq!(
            o,
            vec![(
                16,
                17,
                "Do not use `when b, c;`. Use `when b, c then` instead.".to_string(),
                b" then".to_vec()
            )]
        );
    }

    #[test]
    fn first_semicolon_after_spaces() {
        let o = offenses("case a\nwhen b ;; c\nend\n");
        assert_eq!(o.len(), 1);
        assert_eq!((o[0].0, o[0].1), (14, 15));
    }

    #[test]
    fn accepts_then_multiline_and_empty() {
        assert!(offenses("case a\nwhen b then c; d\nend\n").is_empty());
        assert!(offenses("case a\nwhen b; then c\nend\n").is_empty());
        assert!(offenses("case a\nwhen b\n  c; d\nend\n").is_empty());
        assert!(offenses("case a\nwhen b;\nend\n").is_empty());
        assert!(offenses("case a\nwhen b; foo do\nend\nend\n").is_empty());
    }

    #[test]
    fn heredoc_body_is_single_line() {
        let o = offenses("case a\nwhen b; <<~X\n  hi\nX\nend\n");
        assert_eq!(o.len(), 1);
    }
}
