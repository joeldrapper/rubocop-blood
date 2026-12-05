//! `Style/CharacterLiteral`, matched on Prism's AST.
//!
//! Upstream (`StringHelp#on_str`) flags a Parser `str` whose `loc.begin` is
//! `?` and whose source is 2 or 3 characters long (`?x`, `?\n`; longer ones
//! like `?\C-\M-d` are accepted), unless it lies inside a regexp
//! (`on_regexp` ignores the node). In Prism such a literal is a
//! `StringNode` opening with `?`, and the regexps that can hold one are the
//! interpolated regexp and match-last-line nodes.
//!
//! The correction is plain source slicing, no `String#inspect`: `string =
//! node.source[1..]`, quoted with `"` when it is 2 characters or `'`,
//! with `'` otherwise. So it does not depend on the locale; the only
//! encoding concern is that `node.source` is the UTF-8 re-encoded text
//! (characters counted as such), or the raw bytes in a binary source.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    InterpolatedMatchLastLineNode, InterpolatedRegularExpressionNode, Node, StringNode, Visit,
};

pub const COP_NAME: &str = "Style/CharacterLiteral";

const MSG: &str = "Do not use the character literal - use string literal instead.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CharacterLiteral),
    notes: "Verified: 0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture",
};

pub struct CharacterLiteral;

struct Configured;

impl super::NativeCop for CharacterLiteral {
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

pub fn check(source: &SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        binary: source.encoding().is_binary(),
        regexp: 0,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    binary: bool,
    /// Depth of regexps we are in (their strings are ignored).
    regexp: u32,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_string(&mut self, node: &StringNode<'_>) {
        if self.regexp > 0 {
            return;
        }
        if node.opening_loc().is_none_or(|o| o.as_slice() != b"?") {
            return;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let size = self.source.line_index().char_len(begin, end);
        if !(2..=3).contains(&size) {
            return;
        }
        // `node.source[1..]`: `?` is a single ASCII byte.
        let string: Vec<u8> = if self.binary {
            self.source.raw[begin + 1..end].to_vec()
        } else {
            self.source.text(begin + 1, end).into_owned().into_bytes()
        };
        // `string` has `size - 1` characters: a special character like `\n`,
        // or `'`, needs double quotes; any other single one gets single.
        let q = if size == 3 || string == b"'" {
            b'"'
        } else {
            b'\''
        };
        let mut replacement = Vec::with_capacity(string.len() + 2);
        replacement.push(q);
        replacement.extend_from_slice(&string);
        replacement.push(q);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.on_string(node);
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.regexp += 1;
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
        self.regexp -= 1;
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.regexp += 1;
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
        self.regexp -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    /// (source of the offense, replacement) for each offense in `src`.
    fn run(src: &[u8]) -> Vec<(Vec<u8>, Option<Vec<u8>>)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.to_vec());
        let result = ruby_prism::parse(src);
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&file, &result.node());
        crate::offense::sort(&mut offs);
        offs.into_iter()
            .map(|o| {
                assert!(o.correctable);
                assert_eq!(o.message, MSG);
                (
                    src[o.begin..o.end].to_vec(),
                    o.edits.first().map(|e| e.replacement.clone()),
                )
            })
            .collect()
    }

    fn one(src: &str) -> Option<String> {
        let offs = run(src.as_bytes());
        assert!(offs.len() <= 1, "{src}");
        offs.into_iter()
            .next()
            .map(|(_, r)| String::from_utf8(r.unwrap()).unwrap())
    }

    #[test]
    fn corrections() {
        assert_eq!(one("x = ?a").as_deref(), Some("'a'"));
        assert_eq!(one("x = ?\\n").as_deref(), Some("\"\\n\""));
        assert_eq!(one("x = ?'").as_deref(), Some("\"'\""));
        assert_eq!(one("x = ?\"").as_deref(), Some("'\"'"));
        assert_eq!(one("x = ?\\\\").as_deref(), Some("\"\\\\\""));
        assert_eq!(one("x = ?\\'").as_deref(), Some("\"\\'\""));
        assert_eq!(one("x = ?é").as_deref(), Some("'é'"));
        assert_eq!(one("x = ?😀").as_deref(), Some("'😀'"));
        assert_eq!(one("x = ?\\é").as_deref(), Some("\"\\é\""));
        assert_eq!(one("x = ?#").as_deref(), Some("'#'"));
    }

    #[test]
    fn accepts_long_escapes_and_strings() {
        for src in [
            "x = ?\\C-a",
            "x = ?\\M-a",
            "x = ?\\C-\\M-d",
            "x = ?\\x41",
            "x = ?\\u00e9",
            "x = ?\\u{41}",
            "x = ?\\101",
            "x = 'a'",
            "x = \"a\"",
            "x = %q(a)",
        ] {
            assert_eq!(one(src), None, "{src}");
        }
    }

    #[test]
    fn contexts() {
        assert_eq!(one("x = \"#{?b}\"").as_deref(), Some("'b'"));
        assert_eq!(one("x = :\"#{?b}\"").as_deref(), Some("'b'"));
        assert_eq!(one("x = `#{?b}`").as_deref(), Some("'b'"));
        assert_eq!(one("x = %W[#{?b}]").as_deref(), Some("'b'"));
        assert_eq!(one("p ?d \"e\"").as_deref(), Some("'d'"));
        assert_eq!(one("x = <<~A\n  #{?k}\nA\n").as_deref(), Some("'k'"));
        assert_eq!(one("x = /#{?c}/"), None);
        assert_eq!(one("if /#{?c}/; end"), None);
        assert_eq!(one("x = /a/; ?b").as_deref(), Some("'b'"));
    }

    #[test]
    fn encodings() {
        // ISO-8859-1: one character, re-encoded to UTF-8.
        let offs = run(b"# encoding: iso-8859-1\nx = ?\xe9\n");
        assert_eq!(
            offs,
            vec![(b"?\xe9".to_vec(), Some("'é'".as_bytes().to_vec()))]
        );
        // Binary: characters are bytes, kept as is.
        let offs = run(b"# encoding: binary\nx = ?\xe9\ny = ?\\\\\n");
        assert_eq!(
            offs,
            vec![
                (b"?\xe9".to_vec(), Some(b"'\xe9'".to_vec())),
                (b"?\\\\".to_vec(), Some(b"\"\\\\\"".to_vec())),
            ]
        );
    }
}
