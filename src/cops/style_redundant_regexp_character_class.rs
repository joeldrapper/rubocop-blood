//! `Style/RedundantRegexpCharacterClass`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) walks `node.parsed_tree.each_expression` for
//! non-negated `:set` expressions with one element that is not a set
//! (ranges and intersections are sets too), a POSIX class or a multi-
//! codepoint `\u{...}` list, and flags the set's `loc.body` unless the
//! element is whitespace in an `x` regexp, `\b`, `\1`..`\9` or one of
//! `.*+?{}()|$`. The correction replaces the body with its source minus its
//! first and last characters (`[#]` becomes `\#`).
//!
//! Parser-vs-Prism mapping: the regexp's parsed text and the buffer
//! positions come from [`regexp_source`] (shared with
//! `Style/RedundantRegexpEscape`), so its offset quirks (`#@var` parts,
//! dropped `\`-newline lines, the lexer's codepoint-list shift) carry over:
//! `loc.body` is `loc.begin.end_pos + set.ts` for the set's
//! `full_length` characters, minus its quantifier's text, and its source
//! (message and replacement) is whatever the buffer holds there.

use super::nodes::Kind;
use super::style_redundant_regexp_escape::{regexp_source, regexp_tree};
use crate::offense::{Edit, Offense, Severity};

pub const COP_NAME: &str = "Style/RedundantRegexpCharacterClass";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantRegexpCharacterClass),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: copdiff spec corpus + 5 repos src/default (88 offenses), \
            difftest 5 repos src/default, rubocop spec suite (102), -a/-A on the repos and the mini corpus; \
            edge dirs at Ruby 2.7 and 3.4 (single-char classes incl. `[\\\\]`, `[.]`, `[#]` before \
            `{`/`$`/`@`, `[ ]` with/without x and `(?x)`, interpolation incl. `#@var`/`#$var` offset \
            quirk, `%r` delimiters, multiline/`\\`-newline, POSIX, `\\p{}`, `\\h`, `\\R`, \
            octal/hex/unicode escapes and `\\u{..}` lists, multibyte, quantifiers, CRLF, ISO-8859-1, \
            Shift_JIS, binary incl. the invalid-UTF-8 ArgumentError cop error); reuses \
            style_redundant_regexp_escape::regexp_tree (regexp_parser 2.13.4) and its offset quirks.",
};

pub struct RedundantRegexpCharacterClass;

impl super::NativeCop for RedundantRegexpCharacterClass {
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
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }
}

struct Configured {
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let buf = regexp_source::Buffer::new(file.source);
        let mut v = Walker {
            buf: &buf,
            file,
            offenses: vec![],
            seen: std::collections::HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::RegularExpressionNode,
            Kind::MatchLastLineNode,
            Kind::InterpolatedRegularExpressionNode,
            Kind::InterpolatedMatchLastLineNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_regular_expression_node() {
                v.visit_regular_expression_node(&n);
            } else if let Some(n) = node.as_match_last_line_node() {
                v.visit_match_last_line_node(&n);
            } else if let Some(n) = node.as_interpolated_regular_expression_node() {
                v.visit_interpolated_regular_expression_node(&n);
            } else if let Some(n) = node.as_interpolated_match_last_line_node() {
                v.visit_interpolated_match_last_line_node(&n);
            }
        }
        for o in &mut v.offenses {
            o.correction_safe = self.safe;
        }
        v.offenses
    }
}

struct Walker<'b, 's> {
    buf: &'b regexp_source::Buffer<'s>,
    file: &'b super::FileContext<'s>,
    offenses: Vec<Offense>,
    seen: std::collections::HashSet<(usize, usize)>,
}

impl Walker<'_, '_> {
    /// `on_regexp` for the regexp node starting at the raw offset `at`.
    fn check(&mut self, re: &regexp_source::Regexp, at: usize) {
        let Some(tree) = re.parse() else {
            return;
        };
        let extended = re.flags.contains(&b'x');
        for id in tree.each_expression() {
            let set = &tree.exprs[id];
            if !set.kind.set_type() || set.children.len() != 1 || set.negative {
                continue;
            }
            let elem_id = set.children[0];
            let elem = &tree.exprs[elem_id];
            if elem.kind.set_type() || matches!(elem.kind, regexp_tree::Kind::PosixClass { .. }) {
                continue;
            }
            let text = tree.text(&re.text, elem_id);
            if multiple_codepoints(elem.kind, text) {
                continue;
            }
            if std::str::from_utf8(text).is_err() {
                // `match?` on the (UTF-8) element raises, which ends this
                // `on_regexp` call.
                let src = self.file.source;
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(super::util::line0(src, at) as u64 + 1),
                    column: Some(super::util::column(src, at) as u64),
                    class: "ArgumentError".into(),
                    message: "invalid byte sequence in UTF-8".into(),
                });
                return;
            }
            if !redundant(extended, text) {
                continue;
            }
            self.flag(re, &tree, id);
        }
    }

    /// Flags the set's `loc.body`.
    fn flag(&mut self, re: &regexp_source::Regexp, tree: &regexp_tree::Tree, id: usize) {
        let set = &tree.exprs[id];
        let chars = regexp_tree::char_count;
        // `full_length` (`to_s(:original)`, the source through the
        // quantifier) minus the quantifier's text.
        let len = match &set.quantifier {
            Some(q) => chars(&re.text[set.start..q.end]) - chars(q.text.as_bytes()),
            None => chars(&re.text[set.start..set.end]),
        };
        let buf = self.buf;
        let b = re.pos(buf, set.ts);
        let e = buf.advance(b, len);
        if e > buf.text.len() || len < 1 {
            return;
        }
        // `source[1..-2]`: drop the first and the last character.
        let inner_b = buf.advance(b, 1);
        let mut inner_e = b;
        while inner_e < e {
            let n = buf.advance(inner_e, 1);
            if n >= e {
                break;
            }
            inner_e = n;
        }
        let inner_e = inner_e.max(inner_b);
        let (rb, re_) = (buf.to_raw(b), buf.to_raw(e));
        if !self.seen.insert((rb, re_)) {
            return;
        }
        let source = &buf.text[b..e];
        let hash = source == b"[#]";
        // `without_character_class`: Parser's buffer text (UTF-8, LF line
        // ends), which is also what upstream's corrector inserts.
        let text = if hash {
            b"\\#".to_vec()
        } else {
            buf.text[inner_b..inner_e].to_vec()
        };
        let message = format!(
            "Redundant single-element character class, `{}` can be replaced with `{}`.",
            String::from_utf8_lossy(source),
            String::from_utf8_lossy(&text),
        );
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: rb,
            end: re_,
            correctable: true,
            edits: vec![Edit {
                begin: rb,
                end: re_,
                replacement: text,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// `multiple_codepoints?`: a `\u{...}` list of two or more codepoints.
fn multiple_codepoints(kind: regexp_tree::Kind, text: &[u8]) -> bool {
    if kind != regexp_tree::Kind::Escape || !text.starts_with(b"\\u{") {
        return false;
    }
    // `text.scan(/\h+/).count`
    let mut runs = 0;
    let mut prev = false;
    for &c in text {
        let h = c.is_ascii_hexdigit();
        if h && !prev {
            runs += 1;
        }
        prev = h;
    }
    runs >= 2
}

/// `redundant_single_element_character_class?` on the element's text.
fn redundant(extended: bool, elem: &[u8]) -> bool {
    let whitespace = extended && elem.iter().any(|c| b" \t\n\x0b\x0c\r".contains(c));
    let backslash_b = elem == b"\\b";
    let backref = elem.len() == 2 && elem[0] == b'\\' && (b'1'..=b'9').contains(&elem[1]);
    let requires_escape = elem.len() == 1 && b".*+?{}()|$".contains(&elem[0]);
    !(whitespace || backslash_b || backref || requires_escape)
}

impl<'pr> Walker<'_, '_> {
    fn visit_regular_expression_node(&mut self, node: &ruby_prism::RegularExpressionNode<'pr>) {
        let re = regexp_source::Regexp::literal(
            self.buf,
            &node.opening_loc(),
            &node.content_loc(),
            &node.closing_loc(),
        );
        self.check(&re, node.location().start() as usize);
    }

    fn visit_match_last_line_node(&mut self, node: &ruby_prism::MatchLastLineNode<'pr>) {
        let re = regexp_source::Regexp::literal(
            self.buf,
            &node.opening_loc(),
            &node.content_loc(),
            &node.closing_loc(),
        );
        self.check(&re, node.location().start() as usize);
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        let re = regexp_source::Regexp::interpolated(
            self.buf,
            &node.opening_loc(),
            node.parts().iter(),
            &node.closing_loc(),
        );
        self.check(&re, node.location().start() as usize);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        let re = regexp_source::Regexp::interpolated(
            self.buf,
            &node.opening_loc(),
            node.parts().iter(),
            &node.closing_loc(),
        );
        self.check(&re, node.location().start() as usize);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn redundancy() {
        assert!(redundant(false, b"a"));
        assert!(redundant(false, b"\\s"));
        assert!(!redundant(false, b"."));
        assert!(!redundant(false, b"\\b"));
        assert!(!redundant(false, b"\\1"));
        assert!(redundant(false, b"\\0"));
        assert!(redundant(false, b" "));
        assert!(!redundant(true, b" "));
        assert!(multiple_codepoints(
            regexp_tree::Kind::Escape,
            b"\\u{61 62}"
        ));
        assert!(!multiple_codepoints(regexp_tree::Kind::Escape, b"\\u{61}"));
    }
}
