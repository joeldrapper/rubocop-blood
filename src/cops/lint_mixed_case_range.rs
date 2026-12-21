//! `Lint/MixedCaseRange`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks:
//!
//! * `on_irange`/`on_erange`: when both bounds are present `str` nodes whose
//!   values are one character long (`String#length`) and fall in different
//!   `RANGES` (`'a'..'z'`, `'A'..'Z'`, or neither), it flags the whole range,
//!   with no correction. `range_for` is `Range#include?` on a one-byte ASCII
//!   string range, so only a value that is exactly one byte `a`-`z`/`A`-`Z`
//!   is in a range; anything else (`'_'`, `'é'`, `'0'`) is in neither, so
//!   `'_'..'a'` and `'0'..'Z'` are flagged too (upstream quirk).
//! * `on_regexp`: walks `node.parsed_tree` (regexp_parser on the regexp
//!   with interpolations blanked, see `Ext::RegexpNode`). For every
//!   `CharacterSet` (`type == :set && token == :character`), each child of
//!   type `:set` (a range, a nested set or an intersection) gives the pair
//!   of its first two expressions; when both are `:literal` and
//!   `unsafe_range?` holds on their texts, the source range from the first's
//!   start to the second's end is built (`loc.begin.end_pos + ts`, in
//!   characters). The offense is added only when `regexp_range` on that
//!   range's *buffer source* (split on `-`) finds both halves in `RANGES`;
//!   the correction replaces it with `A-Za-z`-style text.
//!
//! Parser-vs-Prism mapping:
//!
//! * `irange`/`erange` = RangeNode. Ranges Parser turns into
//!   `iflipflop`/`eflipflop` in conditions are Prism's FlipFlopNode, which
//!   is not visited.
//! * `str` bound = StringNode (`'a'`, `"a"`, `?a`, `%q(a)`); its `value` is
//!   Parser's, which `gem_declaration::utf8_value` rebuilds from Prism's
//!   `unescaped`: Parser transcodes a non-UTF-8 source (Shift_JIS, EUC-JP,
//!   Latin-1, ...) to UTF-8 before lexing, so `'あ'` is one UTF-8 character
//!   while the bytes an escape spells (`"\x82\xA0"`) stay as they are. Its
//!   length counts bytes in a binary file (unless a `\u` escape made the
//!   value UTF-8, Prism's forced-UTF-8 flag, which only the Parser gem
//!   honours: under `parser_prism`, the default from Ruby 3.3, the value
//!   stays binary), UTF-8 characters otherwise,
//!   also where Prism flags it forced-binary (an invalid byte is
//!   one character, as Ruby counts a broken string). Parenthesized bounds
//!   (`begin`), `dstr` and `__FILE__` never make a one-letter value.
//! * `regexp` = RegularExpressionNode, InterpolatedRegularExpressionNode and
//!   the MatchLastLine forms; the text regexp_parser sees, the tree and the
//!   offsets come from the shared emulation in
//!   `style_redundant_regexp_escape` (`regexp_source`, `regexp_tree`),
//!   including Parser's `#@var` offset quirk: the range is cut from the
//!   buffer at the shifted offsets, so `regexp_range` reads whatever text
//!   lies there, as upstream does.
//! * Offenses at an already reported range are dropped
//!   (`current_offense_locations`).

use super::bundler_gem_comment::gem_declaration::utf8_value;
use super::style_redundant_regexp_escape::{regexp_source, regexp_tree};
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::Node;

pub const COP_NAME: &str = "Lint/MixedCaseRange";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MixedCaseRange),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (14), 5 repos src/default (24), rubocop spec \
            suite -A, edge set at TargetRubyVersion 2.7/3.4 (POSIX classes, \\p{}, escaped bounds, \
            nested sets, && intersections, #{}/#@var interpolation quirks, /x /i /e /s /n flags, \
            unicode, CRLF, binary, Shift_JIS/EUC-JP/Windows-31J/ISO-8859-1/5/15 sources, string \
            ranges with non-letters, flip-flops, patterns); uses the shared regexp_tree emulation",
};

const MSG: &str = "Ranges from upper to lower case ASCII letters may include unintended \
                   characters. Instead of `A-z` (which also includes several symbols) \
                   specify each range individually: `A-Za-z` and individually specify any symbols.";

pub struct MixedCaseRange;

struct Cfg;

impl super::NativeCop for MixedCaseRange {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let buf = regexp_source::Buffer::new(file.source);
        let mut w = Walker {
            buf: &buf,
            source: file.source,
            binary: file.source.encoding().is_binary(),
            whitequark: file.config.parser_engine() == "parser_whitequark",
            offenses: vec![],
            seen: std::collections::HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::RangeNode,
            super::nodes::Kind::RegularExpressionNode,
            super::nodes::Kind::MatchLastLineNode,
            super::nodes::Kind::InterpolatedRegularExpressionNode,
            super::nodes::Kind::InterpolatedMatchLastLineNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker<'b, 's> {
    buf: &'b regexp_source::Buffer<'s>,
    source: &'s crate::source::SourceFile,
    binary: bool,
    /// `ParserEngine` is the Parser gem (Prism's translation otherwise).
    whitequark: bool,
    offenses: Vec<Offense>,
    seen: std::collections::HashSet<(usize, usize)>,
}

/// Which of `RANGES` (`'a'..'z'`, `'A'..'Z'`) includes `s`: 0, 1, or `None`.
fn range_for(s: &[u8]) -> Option<u8> {
    match s {
        [c] if c.is_ascii_lowercase() => Some(0),
        [c] if c.is_ascii_uppercase() => Some(1),
        _ => None,
    }
}

/// `regexp_range(source)`: the replacement text, if both halves of
/// `source.split('-')` are in `RANGES`.
fn regexp_range(source: &[u8]) -> Option<Vec<u8>> {
    // `String#split('-')` drops trailing empty fields.
    let mut parts: Vec<&[u8]> = source.split(|&b| b == b'-').collect();
    while parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    let open = *parts.first()?;
    let close = *parts.get(1)?;
    let open_range = range_for(open)?;
    let close_range = range_for(close)?;
    let join = |a: &[u8], b: &[u8], out: &mut Vec<u8>| {
        out.extend_from_slice(a);
        if a != b {
            out.push(b'-');
            out.extend_from_slice(b);
        }
    };
    let mut out = vec![];
    join(open, &[bounds(open_range).1], &mut out);
    join(&[bounds(close_range).0], close, &mut out);
    Some(out)
}

/// `range.begin`/`range.end` of the `RANGES` entry `r`.
fn bounds(r: u8) -> (u8, u8) {
    if r == 0 { (b'a', b'z') } else { (b'A', b'Z') }
}

impl Walker<'_, '_> {
    /// A `str`'s `value` as Parser has it (UTF-8 even in a non-UTF-8
    /// source), with its `String#length`.
    fn str_value(&self, node: &ruby_prism::StringNode<'_>) -> (Vec<u8>, usize) {
        let v = utf8_value(self.source, node);
        // Only a binary source gives `ASCII-8BIT` values; there the Parser
        // gem (not Prism's translation) makes a `\u` escape's value UTF-8.
        // Elsewhere the value is UTF-8 even when an escape spells a byte
        // (Prism's forced-binary flag).
        let len = if self.binary && !(self.whitequark && node.is_forced_utf8_encoding()) {
            v.len()
        } else {
            regexp_tree::char_count(&v)
        };
        (v, len)
    }

    /// `unsafe_range?` on two strings.
    fn unsafe_range(a: &[u8], a_len: usize, b: &[u8], b_len: usize) -> bool {
        if a_len != 1 || b_len != 1 {
            return false;
        }
        range_for(a) != range_for(b)
    }

    fn check_range(&mut self, node: &ruby_prism::RangeNode<'_>) {
        let (Some(l), Some(r)) = (node.left(), node.right()) else {
            return;
        };
        let (Some(l), Some(r)) = (l.as_string_node(), r.as_string_node()) else {
            return;
        };
        let ((lv, ll), (rv, rl)) = (self.str_value(&l), self.str_value(&r));
        if !Self::unsafe_range(&lv, ll, &rv, rl) {
            return;
        }
        let loc = node.location();
        self.add(loc.start() as usize, loc.end() as usize, None);
    }

    fn check_regexp(&mut self, re: &regexp_source::Regexp) {
        let Some(tree) = re.parse() else {
            return;
        };
        let lit = |id: Option<&usize>| -> Option<usize> {
            id.copied()
                .filter(|&i| tree.exprs[i].kind == regexp_tree::Kind::Literal)
        };
        for id in tree.each_expression() {
            if tree.exprs[id].kind != regexp_tree::Kind::Set {
                continue;
            }
            for &child in &tree.exprs[id].children {
                let e = &tree.exprs[child];
                if !e.kind.set_type() {
                    continue;
                }
                let (Some(s), Some(t)) = (lit(e.children.first()), lit(e.children.get(1))) else {
                    continue;
                };
                let (st, tt) = (tree.text(&re.text, s), tree.text(&re.text, t));
                let len = |x: &[u8]| {
                    if self.binary {
                        x.len()
                    } else {
                        regexp_tree::char_count(x)
                    }
                };
                if !Self::unsafe_range(st, len(st), tt, len(tt)) {
                    continue;
                }
                // `range_between(start.expression.begin_pos, end.expression.end_pos)`
                let b = re.pos(self.buf, tree.exprs[s].ts);
                let e_idx = tree.exprs[t].ts + len(tt);
                let e = re.pos(self.buf, e_idx);
                if b > self.buf.text.len() || e > self.buf.text.len() || e < b {
                    continue;
                }
                let Some(replacement) = regexp_range(&self.buf.text[b..e]) else {
                    continue;
                };
                let (rb, re_) = (self.buf.to_raw(b), self.buf.to_raw(e));
                self.add(
                    rb,
                    re_,
                    Some(vec![Edit {
                        begin: rb,
                        end: re_,
                        replacement,
                        replacement_json: None,
                    }]),
                );
            }
        }
    }

    fn add(&mut self, begin: usize, end: usize, edits: Option<Vec<Edit>>) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            edits,
        ));
    }
}

impl Walker<'_, '_> {
    /// The old walk's callbacks, each at its node in walk order.
    fn on_node(&mut self, node: &Node<'_>) {
        match node {
            Node::RangeNode { .. } => {
                let node = &node.as_range_node().unwrap();
                self.check_range(node);
            }
            Node::RegularExpressionNode { .. } => {
                let node = &node.as_regular_expression_node().unwrap();
                let re = regexp_source::Regexp::literal(
                    self.buf,
                    &node.opening_loc(),
                    &node.content_loc(),
                    &node.closing_loc(),
                );
                self.check_regexp(&re);
            }
            Node::MatchLastLineNode { .. } => {
                let node = &node.as_match_last_line_node().unwrap();
                let re = regexp_source::Regexp::literal(
                    self.buf,
                    &node.opening_loc(),
                    &node.content_loc(),
                    &node.closing_loc(),
                );
                self.check_regexp(&re);
            }
            Node::InterpolatedRegularExpressionNode { .. } => {
                let node = &node.as_interpolated_regular_expression_node().unwrap();
                let re = regexp_source::Regexp::interpolated(
                    self.buf,
                    &node.opening_loc(),
                    node.parts().iter(),
                    &node.closing_loc(),
                );
                self.check_regexp(&re);
            }
            Node::InterpolatedMatchLastLineNode { .. } => {
                let node = &node.as_interpolated_match_last_line_node().unwrap();
                let re = regexp_source::Regexp::interpolated(
                    self.buf,
                    &node.opening_loc(),
                    node.parts().iter(),
                    &node.closing_loc(),
                );
                self.check_regexp(&re);
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::regexp_range;

    #[test]
    fn replacement() {
        assert_eq!(regexp_range(b"A-z").unwrap(), b"A-Za-z");
        assert_eq!(regexp_range(b"Z-a").unwrap(), b"Za");
        assert_eq!(regexp_range(b"G-f").unwrap(), b"G-Za-f");
        assert!(regexp_range(b"_-a").is_none());
        assert!(regexp_range(b"A-").is_none());
        assert!(regexp_range(b"[A-").is_none());
    }
}
