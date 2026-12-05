//! `Style/TrailingCommaInHashLiteral`, matched on Prism's AST.
//!
//! Upstream's `on_hash` runs the `TrailingComma` mixin's `check_literal` on
//! every Parser `hash` with braces: in Prism terms every `HashNode` (a
//! braceless hash is a `KeywordHashNode` and has no `loc.end`; hash patterns
//! are not `hash` nodes). The part of the mixin a hash literal reaches is
//! ported here (a hash is never `call_type?`, so `elements` are the hash's
//! children and `method_name_and_arguments_on_same_line?` is false).

use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::source::LineIndex;
use ruby_prism::{HashNode, Node, Visit};

pub const COP_NAME: &str = "Style/TrailingCommaInHashLiteral";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TrailingCommaInHashLiteral),
    notes: "0 diffs: spec corpus (g01-g04), 10 corpus variants, -a/-A (corpus + spec mini corpus); fixtures for all four EnforcedStyleForMultiline values at TargetRubyVersion 2.6 and 3.4 (offenses and -a/-A), invalid/unsupported/non-string style errors, Include/Exclude, heredoc items (call chains, args, block-pass, csend, nested hashes, xstr/dstr), comments/=begin, directives, kwsplat, shorthand pairs, hash patterns, CRLF, ISO-8859-1, UTF-8, no final newline, tabs, line continuation",
};

pub struct TrailingCommaInHashLiteral;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Style {
    NoComma,
    Comma,
    ConsistentComma,
    DiffComma,
}

impl Style {
    fn name(self) -> &'static str {
        match self {
            Style::NoComma => "no_comma",
            Style::Comma => "comma",
            Style::ConsistentComma => "consistent_comma",
            Style::DiffComma => "diff_comma",
        }
    }

    /// `extra_avoid_comma_info`.
    fn extra_avoid_comma_info(self) -> &'static str {
        match self {
            Style::Comma => ", unless each item is on its own line",
            Style::ConsistentComma => ", unless items are split onto multiple lines",
            Style::DiffComma => ", unless that item immediately precedes a newline",
            Style::NoComma => "",
        }
    }
}

struct Configured {
    style: Style,
}

impl super::NativeCop for TrailingCommaInHashLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.str("EnforcedStyleForMultiline") {
            Some("no_comma") => Style::NoComma,
            Some("comma") => Style::Comma,
            Some("consistent_comma") => Style::ConsistentComma,
            Some("diff_comma") => Style::DiffComma,
            _ => {
                return Err(format!(
                    "unsupported EnforcedStyleForMultiline {:?}",
                    cop_config
                        .get("EnforcedStyleForMultiline")
                        .map(|v| v.to_s())
                ));
            }
        };
        // `ConfigurableEnforcedStyle#style` raises unless the style is one of
        // `SupportedStylesForMultiline`; the bridge reproduces that.
        if !cop_config
            .strings("SupportedStylesForMultiline")
            .iter()
            .any(|s| s == style.name())
        {
            return Err(format!(
                "EnforcedStyleForMultiline {} not supported",
                style.name()
            ));
        }
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments: Vec<usize> = file
            .parse
            .comments()
            .map(|c| c.location().start() as usize)
            .collect();
        check(
            &file.source.raw,
            file.source.line_index(),
            &comments,
            &file.parse.node(),
            self.style,
        )
    }
}

/// The offenses for `root`; `comments` are the comments' start offsets.
pub fn check(
    src: &[u8],
    lines: &LineIndex,
    comments: &[usize],
    root: &Node<'_>,
    style: Style,
) -> Vec<Offense> {
    let mut v = Checker {
        src,
        lines,
        comments,
        style,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    lines: &'a LineIndex,
    comments: &'a [usize],
    style: Style,
    offenses: Vec<Offense>,
}

fn span(node: &Node<'_>) -> (usize, usize) {
    let loc = node.location();
    (loc.start() as usize, loc.end() as usize)
}

/// Ruby's `\s`.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r')
}

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        self.lines.line_of(byte)
    }

    /// `check_literal(node, 'item of %<article>s hash')`.
    fn on_hash(&mut self, node: &HashNode<'_>) {
        let items: Vec<Node<'_>> = node.elements().iter().collect();
        let Some(last) = items.last() else {
            return;
        };
        let (hash_begin, hash_end) = span(&node.as_node());
        let closing = node.closing_loc();
        let (close_begin, close_end) = (closing.start() as usize, closing.end() as usize);
        let after_begin = span(last).1;

        // `comma_offset`.
        let after = &self.src[after_begin..close_begin];
        let heredoc = items.iter().any(heredoc);
        let ws = after
            .iter()
            .take_while(|&&b| is_space(b) && !(heredoc && b == b'\n'))
            .count();
        let comma = (after.get(ws) == Some(&b',')).then_some(after_begin + ws);

        // `should_have_comma?`.
        let multiline = self.line(hash_begin) != self.line(hash_end)
            && !(items.len() == 1 && !self.begins_its_line(close_begin));
        let should_have_comma = multiline
            && match self.style {
                Style::NoComma => false,
                Style::Comma => {
                    let mut ranges: Vec<(usize, usize)> = items.iter().map(span).collect();
                    ranges.push((close_begin, close_end));
                    ranges
                        .windows(2)
                        .all(|w| self.line(w[0].1) != self.line(w[1].0))
                }
                Style::ConsistentComma => true,
                Style::DiffComma => last_item_precedes_newline(&self.src[after_begin..hash_end]),
            };

        match comma {
            Some(pos) if !self.inside_comment(after_begin, pos) => {
                if !should_have_comma {
                    self.avoid_comma(pos);
                }
            }
            _ if should_have_comma => self.put_comma(last),
            _ => {}
        }
    }

    /// `Util.begins_its_line?`: only whitespace before `pos` on its line.
    fn begins_its_line(&self, pos: usize) -> bool {
        let start = self.lines.line_start(self.line(pos));
        self.src[start..pos].iter().all(|&b| is_space(b))
    }

    /// `inside_comment?`: the comment on the line where the range after the
    /// last item starts begins before the comma.
    fn inside_comment(&self, range_begin: usize, comma: usize) -> bool {
        let line = self.line(range_begin);
        self.comments
            .iter()
            .find(|&&c| self.line(c) == line)
            .is_some_and(|&c| c < comma)
    }

    fn add(&mut self, begin: usize, end: usize, message: String, corrector: Corrector) {
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let edits = corrector
            .as_replacements()
            .into_iter()
            .map(|(begin, end, replacement)| Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            })
            .collect();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits,
            corrector: Some(corrector),
            ..Default::default()
        });
    }

    /// `avoid_comma`: `PunctuationCorrector.swap_comma` removes the comma.
    fn avoid_comma(&mut self, pos: usize) {
        let message = format!(
            "Avoid comma after the last item of a hash{}.",
            self.style.extra_avoid_comma_info()
        );
        let mut c = Corrector::new(self.src.len());
        let _ = c.remove(pos, pos + 1);
        self.add(pos, pos + 1, message, c);
    }

    /// `put_comma`: the offense is the last line of the item (from its first
    /// non-space character), the comma goes after the whole item.
    fn put_comma(&mut self, last: &Node<'_>) {
        let (begin, end) = span(last);
        let expr = &self.src[begin..end];
        let ix = expr.iter().rposition(|&b| b == b'\n').unwrap_or(0);
        let ix = ix + expr[ix..].iter().position(|&b| !is_space(b)).unwrap_or(0);
        let mut c = Corrector::new(self.src.len());
        let _ = c.insert_after(begin, end, b",".to_vec());
        self.add(
            begin + ix,
            end,
            "Put a comma after the last item of a multiline hash.".to_string(),
            c,
        );
    }
}

/// `last_item_precedes_newline?`: `/,?\s*(#.*)?\n/` at the start of the
/// source from the last item's end to the hash's end.
fn last_item_precedes_newline(after: &[u8]) -> bool {
    let rest = after.strip_prefix(b",").unwrap_or(after);
    let ws = rest.iter().take_while(|&&b| is_space(b)).count();
    if rest[..ws].contains(&b'\n') {
        return true;
    }
    let rest = &rest[ws..];
    rest.first() == Some(&b'#') && rest.contains(&b'\n')
}

/// `TrailingComma#heredoc?` on the Parser node `node` stands for.
fn heredoc(node: &Node<'_>) -> bool {
    let opening = match node {
        Node::StringNode { .. } => node.as_string_node().unwrap().opening_loc(),
        Node::InterpolatedStringNode { .. } => {
            node.as_interpolated_string_node().unwrap().opening_loc()
        }
        Node::XStringNode { .. } => Some(node.as_x_string_node().unwrap().opening_loc()),
        Node::InterpolatedXStringNode { .. } => {
            Some(node.as_interpolated_x_string_node().unwrap().opening_loc())
        }
        Node::CallNode { .. } => return heredoc_send(&node.as_call_node().unwrap()),
        Node::AssocNode { .. } => return heredoc(&node.as_assoc_node().unwrap().value()),
        Node::HashNode { .. } => {
            return node
                .as_hash_node()
                .unwrap()
                .elements()
                .iter()
                .last()
                .is_some_and(|e| heredoc(&e));
        }
        Node::KeywordHashNode { .. } => {
            return node
                .as_keyword_hash_node()
                .unwrap()
                .elements()
                .iter()
                .last()
                .is_some_and(|e| heredoc(&e));
        }
        _ => return false,
    };
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

/// `heredoc_send?`: a Parser `send` (a call without `&.` or a literal
/// block) with no arguments looks at its receiver, otherwise at its last
/// argument (a `block_pass` when there is one).
fn heredoc_send(call: &ruby_prism::CallNode<'_>) -> bool {
    if call.is_safe_navigation() {
        return false; // `csend`
    }
    let block_arg = match call.block() {
        Some(b) if b.as_block_argument_node().is_some() => true,
        Some(_) => return false, // `block`
        None => false,
    };
    if block_arg {
        return false; // the last child is a `block_pass`
    }
    match call.arguments().and_then(|a| a.arguments().iter().last()) {
        Some(last) => heredoc(&last),
        None => call.receiver().is_some_and(|r| heredoc(&r)),
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        self.on_hash(node);
        ruby_prism::visit_hash_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let comments: Vec<usize> = result
            .comments()
            .map(|c| c.location().start() as usize)
            .collect();
        let lines = LineIndex::new(src.as_bytes());
        check(src.as_bytes(), &lines, &comments, &result.node(), style)
            .into_iter()
            .map(|o| {
                let fixed =
                    String::from_utf8(o.corrector.unwrap().rewrite(src.as_bytes())).unwrap();
                (src[o.begin..o.end].to_string(), o.message, fixed)
            })
            .collect()
    }

    #[test]
    fn no_comma() {
        let r = run("x = { a: 1, b: 2, }", Style::NoComma);
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].0, ",");
        assert_eq!(r[0].1, "Avoid comma after the last item of a hash.");
        assert_eq!(r[0].2, "x = { a: 1, b: 2 }");
        assert!(run("x = {}", Style::NoComma).is_empty());
        assert!(run("foo(a: 1,)", Style::NoComma).is_empty());
        let r = run("x = {\n  a: 1,\n  b: 2,\n}\n", Style::NoComma);
        assert_eq!(r[0].0, ",");
    }

    #[test]
    fn comma() {
        let r = run("x = {\n  a: 1,\n  b: 2\n}\n", Style::Comma);
        assert_eq!(r[0].0, "b: 2");
        assert_eq!(
            r[0].1,
            "Put a comma after the last item of a multiline hash."
        );
        assert_eq!(r[0].2, "x = {\n  a: 1,\n  b: 2,\n}\n");
        assert!(run("x = { a: 1,\n  b: 2 }\n", Style::Comma).is_empty());
        let r = run("x = { a: 1,\n  b: 2, }\n", Style::Comma);
        assert_eq!(
            r[0].1,
            "Avoid comma after the last item of a hash, unless each item is on its own line."
        );
        // A single item whose closing brace does not begin its line.
        assert!(run("x = { a: {\n  b: 1 } }\n", Style::Comma).is_empty());
    }

    #[test]
    fn consistent_and_diff_comma() {
        let r = run("x = { a: 1,\n  b: 2 }\n", Style::ConsistentComma);
        assert_eq!(r[0].0, "b: 2");
        assert!(run("x = { a: 1,\n  b: 2 }\n", Style::DiffComma).is_empty());
        let r = run("x = { a: 1,\n  b: 2, }\n", Style::DiffComma);
        assert_eq!(r[0].0, ",");
        assert!(run("x = { a: 1,\n  b: 2, # c\n}\n", Style::DiffComma).is_empty());
        let r = run("x = {\n  a: 1,\n  b: 2 # c\n}\n", Style::DiffComma);
        assert_eq!(r[0].2, "x = {\n  a: 1,\n  b: 2, # c\n}\n");
    }

    #[test]
    fn heredocs() {
        let src = "x = {\n  a: <<~X.strip,\n    body\n  X\n}\n";
        assert!(run(src, Style::Comma).is_empty());
        assert_eq!(run(src, Style::NoComma)[0].0, ",");
        let src = "x = {\n  a: <<~X\n    body\n  X\n}\n";
        assert_eq!(run(src, Style::Comma)[0].0, "a: <<~X");
        let src = "x = {\n  a: 1 ,\n}\n";
        assert_eq!(run(src, Style::NoComma)[0].0, ",");
    }

    #[test]
    fn multiline_item_range() {
        let r = run("x = {\n  a: 1,\n  b: foo(\n    1\n  )\n}\n", Style::Comma);
        assert_eq!(r[0].0, ")");
        assert_eq!(r[0].2, "x = {\n  a: 1,\n  b: foo(\n    1\n  ),\n}\n");
    }
}
