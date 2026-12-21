//! `Style/MultilineIfModifier`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` for every Parser `if` node and
//! flags the `if`/`unless` modifier forms (no `end`; ternaries and `elsif`s
//! are excluded by their keyword) whose body spans several lines, unless the
//! node lies within one it already flagged (`part_of_ignored_node?`, a
//! position check). Parser-vs-Prism mapping:
//!
//! * A modifier is a Prism `IfNode` whose keyword is `if`, or an
//!   `UnlessNode`, without an `end` keyword. Prism also uses `IfNode` /
//!   `UnlessNode` for a pattern guard (`in pat if cond`), which Parser makes
//!   an `if_guard`: those are skipped. The body is the single statement, the
//!   condition the predicate; their ranges are Parser's.
//! * `body.multiline?` of a Parser `block` (a call or `super` with a literal
//!   block, a lambda literal) is `BlockNode#multiline?`: whether its `{`/`do`
//!   and `}`/`end` are on different lines, so `foo(\n1) { x } if c` is
//!   accepted (upstream quirk, reproduced).
//! * The correction rewrites the node as `keyword condition`, the body
//!   re-indented by `Alignment#indentation` (`IndentationWidth`, else
//!   `Layout/IndentationWidth: Width`, else 2), and `end`. Lines starting
//!   inside a string are kept as they are: a non-squiggly heredoc's body and
//!   terminator, and the lines after the first of a delimited literal
//!   (Parser `str`/`dstr`/`xstr` with `begin` and `end`: a Prism string or
//!   xstring with both an opening and a closing).
//! * Heredocs of the condition or body whose bodies start after the node's
//!   last line are moved with it: their whole lines are removed and
//!   re-inserted after the condition or the body. Parser's `heredoc_body`
//!   starts on the line of Prism's first part (or content), `heredoc_end`
//!   on the line where Prism's closing starts.
//! * The edits are the heredoc removals and the node's replacement, in
//!   source order (as `Corrector#as_replacements`).

use super::nodes::{Kind, NodeIndex};
use super::util::{column, line0, offense, whole_lines_removal};
use crate::config::value::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node, Visit};

pub const COP_NAME: &str = "Style/MultilineIfModifier";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineIfModifier),
    notes: "verified 0 diffs: spec corpus, 5 default repos, IndentationWidth 3 / Layout/IndentationWidth Width 0 and 4 on 3 repos, edge cases (CRLF, BOM, multibyte, tabs, heredocs, comments, &., numbered/it blocks, Ruby 2.7/3.4); -a/-A 0 diffs on spec+rails/mastodon/sinatra, Width 4 and edge variants; a non-integer or negative width goes to the bridge",
};

pub struct MultilineIfModifier;

struct Settings {
    width: usize,
}

/// A non-negative integer setting; `None` for unset/`nil`/`false` (Ruby's
/// `||` falls through). Anything else makes `' ' * width` raise or behave
/// differently, so the bridge handles it.
fn width_param(v: Option<&Value>) -> Result<Option<usize>, String> {
    match v {
        None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
        Some(Value::Int(i)) if *i >= 0 => Ok(Some(*i as usize)),
        Some(other) => Err(format!("unsupported IndentationWidth {}", other.to_s())),
    }
}

impl super::NativeCop for MultilineIfModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['IndentationWidth'] ||
        //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let width = match width_param(cop_config.get("IndentationWidth"))? {
            Some(w) => w,
            None => {
                let iw = config.for_cop("Layout/IndentationWidth");
                width_param(iw.and_then(|c| c.get("Width")))?.unwrap_or(2)
            }
        };
        Ok(Box::new(Settings { width }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self.width)
    }
}

fn check(src: &crate::source::SourceFile, nodes: &NodeIndex<'_>, width: usize) -> Vec<Offense> {
    let mut w = Walker {
        src,
        width,
        ignored: vec![],
        out: vec![],
    };
    // An `in` guard (`in pat if cond`) is not an `if`; the walk visits its
    // pattern before its condition, so when both hold an `if`/`unless`
    // that is not preorder, and the cop walks the tree itself.
    let guard = |id| {
        matches!(nodes.kind(id), Kind::IfNode | Kind::UnlessNode)
            && nodes
                .parent(id)
                .is_some_and(|p| nodes.kind(p) == Kind::InNode && p + 1 == id)
    };
    let ids = nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]);
    let reordered = ids.iter().any(|&id| {
        guard(id)
            && nodes
                .subtree(id)
                .skip(1)
                .any(|d| matches!(nodes.kind(d), Kind::IfNode | Kind::UnlessNode))
    });
    if reordered {
        w.visit(nodes.node(nodes.root()));
        return w.out;
    }
    for id in ids {
        if guard(id) {
            continue;
        }
        let node = nodes.node(id);
        if let Some(n) = node.as_if_node() {
            w.on_if_node(&n);
        } else if let Some(n) = node.as_unless_node() {
            w.on_unless_node(&n);
        }
    }
    w.out
}

struct Walker<'a> {
    src: &'a crate::source::SourceFile,
    width: usize,
    /// Ranges of the nodes flagged so far (`ignore_node`).
    ignored: Vec<(usize, usize)>,
    out: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl Walker<'_> {
    fn on_if(
        &mut self,
        keyword: &str,
        node: (usize, usize),
        predicate: &Node<'_>,
        body: &Node<'_>,
    ) {
        let (nb, ne) = node;
        if self.ignored.iter().any(|&(b, e)| b <= nb && e >= ne) {
            return;
        }
        let (bb, be) = match block_delimiters(body) {
            Some((open, close)) => (open.start() as usize, close.start() as usize),
            None => range(&body.location()),
        };
        if line0(self.src, bb) == line0(self.src, be) {
            return;
        }
        let edits = self.autocorrect(keyword, node, predicate, body);
        self.out.push(offense(
            COP_NAME,
            Severity::Convention,
            format!(
                "Favor a normal {keyword}-statement over a modifier clause in a multiline statement."
            ),
            nb,
            ne,
            Some(edits),
        ));
        self.ignored.push(node);
    }

    fn autocorrect(
        &self,
        keyword: &str,
        node: (usize, usize),
        predicate: &Node<'_>,
        body: &Node<'_>,
    ) -> Vec<Edit> {
        let mut edits = vec![];
        let mut heredoc_after = |part: &Node<'_>| -> Option<String> {
            let edit = self.heredoc_after(part, node)?;
            let text = chomp(&self.src.exact_text(edit.begin, edit.end)).to_string();
            edits.push(edit);
            Some(text)
        };
        let condition_heredoc = heredoc_after(predicate);
        let body_heredoc = heredoc_after(body);

        let col = column(self.src, node.0);
        let offset = " ".repeat(col);
        let (pb, pe) = range(&predicate.location());
        let lines = [
            Some(format!("{keyword} {}", self.src.exact_text(pb, pe))),
            condition_heredoc,
            Some(self.indented_body(body, col)),
            body_heredoc,
            Some(format!("{offset}end")),
        ];
        let replacement = lines.into_iter().flatten().collect::<Vec<_>>().join("\n");
        edits.push(Edit {
            begin: node.0,
            end: node.1,
            replacement: self.src.text_bytes(&replacement),
            replacement_json: None,
        });
        edits.sort_by_key(|e| e.begin);
        edits
    }

    /// `heredoc_after`: the whole lines of the part's heredoc bodies that
    /// start after the node's last line, as their removal.
    fn heredoc_after(&self, part: &Node<'_>, node: (usize, usize)) -> Option<Edit> {
        let last_line = line0(self.src, node.1);
        let mut strs = Strings::default();
        strs.visit(part);
        let mut joined: Option<(usize, usize)> = None;
        for h in &strs.heredocs {
            if line0(self.src, h.body_start) <= last_line {
                continue;
            }
            joined = Some(match joined {
                None => (h.body_start, h.end_start),
                Some((b, e)) => (b.min(h.body_start), e.max(h.end_start)),
            });
        }
        let (b, e) = joined?;
        Some(whole_lines_removal(&self.src.raw, b, e))
    }

    fn indented_body(&self, body: &Node<'_>, col: usize) -> String {
        let (bb, be) = range(&body.location());
        let body_source = format!("{}{}", " ".repeat(col), self.src.exact_text(bb, be));
        let indentation = " ".repeat(col + self.width);
        let verbatim = self.verbatim_lines_in(body);
        let first_line = line0(self.src, bb);
        let mut out = String::with_capacity(body_source.len());
        for (i, line) in body_source.split_inclusive('\n').enumerate() {
            let n = first_line + i;
            // `line.sub(/^\s{col}/, indentation(node))`: `\s` is ASCII, so
            // `col` characters are `col` bytes.
            let b = line.as_bytes();
            if line == "\n"
                || verbatim.iter().any(|&(f, l)| f <= n && n <= l)
                || b.len() < col
                || !b[..col].iter().all(|&c| super::util::is_space(c))
            {
                out.push_str(line);
            } else {
                out.push_str(&indentation);
                out.push_str(&line[col..]);
            }
        }
        out
    }

    /// `verbatim_lines_in`: inclusive 0-based line ranges.
    fn verbatim_lines_in(&self, body: &Node<'_>) -> Vec<(usize, usize)> {
        let mut strs = Strings::default();
        strs.visit(body);
        let mut out = vec![];
        for h in &strs.heredocs {
            if !h.squiggly {
                out.push((line0(self.src, h.body_start), line0(self.src, h.end_start)));
            }
        }
        for &(b, e) in &strs.delimited {
            out.push((line0(self.src, b) + 1, line0(self.src, e)));
        }
        out
    }
}

/// The `loc.begin`/`loc.end` of a Parser `block`/`numblock`/`itblock` node:
/// a call (or `super`) with a literal block, or a lambda literal. Their
/// `multiline?` compares those two lines, not the expression's.
fn block_delimiters<'pr>(node: &Node<'pr>) -> Option<(Location<'pr>, Location<'pr>)> {
    if let Some(l) = node.as_lambda_node() {
        return Some((l.opening_loc(), l.closing_loc()));
    }
    let block = if let Some(c) = node.as_call_node() {
        c.block()
    } else if let Some(s) = node.as_super_node() {
        s.block()
    } else if let Some(s) = node.as_forwarding_super_node() {
        s.block().map(|b| b.as_node())
    } else {
        None
    }?;
    let b = block.as_block_node()?;
    Some((b.opening_loc(), b.closing_loc()))
}

/// Ruby's `String#chomp`.
fn chomp(s: &str) -> &str {
    s.strip_suffix("\r\n")
        .or_else(|| s.strip_suffix('\n'))
        .or_else(|| s.strip_suffix('\r'))
        .unwrap_or(s)
}

/// A heredoc (Parser `any_str` with a `Heredoc` map).
struct Heredoc {
    /// Start of `heredoc_body` (on its first line).
    body_start: usize,
    /// Start of the terminator's line content (`heredoc_end`'s line).
    end_start: usize,
    /// The opener is `<<~`.
    squiggly: bool,
}

/// The `str`/`dstr`/`xstr` nodes of a subtree that the cop reads
/// (`each_node(:any_str)`, the node itself included).
#[derive(Default)]
struct Strings {
    heredocs: Vec<Heredoc>,
    /// Non-heredoc literals with both delimiters (`loc?(:begin) &&
    /// loc?(:end)`): their expression ranges.
    delimited: Vec<(usize, usize)>,
}

impl Strings {
    fn literal(
        &mut self,
        node: (usize, usize),
        opening: Option<Location<'_>>,
        closing: Option<Location<'_>>,
        body_start: Option<usize>,
    ) {
        let Some(open) = opening else {
            return;
        };
        let o = open.as_slice();
        if o.starts_with(b"<<") {
            let Some(close) = closing else {
                return;
            };
            let end_start = close.start() as usize;
            self.heredocs.push(Heredoc {
                body_start: body_start.unwrap_or(end_start).min(end_start),
                end_start,
                squiggly: o.starts_with(b"<<~"),
            });
        } else if closing.is_some() {
            self.delimited.push(node);
        }
    }
}

fn first_part(parts: ruby_prism::NodeList<'_>) -> Option<usize> {
    parts.iter().next().map(|p| p.location().start() as usize)
}

impl<'pr> Visit<'pr> for Strings {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.literal(
            range(&node.location()),
            node.opening_loc(),
            node.closing_loc(),
            Some(node.content_loc().start() as usize),
        );
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.literal(
            range(&node.location()),
            node.opening_loc(),
            node.closing_loc(),
            first_part(node.parts()),
        );
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.literal(
            range(&node.location()),
            Some(node.opening_loc()),
            Some(node.closing_loc()),
            Some(node.content_loc().start() as usize),
        );
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.literal(
            range(&node.location()),
            Some(node.opening_loc()),
            Some(node.closing_loc()),
            first_part(node.parts()),
        );
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

impl Walker<'_> {
    fn on_if_node(&mut self, node: &ruby_prism::IfNode<'_>) {
        if let Some(kw) = node.if_keyword_loc()
            && kw.as_slice() == b"if"
            && node.end_keyword_loc().is_none()
            && let Some(body) = node.statements().and_then(|s| s.body().iter().next())
        {
            self.on_if("if", range(&node.location()), &node.predicate(), &body);
        }
    }

    fn on_unless_node(&mut self, node: &ruby_prism::UnlessNode<'_>) {
        if node.end_keyword_loc().is_none()
            && let Some(body) = node.statements().and_then(|s| s.body().iter().next())
        {
            self.on_if("unless", range(&node.location()), &node.predicate(), &body);
        }
    }
}

/// The old walk, for a file whose `in` guards reorder it.
impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        self.on_if_node(node);
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.on_unless_node(node);
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        // A guard (`in pat if cond`) is an `if_guard`/`unless_guard` in
        // Parser, not an `if`: visit its parts only.
        let pattern = node.pattern();
        if let Some(g) = pattern.as_if_node() {
            if let Some(s) = g.statements() {
                self.visit_statements_node(&s);
            }
            self.visit(&g.predicate());
        } else if let Some(g) = pattern.as_unless_node() {
            if let Some(s) = g.statements() {
                self.visit_statements_node(&s);
            }
            self.visit(&g.predicate());
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, width: usize) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&file, &NodeIndex::build(&result.node()), width)
    }

    fn corrected(src: &str) -> String {
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = run(src, 2).into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        out
    }

    #[test]
    fn flags_multiline_bodies() {
        let o = run("{\n  result: 1\n} unless cond\n", 2);
        assert_eq!(o.len(), 1);
        assert_eq!(
            o[0].message,
            "Favor a normal unless-statement over a modifier clause in a multiline statement."
        );
        assert_eq!((o[0].begin, o[0].end), (0, 27));
        assert_eq!(
            corrected("  foo(\n    1\n  ) if cond\n"),
            "  if cond\n    foo(\n      1\n    )\n  end\n"
        );
    }

    #[test]
    fn accepts() {
        for src in [
            "{ result: 1 } if cond\n",
            "if cond\n  foo(\n  1)\nend\n",
            "x ? (\n1\n) : 2\n",
            "case x\nin [a,\n b] if c\nend\n",
            "case x\nin [a,\n b] unless c\nend\n",
            "foo\n  .bar { |x| x } unless c\n",
            "foo(\n  1) do x end if y\n",
            "->(a,\n  b) { a } if y\n",
        ] {
            assert!(run(src, 2).is_empty(), "{src}");
        }
    }

    #[test]
    fn nested_is_ignored() {
        let o = run("[\n  (a if\n  b),\n  (c(\n  1) if d)\n] if e\n", 2);
        assert_eq!(o.len(), 1);
    }

    #[test]
    fn moves_heredocs_and_keeps_verbatim_lines() {
        assert_eq!(
            corrected("foo(1,\n    <<-A) if bar(<<~B)\n  a\n  A\n  b\nB\nbaz\n"),
            "if bar(<<~B)\n  b\nB\n  foo(1,\n      <<-A)\n  a\n  A\nend\nbaz\n"
        );
        assert_eq!(
            corrected("foo(\"x\n  y\",\n  1) if c\n"),
            "if c\n  foo(\"x\n  y\",\n    1)\nend\n"
        );
    }

    #[test]
    fn width_and_crlf() {
        let o = run("foo(\r\n  1) if c\r\n", 4);
        assert_eq!(o[0].edits[0].replacement, b"if c\n    foo(\n      1)\nend");
    }
}
