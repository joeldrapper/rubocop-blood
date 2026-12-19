//! `Style/MultilineMemoization`, matched on Prism's AST.
//!
//! Upstream checks every Parser `or_asgn` (`x ||= rhs`): in Prism the
//! `*OrWriteNode`s (local, instance, class and global variables, constants,
//! constant paths, calls and index calls). The offense is the whole node.
//!
//! - `keyword` style: a multiline `begin` right-hand side, which as an
//!   assignment value is always a `ParenthesesNode` (`(...)`, `()`).
//! - `braces` style: a multiline `kwbegin` (a `BeginNode` with its
//!   keyword) with no `rescue`/`ensure` child. Besides the clauses, a
//!   statement `x rescue y` directly in the body is a Parser `rescue` child
//!   of the `kwbegin` as well.
//!
//! The keyword correction reads the buffer source, where CRLF is `\n`, and
//! the `)` line as `Buffer#source_line` gives it; columns are characters.

use super::nodes::{Kind, NodeIndex};
use super::util::{column, is_space, line0};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Style/MultilineMemoization";

const KEYWORD_MSG: &str = "Wrap multiline memoization blocks in `begin` and `end`.";
const BRACES_MSG: &str = "Wrap multiline memoization blocks in `(` and `)`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineMemoization),
    notes: "verified 0 diffs: spec corpus, 5 default repos, braces/IndentationWidth 1,4/Layout Width 3 variants, -a/-A acdiff, edge files (CRLF, BOM, multibyte, tabs, heredocs, &., nested)",
};

pub struct MultilineMemoization;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Style {
    Keyword,
    Braces,
}

struct Configured {
    style: Style,
    /// `Alignment#configured_indentation_width`.
    width: usize,
}

impl super::NativeCop for MultilineMemoization {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::Keyword,
            Some(Value::Str(s)) if s == "keyword" => Style::Keyword,
            Some(Value::Str(s)) if s == "braces" => Style::Braces,
            Some(v) => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
        };
        // `cop_config['IndentationWidth'] ||
        //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let width_value = [
            cop_config.get("IndentationWidth"),
            config
                .for_cop("Layout/IndentationWidth")
                .and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        let width = match width_value {
            None => 2,
            Some(Value::Int(i)) if *i >= 0 => *i as usize,
            Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
        };
        Ok(Box::new(Configured { style, width }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self.style, self.width)
    }
}

fn check(source: &SourceFile, nodes: &NodeIndex<'_>, style: Style, width: usize) -> Vec<Offense> {
    let mut c = Checker {
        source,
        style,
        width,
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        Kind::LocalVariableOrWriteNode,
        Kind::InstanceVariableOrWriteNode,
        Kind::ClassVariableOrWriteNode,
        Kind::GlobalVariableOrWriteNode,
        Kind::ConstantOrWriteNode,
        Kind::ConstantPathOrWriteNode,
        Kind::CallOrWriteNode,
        Kind::IndexOrWriteNode,
    ]) {
        // The old walk did its work in `visit_branch_node_enter`, which
        // ruby-prism calls only for nodes it enters generically.
        if !nodes.entered(id) {
            continue;
        }
        let node = nodes.node(id);
        if let Some(rhs) = or_asgn_value(node) {
            c.on_or_asgn(node, &rhs);
        }
    }
    c.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    style: Style,
    width: usize,
    offenses: Vec<Offense>,
}

/// The right-hand side of an `or_asgn`.
fn or_asgn_value<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    Some(match node {
        Node::LocalVariableOrWriteNode { .. } => node.as_local_variable_or_write_node()?.value(),
        Node::InstanceVariableOrWriteNode { .. } => {
            node.as_instance_variable_or_write_node()?.value()
        }
        Node::ClassVariableOrWriteNode { .. } => node.as_class_variable_or_write_node()?.value(),
        Node::GlobalVariableOrWriteNode { .. } => node.as_global_variable_or_write_node()?.value(),
        Node::ConstantOrWriteNode { .. } => node.as_constant_or_write_node()?.value(),
        Node::ConstantPathOrWriteNode { .. } => node.as_constant_path_or_write_node()?.value(),
        Node::CallOrWriteNode { .. } => node.as_call_or_write_node()?.value(),
        Node::IndexOrWriteNode { .. } => node.as_index_or_write_node()?.value(),
        _ => return None,
    })
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl Checker<'_> {
    fn multiline(&self, (b, e): (usize, usize)) -> bool {
        line0(self.source, b) != line0(self.source, e)
    }

    fn on_or_asgn(&mut self, node: &Node<'_>, rhs: &Node<'_>) {
        // (rhs, begin delimiter, end delimiter)
        let (rhs_range, open, close) = match self.style {
            Style::Keyword => {
                let Some(p) = rhs.as_parentheses_node() else {
                    return;
                };
                (
                    range(&p.location()),
                    range(&p.opening_loc()),
                    range(&p.closing_loc()),
                )
            }
            Style::Braces => {
                let Some(b) = rhs.as_begin_node() else {
                    return;
                };
                let (Some(kw), Some(end)) = (b.begin_keyword_loc(), b.end_keyword_loc()) else {
                    return;
                };
                if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
                    return;
                }
                if b.statements().is_some_and(|s| {
                    s.body()
                        .iter()
                        .any(|n| n.as_rescue_modifier_node().is_some())
                }) {
                    return;
                }
                (range(&b.location()), range(&kw), range(&end))
            }
        };
        if !self.multiline(rhs_range) {
            return;
        }
        let (open_text, close_text) = match self.style {
            Style::Keyword => (
                self.keyword_begin_str(open),
                self.keyword_end_str(open.0, close),
            ),
            Style::Braces => ("(".to_string(), ")".to_string()),
        };
        let (begin, end) = range(&node.location());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: match self.style {
                Style::Keyword => KEYWORD_MSG,
                Style::Braces => BRACES_MSG,
            }
            .to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![
                Edit {
                    begin: open.0,
                    end: open.1,
                    replacement: open_text.into_bytes(),
                    replacement_json: None,
                },
                Edit {
                    begin: close.0,
                    end: close.1,
                    replacement: close_text.into_bytes(),
                    replacement_json: None,
                },
            ],
            ..Default::default()
        });
    }

    /// `keyword_begin_str`: `node_buf.source[node.loc.begin.end_pos] == "\n"`
    /// (the buffer source has `\n` for CRLF).
    fn keyword_begin_str(&self, (b, e): (usize, usize)) -> String {
        let raw = &self.source.raw;
        if raw.get(e) == Some(&b'\n') || raw[e..].starts_with(b"\r\n") {
            "begin".to_string()
        } else {
            let col = column(self.source, b);
            format!("begin\n{}", " ".repeat(col + self.width))
        }
    }

    /// `keyword_end_str`: the `)` line has a character other than `\s`/`)`;
    /// the indentation is the column of the right-hand side (its `(`).
    fn keyword_end_str(&self, node_begin: usize, (b, _): (usize, usize)) -> String {
        let line = self.source.line_bytes(line0(self.source, b));
        if line.iter().any(|&c| !is_space(c) && c != b')') {
            format!("\n{}end", " ".repeat(column(self.source, node_begin)))
        } else {
            "end".to_string()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style, width: usize) -> Vec<(String, String)> {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&source, &NodeIndex::build(&result.node()), style, width)
            .into_iter()
            .map(|o| {
                let edits = o
                    .edits
                    .iter()
                    .map(|e| {
                        format!(
                            "{}..{}={:?}",
                            e.begin,
                            e.end,
                            String::from_utf8_lossy(&e.replacement)
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                (src[o.begin..o.end].to_string(), edits)
            })
            .collect()
    }

    #[test]
    fn keyword() {
        let k = Style::Keyword;
        let r = run("foo ||= (\n  bar\n  baz\n)\n", k, 2);
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].1, "8..9=\"begin\" 22..23=\"end\"");
        let r = run("foo ||= (bar\n  baz)\n", k, 2);
        assert_eq!(
            r[0].1,
            "8..9=\"begin\\n          \" 18..19=\"\\n        end\""
        );
        assert_eq!(run("@a.b ||= (\nx\n)", k, 2)[0].0, "@a.b ||= (\nx\n)");
        assert_eq!(run("a[1] ||= (\nx\n)", k, 2).len(), 1);
        assert_eq!(run("A::B ||= (\nx\n)", k, 2).len(), 1);
        assert!(run("foo ||= (bar)", k, 2).is_empty());
        assert!(run("foo ||= begin\nbar\nend", k, 2).is_empty());
        assert!(run("foo = (\nbar\n)", k, 2).is_empty());
        let r = run("foo ||= (\r\n  bar\r\n)\r\n", k, 2);
        assert_eq!(r[0].1, "8..9=\"begin\" 18..19=\"end\"");
    }

    #[test]
    fn braces() {
        let b = Style::Braces;
        let r = run("foo ||= begin\n  bar\nend\n", b, 2);
        assert_eq!(r[0].1, "8..13=\"(\" 20..23=\")\"");
        assert!(run("foo ||= begin\nbar\nrescue\nend", b, 2).is_empty());
        assert!(run("foo ||= begin\nbar\nensure\nend", b, 2).is_empty());
        assert!(run("foo ||= begin\nbar rescue nil\nend", b, 2).is_empty());
        assert_eq!(run("foo ||= begin\nbar\nend.baz", b, 2).len(), 0);
        assert_eq!(run("foo ||= begin\n(bar rescue nil)\nend", b, 2).len(), 1);
        assert!(run("foo ||= (\nbar\n)", b, 2).is_empty());
    }
}
