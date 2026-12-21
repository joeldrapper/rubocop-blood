//! `Style/TrailingMethodEndStatement`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports the `end` of a non-endless,
//! multi-line `def`/`defs` with a body when the body's last line
//! (`node.children.last.loc.last_line`) is the `end`'s line, and corrects by
//! inserting a newline plus `def`-keyword-column spaces before the `end`.
//!
//! The only Parser detail that needs reconstructing is where the body's
//! source range ends (Parser's `last_line` is the line of its end offset):
//!
//! * A plain body is Parser's single statement or `begin` of statements:
//!   it ends where Prism's last statement ends (a heredoc's range is its
//!   opening in both ASTs).
//! * A body with `rescue`/`else`/`ensure` is Prism's implicit `BeginNode`.
//!   Parser's `ensure` node ends at the ensure body (or the `ensure`
//!   keyword when that is empty); a `rescue` node ends at the `else` body
//!   (or the `else` keyword), otherwise at its last `resbody`.
//! * A `resbody` ends at its body; when that is empty, at its `then` token,
//!   then its exception variable, its exception list's last element, or the
//!   `rescue` keyword. The `then` token depends on the parser engine:
//!   `parser_whitequark` takes `;` (across line continuations) or a `then`
//!   keyword (after a `;` or a newline, comments allowed); the Prism engines
//!   (`parser_prism`, `prism`) take only a `;` reached through whitespace
//!   (`/\A\s*;/`, newlines included), never `then`.

use super::nodes::{Kind, NodeIndex};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::LineIndex;
use ruby_prism::{BeginNode, DefNode, Node, RescueNode, StatementsNode};

pub const COP_NAME: &str = "Style/TrailingMethodEndStatement";

const MSG: &str = "Place the end statement of a multi-line method on its own line.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    native: Some(&TrailingMethodEndStatement),
    status: super::Status::Verified,
    notes: "0 diffs v1.92.3: copdiff spec+default+src (8), difftest repos+specs (15), -a/-A repos+mini (8); no options; edge file (heredoc, rescue then/;, ensure, &., numblock/itblock, tabs, CRLF/BOM/multibyte) at 2.7/3.4/parser_prism incl. -A",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingMethodEndStatement;

/// The cop with its configuration read.
pub struct Settings {
    /// `ParserEngine: parser_whitequark` (the Parser gem builds the AST).
    whitequark: bool,
}

impl super::NativeCop for TrailingMethodEndStatement {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let whitequark = match config.parser_engine().as_str() {
            "parser_whitequark" => true,
            "parser_prism" | "prism" => false,
            e => return Err(format!("unsupported ParserEngine {e}")),
        };
        Ok(Box::new(Settings { whitequark }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            idx: file.source.line_index(),
            whitequark: self.whitequark,
            offenses: Vec::new(),
            heredocs: if self.whitequark {
                heredoc_bodies(file.nodes())
            } else {
                Vec::new()
            },
        };
        w.run(file.nodes());
        w.offenses
    }
}

struct Walker<'a> {
    src: &'a [u8],
    idx: &'a LineIndex,
    whitequark: bool,
    offenses: Vec<Offense>,
    /// Heredoc bodies as (body start, end of the terminator line), for
    /// skipping them while looking for Parser's `then` token.
    heredocs: Vec<(usize, usize)>,
}

/// Collects heredoc bodies (see [`Walker::heredocs`]).
#[derive(Default)]
struct Heredocs(Vec<(usize, usize)>);

impl Heredocs {
    fn add(
        &mut self,
        opening: Option<ruby_prism::Location<'_>>,
        first: Option<usize>,
        closing: Option<ruby_prism::Location<'_>>,
    ) {
        let (Some(o), Some(c)) = (opening, closing) else {
            return;
        };
        if !o.as_slice().starts_with(b"<<") {
            return;
        }
        let close = c.start() as usize;
        self.0
            .push((first.map_or(close, |f| f.min(close)), c.end() as usize));
    }
}

/// The heredoc bodies of the file.
fn heredoc_bodies(nodes: &NodeIndex<'_>) -> Vec<(usize, usize)> {
    let mut h = Heredocs::default();
    for id in nodes.ids_of_any(&[
        Kind::StringNode,
        Kind::XStringNode,
        Kind::InterpolatedStringNode,
        Kind::InterpolatedXStringNode,
    ]) {
        let node = nodes.node(id);
        if let Some(node) = node.as_string_node() {
            h.add(
                node.opening_loc(),
                Some(node.content_loc().start() as usize),
                node.closing_loc(),
            );
        } else if let Some(node) = node.as_x_string_node() {
            h.add(
                Some(node.opening_loc()),
                Some(node.content_loc().start() as usize),
                Some(node.closing_loc()),
            );
        } else if let Some(node) = node.as_interpolated_string_node() {
            let first = node
                .parts()
                .iter()
                .next()
                .map(|p| p.location().start() as usize);
            h.add(node.opening_loc(), first, node.closing_loc());
        } else if let Some(node) = node.as_interpolated_x_string_node() {
            let first = node
                .parts()
                .iter()
                .next()
                .map(|p| p.location().start() as usize);
            h.add(Some(node.opening_loc()), first, Some(node.closing_loc()));
        }
    }
    h.0
}

/// End offset of a statement list (its last statement).
fn statements_end(s: &StatementsNode<'_>) -> Option<usize> {
    s.body().iter().last().map(|n| n.location().end() as usize)
}

/// Ruby's `\s`.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

fn is_ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80
}

impl Walker<'_> {
    fn on_def(&mut self, def: &DefNode<'_>) {
        // `node.endless?`
        let Some(end) = def.end_keyword_loc() else {
            return;
        };
        let Some(body) = def.body() else {
            return;
        };
        let loc = def.location();
        // `node.multiline?`
        if self.idx.line_of(loc.start() as usize) == self.idx.line_of(loc.end() as usize) {
            return;
        }
        let Some(body_end) = self.body_end(&body) else {
            return;
        };
        let (eb, ee) = (end.start() as usize, end.end() as usize);
        if self.idx.line_of(body_end) != self.idx.line_of(ee) {
            return;
        }
        let column = self.idx.line_col(def.def_keyword_loc().start() as usize).1;
        let mut text = vec![b'\n'];
        text.extend(std::iter::repeat_n(b' ', column));
        let mut corrector = Corrector::new(self.src.len());
        let correctable = corrector.insert_before(eb, ee, text).is_ok();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: eb,
            end: ee,
            correctable,
            corrector: Some(corrector),
            ..Offense::default()
        });
    }

    /// End offset of the Parser node for a `def` body.
    fn body_end(&self, body: &Node<'_>) -> Option<usize> {
        if let Some(s) = body.as_statements_node() {
            return statements_end(&s);
        }
        if let Some(b) = body.as_begin_node()
            && b.begin_keyword_loc().is_none()
        {
            return self.begin_body_end(&b);
        }
        Some(body.location().end() as usize)
    }

    /// `begin_body` / `eh_keyword_map`: where the `ensure`, `rescue` or
    /// (`else` without `rescue`) `begin` node ends.
    fn begin_body_end(&self, b: &BeginNode<'_>) -> Option<usize> {
        if let Some(e) = b.ensure_clause() {
            return Some(
                e.statements()
                    .and_then(|s| statements_end(&s))
                    .unwrap_or(e.ensure_keyword_loc().end() as usize),
            );
        }
        if let Some(e) = b.else_clause() {
            return Some(
                e.statements()
                    .and_then(|s| statements_end(&s))
                    .unwrap_or(e.else_keyword_loc().end() as usize),
            );
        }
        if let Some(mut r) = b.rescue_clause() {
            while let Some(next) = r.subsequent() {
                r = next;
            }
            return Some(self.resbody_end(b, &r));
        }
        b.statements().and_then(|s| statements_end(&s))
    }

    /// `rescue_body_map`'s end for the last rescue clause (no `else` or
    /// `ensure` follows it).
    fn resbody_end(&self, b: &BeginNode<'_>, r: &RescueNode<'_>) -> usize {
        if let Some(e) = r.statements().and_then(|s| statements_end(&s)) {
            return e;
        }
        let start = r
            .reference()
            .map(|n| n.location().end())
            .or_else(|| r.exceptions().iter().last().map(|n| n.location().end()))
            .unwrap_or(r.keyword_loc().end()) as usize;
        let then = if self.whitequark {
            self.whitequark_then(start)
        } else {
            // `srange_semicolon(find_start_offset, find_end_offset)`: no
            // statements, subsequent, else or ensure here.
            let bound = b
                .end_keyword_loc()
                .map(|l| l.start() as usize)
                .unwrap_or(start + 1)
                .min(self.src.len());
            let mut i = start;
            while i < bound && is_space(self.src[i]) {
                i += 1;
            }
            (i < bound && self.src[i] == b';').then_some(i + 1)
        };
        then.unwrap_or(start)
    }

    /// The end of the Parser gem's `then` token after `start`: a `;`, or a
    /// `then` keyword after a `;` or a newline.
    fn whitequark_then(&self, start: usize) -> Option<usize> {
        let mut semi = None;
        let mut newline = false;
        let mut i = start;
        let src = self.src;
        while i < src.len() {
            let c = src[i];
            match c {
                b' ' | b'\t' | 0x0b | 0x0c | b'\r' => i += 1,
                b'\\' if src.get(i + 1) == Some(&b'\n') => i += 2,
                b'\\' if src.get(i + 1) == Some(&b'\r') && src.get(i + 2) == Some(&b'\n') => i += 3,
                b'#' => {
                    while i < src.len() && src[i] != b'\n' {
                        i += 1;
                    }
                }
                b'\n' => {
                    i += 1;
                    if semi.is_none() {
                        newline = true;
                    }
                    // Pending heredoc bodies start on the next line.
                    while let Some(&(_, end)) = self.heredocs.iter().find(|h| h.0 == i) {
                        i = end;
                    }
                    // `=begin` ... `=end` comments start at a line start.
                    if src[i..].starts_with(b"=begin")
                        && src.get(i + 6).is_none_or(|&b| is_space(b))
                    {
                        let mut j = i;
                        loop {
                            let Some(nl) = src[j..].iter().position(|&b| b == b'\n') else {
                                j = src.len();
                                break;
                            };
                            j += nl + 1;
                            if src[j..].starts_with(b"=end")
                                && src.get(j + 4).is_none_or(|&b| is_space(b))
                            {
                                break;
                            }
                        }
                        // Skip the `=end` line itself.
                        i = src[j..]
                            .iter()
                            .position(|&b| b == b'\n')
                            .map_or(src.len(), |p| j + p);
                    }
                }
                b';' if semi.is_none() && !newline => {
                    i += 1;
                    semi = Some(i);
                }
                b't' if src[i..].starts_with(b"then")
                    && src.get(i + 4).is_none_or(|&b| !is_ident(b)) =>
                {
                    return Some(i + 4);
                }
                _ => break,
            }
        }
        semi
    }
}

impl Walker<'_> {
    fn run(&mut self, nodes: &NodeIndex<'_>) {
        for (_, node) in nodes.of(Kind::DefNode) {
            self.on_def(&node.as_def_node().unwrap());
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::source::SourceFile;
    use std::path::PathBuf;

    fn run(src: &str, whitequark: bool) -> Vec<(usize, usize, Vec<(usize, usize, Vec<u8>)>)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&file.raw);
        let nodes = super::NodeIndex::build(&parse.node());
        let mut w = super::Walker {
            src: &file.raw,
            idx: file.line_index(),
            whitequark,
            offenses: Vec::new(),
            heredocs: super::heredoc_bodies(&nodes),
        };
        w.run(&nodes);
        w.offenses
            .into_iter()
            .map(|o| (o.begin, o.end, o.corrector.unwrap().as_replacements()))
            .collect()
    }

    #[test]
    fn trailing_end() {
        let src = "class Foo\n  def a\n  foo; end\nend\n";
        assert_eq!(
            run(src, false),
            vec![(25, 28, vec![(25, 25, b"\n  ".to_vec())])]
        );
        assert!(run("def a; b; end\n", false).is_empty());
        assert!(run("def a =\n  b\n", false).is_empty());
        assert!(run("def a\n  <<~X; end\n  y\nX\n", false).len() == 1);
        assert!(run("def a\n  <<~X\n  y\n  X\nend\n", false).is_empty());
    }

    #[test]
    fn rescue_then_by_engine() {
        let src = "def a\n  b\nrescue Foo\nthen end\n";
        assert_eq!(run(src, true).len(), 1);
        assert!(run(src, false).is_empty());
        let src = "def a\n  b\nrescue Foo\n; end\n";
        assert!(run(src, true).is_empty());
        assert_eq!(run(src, false).len(), 1);
        let src = "def a\n  b\nrescue Foo \\\n ; end\n";
        assert_eq!(run(src, true).len(), 1);
        assert!(run(src, false).is_empty());
        let src = "def a\n  b\nensure\n  c end\n";
        assert_eq!(run(src, false).len(), 1);
    }
}
