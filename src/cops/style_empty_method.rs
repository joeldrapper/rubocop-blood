//! `Style/EmptyMethod`, matched on Prism's AST.
//!
//! Upstream checks every `def`/`defs` whose body is `nil` and whose lines
//! hold no comment (`processed_source.contains_comment?` is line based: a
//! comment starting on any line from the `def` to the `end`). In Prism the
//! body is `None` exactly then: a `rescue`/`ensure` body is a `BeginNode` and
//! an endless def always has one, as in Parser.
//!
//! Parser's receiver of `def (expr).name` is `expr` (Prism wraps it in a
//! `ParenthesesNode`); Parser's `args` children are Prism's parameter nodes in
//! source order, with the same ranges (an `mlhs` includes its parentheses).

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{DefNode, Location, Node};

pub const COP_NAME: &str = "Style/EmptyMethod";

const MSG_COMPACT: &str = "Put empty method definitions on a single line.";
const MSG_EXPANDED: &str = "Put the `end` of empty method definitions on the next line.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyMethod),
    notes: "0 diffs: spec corpus; 5 repos own + default config; variants EnforcedStyle expanded, \
            SingleLineMethods AllowIfMethodIsEmpty false (enabled/disabled), LineLength Max 40 / \
            disabled; parser + Prism (3.4) edge fixtures incl. LineLength boundary; ISO-8859-1, \
            Shift_JIS, binary (LF/CRLF) -A byte-identical; difftest -a/-A repos and -A specs",
};

pub struct EmptyMethod;

struct Configured {
    compact: bool,
    /// `Style/SingleLineMethods` `AllowIfMethodIsEmpty: false` under the
    /// compact style: the cop does nothing.
    disallowed: bool,
    /// `max_line_length` (`nil` when `Layout/LineLength` is disabled).
    max_line_length: Option<i64>,
}

impl super::NativeCop for EmptyMethod {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let compact = match cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) {
            Some("compact") => true,
            Some("expanded") => false,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        // `config.for_enabled_cop('Style/SingleLineMethods')['AllowIfMethodIsEmpty'] == false`
        let disallowed = compact
            && config.cop_enabled_in_config("Style/SingleLineMethods")
            && config
                .for_cop_owned("Style/SingleLineMethods")
                .get("AllowIfMethodIsEmpty")
                .is_some_and(|v| v.as_bool() == Some(false));
        // `config.for_cop('Layout/LineLength')['Max'] || 120`
        let max_line_length = if config.cop_enabled_in_config("Layout/LineLength") {
            let ll = config.for_cop_owned("Layout/LineLength");
            match ll.get("Max") {
                None => Some(120),
                Some(v) if !v.truthy() => Some(120),
                Some(_) => match ll.int("Max") {
                    Some(m) => Some(m),
                    None => return Err("unsupported Layout/LineLength Max".into()),
                },
            }
        } else {
            None
        };
        Ok(Box::new(Configured {
            compact,
            disallowed,
            max_line_length,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.parse, file.nodes(), self)
    }
}

fn check(
    source: &SourceFile,
    parse: &ruby_prism::ParseResult<'_>,
    nodes: &super::nodes::NodeIndex<'_>,
    cfg: &Configured,
) -> Vec<Offense> {
    if cfg.disallowed {
        return vec![];
    }
    let index = source.line_index();
    let mut comment_lines: Vec<usize> = parse
        .comments()
        .map(|c| index.line_of(c.location().start() as usize))
        .collect();
    comment_lines.sort_unstable();
    let mut v = Checker {
        source,
        cfg,
        comment_lines,
        offenses: vec![],
    };
    for (_, node) in nodes.of(super::nodes::Kind::DefNode) {
        v.on_def(&node.as_def_node().unwrap());
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: &'a Configured,
    /// 0-based start lines of the file's comments, sorted.
    comment_lines: Vec<usize>,
    offenses: Vec<Offense>,
}

fn span(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        self.source.line_index().line_of(byte)
    }

    fn multiline(&self, (b, e): (usize, usize)) -> bool {
        self.line(b) != self.line(e)
    }

    /// `Range#source` as upstream's buffer has it (transcoded to UTF-8, or
    /// the raw bytes of a binary file; CRLF as LF).
    fn source(&self, (b, e): (usize, usize)) -> Vec<u8> {
        let mut out = vec![];
        self.source.buffer_bytes(b, e, &mut out);
        out
    }

    fn on_def(&mut self, node: &DefNode<'_>) {
        if node.body().is_some() {
            return;
        }
        let range = span(&node.location());
        let (first, last) = (self.line(range.0), self.line(range.1));
        let i = self.comment_lines.partition_point(|&l| l < first);
        if self.comment_lines.get(i).is_some_and(|&l| l <= last) {
            return;
        }
        // Parser's receiver: the expression inside `def (expr).name`.
        let receiver = node.receiver().map(|r| match r.as_parentheses_node() {
            Some(p) => p
                .body()
                .map_or_else(|| span(&r.location()), |b| span(&b.location())),
            None => span(&r.location()),
        });
        let params = parameters(node);
        let single_line = first == last;
        let correct = if self.cfg.compact {
            single_line
                || receiver.is_some_and(|r| self.multiline(r))
                || params.iter().any(|&p| self.multiline(p))
        } else {
            !single_line
        };
        if correct {
            return;
        }

        let correction = self.corrected(node, receiver, &params, range.0);
        let exceeds = self.cfg.compact
            && self.cfg.max_line_length.is_some_and(|max| {
                let size = if self.source.encoding().is_binary() {
                    correction.len()
                } else {
                    String::from_utf8_lossy(&correction).chars().count()
                };
                size as i64 > max
            });
        let edits = if exceeds {
            vec![]
        } else {
            vec![Edit {
                begin: range.0,
                end: range.1,
                replacement: correction,
                replacement_json: None,
            }]
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: if self.cfg.compact {
                MSG_COMPACT
            } else {
                MSG_EXPANDED
            }
            .to_string(),
            begin: range.0,
            end: range.1,
            correctable: !exceeds,
            edits,
            ..Default::default()
        });
    }

    fn corrected(
        &self,
        node: &DefNode<'_>,
        receiver: Option<(usize, usize)>,
        params: &[(usize, usize)],
        start: usize,
    ) -> Vec<u8> {
        let mut out = b"def ".to_vec();
        if let Some(r) = receiver {
            let kw_end = node.def_keyword_loc().end() as usize;
            let paren = self.source.raw[kw_end..r.0].contains(&b'(');
            if paren {
                out.push(b'(');
            }
            out.extend(self.source(r));
            out.extend_from_slice(if paren { b")." } else { b"." });
        }
        out.extend(self.source(span(&node.name_loc())));
        if !params.is_empty() {
            let args = params
                .iter()
                .map(|&p| self.source(p))
                .collect::<Vec<_>>()
                .join(&b", "[..]);
            if node.lparen_loc().is_some() {
                out.push(b'(');
                out.extend(args);
                out.push(b')');
            } else {
                out.push(b' ');
                out.extend(args);
            }
        }
        if self.cfg.compact {
            out.extend_from_slice(b"; ");
        } else {
            let (_, column) = self.source.line_index().line_col(start);
            out.push(b'\n');
            out.extend(std::iter::repeat_n(b' ', column));
        }
        out.extend_from_slice(b"end");
        out
    }
}

/// Parser's `args` children: the def's parameters in source order.
fn parameters(node: &DefNode<'_>) -> Vec<(usize, usize)> {
    let Some(p) = node.parameters() else {
        return vec![];
    };
    let mut nodes: Vec<Node<'_>> = vec![];
    nodes.extend(p.requireds().iter());
    nodes.extend(p.optionals().iter());
    nodes.extend(p.rest());
    nodes.extend(p.posts().iter());
    nodes.extend(p.keywords().iter());
    nodes.extend(p.keyword_rest());
    nodes.extend(p.block());
    let mut spans: Vec<_> = nodes.iter().map(|n| span(&n.location())).collect();
    spans.sort_unstable();
    spans
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run(src: &str, compact: bool, max: Option<i64>) -> Vec<(String, String)> {
        let source = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        assert!(parse.errors().next().is_none(), "syntax error in {src:?}");
        let cfg = Configured {
            compact,
            disallowed: false,
            max_line_length: max,
        };
        let root = parse.node();
        let nodes = crate::cops::nodes::NodeIndex::build(&root);
        check(&source, &parse, &nodes, &cfg)
            .into_iter()
            .map(|o| {
                let fix = o
                    .edits
                    .first()
                    .map(|e| e.replacement_str().into_owned())
                    .unwrap_or_default();
                (src[o.begin..o.end].to_string(), fix)
            })
            .collect()
    }

    #[test]
    fn compact() {
        let r = run("def foo(a, b = 1)\nend\n", true, Some(120));
        assert_eq!(
            r,
            vec![(
                "def foo(a, b = 1)\nend".into(),
                "def foo(a, b = 1); end".into()
            )]
        );
        let r = run("def (x).bar a, *r\nend\n", true, None);
        assert_eq!(r[0].1, "def (x).bar a, *r; end");
        let r = run("def self.bar\nend\n", true, None);
        assert_eq!(r[0].1, "def self.bar; end");
        assert!(run("def foo; end\n", true, None).is_empty());
        assert!(run("def foo\n  # c\nend\n", true, None).is_empty());
        assert!(run("def foo\nend # c\n", true, None).is_empty());
        assert!(run("def foo(a = {\n})\nend\n", true, None).is_empty());
        assert!(run("def foo\n  1\nend\n", true, None).is_empty());
        let r = run("def foo_bar_baz\nend\n", true, Some(10));
        assert_eq!(r, vec![("def foo_bar_baz\nend".into(), String::new())]);
    }

    #[test]
    fn expanded() {
        let r = run("  def foo(...); end\n", false, Some(1));
        assert_eq!(r[0].1, "def foo(...)\n  end");
        assert!(run("def foo\nend\n", false, None).is_empty());
        assert!(run("def foo = 1\n", false, None).is_empty());
    }
}
