//! `Style/TrailingBodyOnMethodDefinition`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `def`/`defs` with the
//! `TrailingBody` mixin: the node spans several lines, its body (the last
//! child) starts on the node's first line, and the def is not endless. The
//! offense is `first_part_of(body)`: the first child of a `begin` body,
//! otherwise the whole body. The correction is
//! `LineBreakCorrector.correct_trailing_body`. Both live in
//! [`trailing_body`], shared with `Style/TrailingBodyOnClass` and
//! `Style/TrailingBodyOnModule`.
//!
//! Prism's `DefNode#body` maps onto Parser's body as follows:
//!
//! * A `StatementsNode` with one statement is that statement; with several
//!   it is an implicit `begin` (first part: the first statement).
//! * A `ParenthesesNode` is a `begin` with parentheses (first part: its
//!   first statement). `()` is an empty `(begin)`: `children.first` is nil
//!   and upstream raises `NoMethodError` (reproduced as a cop error).
//! * A `BeginNode` without `begin` is Parser's `rescue`/`ensure` (from
//!   `begin_body`), whose range [`trailing_body::body`] rebuilds as each
//!   parser engine does: a `resbody` without statements ends at its `then`
//!   or a `;` (whitequark) or a `;` after any whitespace, newlines included
//!   (Prism's translation).

use crate::offense::Offense;
use ruby_prism::{DefNode, Visit};

pub const COP_NAME: &str = "Style/TrailingBodyOnMethodDefinition";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TrailingBodyOnMethodDefinition),
    notes: "0 diffs: spec corpus (g01-g03), 10 corpus variants, difftest --only, -a/-A difftests (corpus + spec mini corpus); fixtures with -a/-A for Layout/IndentationWidth Width 4/0/nil, cop IndentationWidth 3/false/\"4\" (upstream TypeError drops offenses), TargetRubyVersion 2.6/3.3/3.4, ParserEngine parser_prism at 3.3, CRLF, BOM, iso-8859-1 magic encoding, multibyte before def, tabs, rescue/ensure/else bodies, parens and empty-parens cop error, endless defs, defs, nested defs, heredocs, %w/dstr/xstr, csend, ::Const, _1/it, disable directives, EOL comment moves, ;; and backslash continuations",
};

const MSG: &str = "Place the first line of a multi-line method definition's body on its own line.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingBodyOnMethodDefinition;

pub struct Config {
    width: usize,
    prism: bool,
}

impl super::NativeCop for TrailingBodyOnMethodDefinition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config {
            width: trailing_body::configured_indentation_width(cop_config, config)?,
            prism: trailing_body::prism_engine(config)?,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Config,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}

impl Checker<'_, '_> {
    fn on_def(&mut self, node: &DefNode<'_>) {
        let Some(body) = node.body() else {
            return;
        };
        let file = self.file;
        let Some(body) = trailing_body::body(&body, &file.source.raw, self.cfg.prism) else {
            return;
        };
        let loc = node.location();
        let range = (loc.start() as usize, loc.end() as usize);
        if !trailing_body::trailing_body(file.source.line_index(), range, &body)
            || node.equal_loc().is_some()
        {
            return;
        }
        let keyword = node.def_keyword_loc().start() as usize;
        if let Some(o) =
            trailing_body::offense(file, COP_NAME, MSG, range, keyword, &body, self.cfg.width)
        {
            self.offenses.push(o);
        }
    }
}

/// `TrailingBody` and `LineBreakCorrector.correct_trailing_body`, for the
/// `def`/`class`/`module` cops.
pub mod trailing_body {
    use crate::cops::FileContext;
    use crate::corrector::Corrector;
    use crate::offense::{Offense, Severity};
    use crate::source::LineIndex;
    use ruby_prism::{BeginNode, Node, RescueNode};

    /// The Parser body node (`node.to_a.last`) as the mixin sees it.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Body {
        /// The body's expression (`source_range`).
        pub begin: usize,
        pub end: usize,
        /// `first_part_of(body)`; `None` for an empty `(begin)` (`()`),
        /// where upstream calls `source_range` on nil.
        pub first_part: Option<(usize, usize)>,
    }

    /// `cop_config['IndentationWidth'] ||
    /// config.for_cop('Layout/IndentationWidth')['Width'] || 2`. A width
    /// that is not a non-negative integer goes to the bridge.
    pub fn configured_indentation_width(
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<usize, String> {
        let value = [
            cop_config.get("IndentationWidth"),
            config
                .for_cop("Layout/IndentationWidth")
                .and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        match value {
            None => Ok(2),
            Some(crate::config::Value::Int(i)) if *i >= 0 => Ok(*i as usize),
            Some(v) => Err(format!("unsupported indentation width {}", v.to_s())),
        }
    }

    /// Whether the file's AST comes from Prism's Parser translation (the
    /// `rescue` ranges differ between the engines).
    pub fn prism_engine(config: &crate::config::Config) -> Result<bool, String> {
        match config.parser_engine().as_str() {
            "parser_prism" => Ok(true),
            "parser_whitequark" => Ok(false),
            other => Err(format!("unsupported ParserEngine {other}")),
        }
    }

    fn range(node: &Node<'_>) -> (usize, usize) {
        let l = node.location();
        (l.start() as usize, l.end() as usize)
    }

    /// The Parser body for a Prism `def`/`class`/`module` body; `None` when
    /// Parser has none.
    pub fn body(node: &Node<'_>, src: &[u8], prism: bool) -> Option<Body> {
        if let Some(s) = node.as_statements_node() {
            let stmts: Vec<Node<'_>> = s.body().iter().collect();
            return match stmts.as_slice() {
                [] => None,
                [only] => Some(single(only)),
                [first, .., last] => Some(Body {
                    begin: range(first).0,
                    end: range(last).1,
                    first_part: Some(range(first)),
                }),
            };
        }
        if let Some(b) = node.as_begin_node()
            && b.begin_keyword_loc().is_none()
        {
            let (begin, end) = begin_body(&b, src, prism)?;
            return Some(Body {
                begin,
                end,
                first_part: Some((begin, end)),
            });
        }
        Some(single(node))
    }

    /// A single statement: itself, or a parenthesized `begin`.
    fn single(node: &Node<'_>) -> Body {
        let (begin, end) = range(node);
        let first_part = match node.as_parentheses_node() {
            Some(p) => match p.body() {
                None => None,
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().next().map(|n| range(&n)),
                    None => Some(range(&b)),
                },
            },
            None => Some((begin, end)),
        };
        Body {
            begin,
            end,
            first_part,
        }
    }

    /// The expression of `begin_body`'s `rescue`/`ensure` node.
    fn begin_body(b: &BeginNode<'_>, src: &[u8], prism: bool) -> Option<(usize, usize)> {
        let compound = b
            .statements()
            .map(|s| s.body().iter().collect::<Vec<_>>())
            .filter(|v| !v.is_empty())
            .map(|v| (range(&v[0]).0, range(&v[v.len() - 1]).1));
        let mut result = compound;
        if let Some(first) = b.rescue_clause() {
            let keyword = first.keyword_loc().start() as usize;
            let mut last_end = 0;
            let mut clause = Some(first);
            while let Some(rc) = clause {
                last_end = resbody_end(b, &rc, src, prism);
                clause = rc.subsequent();
            }
            let end = match b.else_clause() {
                Some(e) => match e.statements().map(|s| s.body().iter().collect::<Vec<_>>()) {
                    Some(v) if !v.is_empty() => range(&v[v.len() - 1]).1,
                    _ => e.else_keyword_loc().end() as usize,
                },
                None => last_end,
            };
            let begin = compound.map_or(keyword, |c| c.0);
            result = Some((begin, end));
        }
        if let Some(e) = b.ensure_clause() {
            let kw = e.ensure_keyword_loc();
            let end = match e.statements().map(|s| s.body().iter().collect::<Vec<_>>()) {
                Some(v) if !v.is_empty() => range(&v[v.len() - 1]).1,
                _ => kw.end() as usize,
            };
            let begin = result.map_or(kw.start() as usize, |r| r.0);
            result = Some((begin, end));
        }
        result
    }

    /// The end of a `resbody` (`rescue_body_map`): its statements, else its
    /// `then` token, exception variable, exception list or keyword.
    fn resbody_end(b: &BeginNode<'_>, rc: &RescueNode<'_>, src: &[u8], prism: bool) -> usize {
        if let Some(v) = rc
            .statements()
            .map(|s| s.body().iter().collect::<Vec<_>>())
            .filter(|v| !v.is_empty())
        {
            return range(&v[v.len() - 1]).1;
        }
        let after = rc
            .reference()
            .map(|r| range(&r).1)
            .or_else(|| rc.exceptions().iter().last().map(|e| range(&e).1))
            .unwrap_or(rc.keyword_loc().end() as usize);
        let then = if prism {
            prism_semicolon(b, rc, src, after)
        } else {
            rc.then_keyword_loc()
                .map(|t| t.end() as usize)
                .or_else(|| whitequark_semicolon(src, after))
        };
        then.unwrap_or(after)
    }

    /// whitequark's `then` rule: a `;` term right after the exceptions
    /// (a newline term is no token).
    fn whitequark_semicolon(src: &[u8], mut i: usize) -> Option<usize> {
        loop {
            match src.get(i) {
                Some(b' ' | b'\t' | 0x0b | 0x0c | b'\r') => i += 1,
                Some(b'\\') if src.get(i + 1) == Some(&b'\n') => i += 2,
                Some(b'\\') if src[i + 1..].starts_with(b"\r\n") => i += 3,
                Some(b';') => return Some(i + 1),
                _ => return None,
            }
        }
    }

    /// Prism's translation: `srange_semicolon(find_start_offset,
    /// find_end_offset)`, `/\A\s*;/` on the source between Prism's offsets
    /// (a newline before the `;` matches too).
    fn prism_semicolon(
        b: &BeginNode<'_>,
        rc: &RescueNode<'_>,
        src: &[u8],
        start: usize,
    ) -> Option<usize> {
        let end = rc
            .statements()
            .map(|s| s.location().start() as usize)
            .or_else(|| rc.subsequent().map(|s| s.location().start() as usize))
            .or_else(|| b.else_clause().map(|e| e.location().start() as usize))
            .or_else(|| b.ensure_clause().map(|e| e.location().start() as usize))
            .or_else(|| b.end_keyword_loc().map(|e| e.start() as usize))
            .unwrap_or(start + 1);
        let slice = src.get(start..end.min(src.len()))?;
        let ws = slice
            .iter()
            .take_while(|&&c| matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
            .count();
        (slice.get(ws) == Some(&b';')).then_some(start + ws + 1)
    }

    /// `trailing_body?(node)`: the body starts on the node's first line and
    /// the node spans several lines.
    pub fn trailing_body(lines: &LineIndex, node: (usize, usize), body: &Body) -> bool {
        let first = lines.line_of(node.0);
        first != lines.line_of(node.1) && first == lines.line_of(body.begin)
    }

    /// The offense at `first_part_of(body)` with
    /// `LineBreakCorrector.correct_trailing_body`, or the `NoMethodError`
    /// upstream raises for an empty `(begin)` body (recorded at the node).
    pub fn offense(
        file: &FileContext<'_>,
        cop_name: &'static str,
        message: &str,
        node: (usize, usize),
        keyword: usize,
        body: &Body,
        width: usize,
    ) -> Option<Offense> {
        let idx = file.source.line_index();
        let Some(part) = body.first_part else {
            let (line, column) = idx.line_col(node.0);
            file.cop_error(crate::cops::CopError {
                cop: cop_name,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `source_range' for nil".into(),
            });
            return None;
        };
        let corrector = correct_trailing_body(file, node, keyword, body, part, width);
        Some(Offense {
            cop_name: cop_name.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin: part.0,
            end: part.1,
            correctable: true,
            corrector,
            ..Default::default()
        })
    }

    /// `LineBreakCorrector.correct_trailing_body`: break the line before
    /// the body, move the node line's comment above the node, and remove
    /// the `;` between the node's head and its body.
    fn correct_trailing_body(
        file: &FileContext<'_>,
        node: (usize, usize),
        keyword: usize,
        body: &Body,
        part: (usize, usize),
        width: usize,
    ) -> Option<Corrector> {
        let src = file.source;
        let idx = src.line_index();
        let column = idx.line_col(keyword).1;
        let mut c = Corrector::new(src.raw.len());
        // break_line_before
        let text = format!("\n{}", " ".repeat(column + width));
        c.insert_before(part.0, part.1, text).ok()?;
        // move_comment: `processed_source.comment_at_line(node.line)`.
        let tokens = file.tokens();
        let line = idx.line_of(node.0);
        if let Some(comment) = tokens
            .sorted()
            .filter(|t| t.comment() && idx.line_of(t.begin) == line)
            .last()
        {
            let mut end = comment.end;
            if end > comment.begin && src.raw[end - 1] == b'\r' && src.raw.get(end) == Some(&b'\n')
            {
                end -= 1;
            }
            let text = format!("{}\n{}", src.text(comment.begin, end), " ".repeat(column));
            c.insert_before(node.0, node.1, text).ok()?;
            c.remove(comment.begin, end).ok()?;
        }
        // remove_semicolon: the first `;` after the node's start on the
        // body's line, left of the body.
        let body_line = idx.line_of(body.begin);
        if let Some(semi) = tokens.sorted().find(|t| {
            t.semicolon()
                && t.end > node.0
                && idx.line_of(t.begin) == body_line
                && t.begin < body.begin
        }) {
            c.remove(semi.begin, semi.end).ok()?;
        }
        Some(c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{ConfiguredCop, FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense source, source corrected by that offense alone) per
    /// offense, and the number of cop errors.
    fn run(src: &str, ruby: &str) -> (Vec<(String, String)>, usize) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-trailing-body-def-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: {ruby}\n"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = TrailingBodyOnMethodDefinition
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let out = offenses
            .iter()
            .map(|o| {
                let c = o.corrector.as_ref().unwrap();
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(c.rewrite(src.as_bytes())).unwrap(),
                )
            })
            .collect();
        let errors = file.errors.borrow().len();
        let _ = std::fs::remove_dir_all(&dir);
        (out, errors)
    }

    #[test]
    fn semicolon_and_comment() {
        let (offs, _) = run("  def some_method; body # stuff\n  end\n", "2.7");
        assert_eq!(
            offs,
            vec![(
                "body".into(),
                "  # stuff\n  def some_method \n    body \n  end\n".into()
            )]
        );
        let (offs, _) = run("foo;def m; a; b\nend\n", "3.4");
        assert_eq!(
            offs,
            vec![("a".into(), "foo;def m \n      a; b\nend\n".into())]
        );
    }

    #[test]
    fn rescue_ranges_per_engine() {
        let src = "def f; a\nrescue A then\nend\n";
        assert_eq!(run(src, "3.2").0[0].0, "a\nrescue A then");
        assert_eq!(run(src, "3.4").0[0].0, "a\nrescue A");
        let src = "def f; a\nrescue\n;\nend\n";
        assert_eq!(run(src, "3.2").0[0].0, "a\nrescue");
        assert_eq!(run(src, "3.4").0[0].0, "a\nrescue\n;");
    }

    #[test]
    fn accepted_and_errors() {
        assert!(
            run("def f\n  a\nend\ndef g = (\n  a\n)\n", "3.4")
                .0
                .is_empty()
        );
        let (offs, errors) = run("def f; ()\nend\n", "3.4");
        assert!(offs.is_empty());
        assert_eq!(errors, 1);
    }
}
