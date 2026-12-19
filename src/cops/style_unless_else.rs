//! `Style/UnlessElse`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) registers an offense on every `if` node whose
//! keyword is `unless` and which has an `else` (`node.else?`, true for an
//! empty `else` too). In Prism: an `UnlessNode` with an `else_clause` (the
//! modifier form and pattern guards never have one). The offense is the
//! whole node.
//!
//! The correction replaces the keyword with `if` and swaps the text between
//! the condition and `else` with the text between `else` and `end`. The
//! first range starts at the end of `loc.begin` when there is one, else at
//! the end of the condition. Parser's `loc.begin` is the `then` keyword, or
//! a `;` that directly follows the condition (the grammar's `then: term`):
//! Prism only records `then`, so the `;` is found by scanning (spaces, tabs
//! and backslash-newlines are skipped, as the lexer does; a newline or a
//! comment ends the term). Under the Prism engine (`parser_prism`/`prism`)
//! the translation finds the `;` with `\A\s*;` instead, which skips
//! newlines but not backslash-newlines: `unless x\n; a else b end` then has
//! a `loc.begin`. `Corrector#swap` of two non-adjacent ranges is
//! two replacements, so the correction is three edits.
//!
//! A node inside an offending node (`part_of_ignored_node?`, by position,
//! the walk being pre-order) still gets an offense but no correction.
//! `ignore_node` runs after `add_offense` whether or not a directive
//! disables the offense, so a disabled outer offense still blocks its inner
//! corrections.

use super::nodes::{Kind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::UnlessNode;

pub const COP_NAME: &str = "Style/UnlessElse";
pub const COP: super::Cop = super::Cop {
    native: Some(&UnlessElse),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest, -a/-A (corpus + spec mini corpus); fixtures with -a/-A at TargetRubyVersion 2.6/3.3/3.4 (parser_prism and parser_whitequark), Enabled/AutoCorrect false: `then`/`;`/newline/backslash-newline/comment before the body (engine-specific `loc.begin`), empty bodies, nested and directive-disabled outer nodes, heredocs, xstr/%-literals/dstr, `_1`/`it` blocks, csend, `::Const`, endless def, pattern guards, CRLF, ISO-8859-1, invalid UTF-8, syntax errors",
};

const MSG: &str = "Do not use `unless` with `else`. Rewrite these with the positive case first.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct UnlessElse;

impl super::NativeCop for UnlessElse {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are the runner's.
        let prism = match config.parser_engine().as_str() {
            "parser_whitequark" => false,
            "parser_prism" | "prism" => true,
            e => return Err(format!("unsupported ParserEngine {e}")),
        };
        Ok(Box::new(Configured { prism }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// Whether upstream parses with Prism's Parser translation.
    prism: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self.prism)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    source: &crate::source::SourceFile,
    nodes: &NodeIndex<'_>,
    prism: bool,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        prism,
        src: &source.raw,
        buffer: std::cell::OnceCell::new(),
        ignored: vec![],
        offenses: vec![],
    };
    for (_, node) in nodes.of(Kind::UnlessNode) {
        v.on_unless(&node.as_unless_node().unwrap());
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    /// Prism engine: `loc.begin` comes from the translation's `\A\s*;`.
    prism: bool,
    src: &'a [u8],
    /// [`crate::source::SourceFile::buffer_source`], computed on first use.
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    /// `ignored_nodes`, as byte ranges.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `Node#source`: the raw range `begin..end` as Parser's buffer holds it
    /// (UTF-8, CRLF as LF).
    fn buffer_slice(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => self.src[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        }
    }

    /// The end of Parser's `loc.begin` (`then`, or a `;` right after the
    /// condition), if any.
    fn begin_end(&self, node: &UnlessNode<'_>) -> Option<usize> {
        if let Some(t) = node.then_keyword_loc() {
            return Some(t.end() as usize);
        }
        let mut i = node.predicate().location().end() as usize;
        loop {
            match self.src.get(i)? {
                b' ' | b'\t' | b'\x0c' | b'\x0b' | b'\r' => i += 1,
                b'\n' if self.prism => i += 1,
                b'\\' if !self.prism && self.src.get(i + 1) == Some(&b'\n') => i += 2,
                b'\\' if !self.prism && self.src.get(i + 1..i + 3) == Some(b"\r\n") => i += 3,
                b';' => return Some(i + 1),
                _ => return None,
            }
        }
    }

    /// `part_of_ignored_node?`.
    fn part_of_ignored(&self, begin: usize, end: usize) -> bool {
        self.ignored.iter().any(|&(b, e)| b <= begin && e >= end)
    }

    fn on_unless(&mut self, node: &UnlessNode<'_>) {
        let Some(else_clause) = node.else_clause() else {
            return;
        };
        let Some(end_kw) = node.end_keyword_loc() else {
            return;
        };
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let edits = if self.part_of_ignored(begin, end) {
            vec![]
        } else {
            let kw = node.unless_keyword_loc();
            let else_kw = else_clause.else_keyword_loc();
            let body_begin = self
                .begin_end(node)
                .unwrap_or_else(|| node.predicate().location().end() as usize);
            let body = (body_begin, else_kw.start() as usize);
            let other = (else_kw.end() as usize, end_kw.start() as usize);
            vec![
                Edit {
                    begin: kw.start() as usize,
                    end: kw.end() as usize,
                    replacement: b"if".to_vec(),
                    replacement_json: None,
                },
                Edit {
                    begin: body.0,
                    end: body.1,
                    replacement: self.buffer_slice(other.0, other.1),
                    replacement_json: None,
                },
                Edit {
                    begin: other.0,
                    end: other.1,
                    replacement: self.buffer_slice(body.0, body.1),
                    replacement_json: None,
                },
            ]
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
        self.ignored.push((begin, end));
    }
}

#[cfg(test)]
mod tests {
    use crate::source::SourceFile;

    fn run_with(src: &str, prism: bool) -> Vec<crate::offense::Offense> {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        super::check(
            &source,
            &crate::cops::nodes::NodeIndex::build(&parse.node()),
            prism,
        )
    }

    fn run(src: &str) -> Vec<crate::offense::Offense> {
        run_with(src, false)
    }

    fn fix(src: &str) -> String {
        fix_with(src, false)
    }

    fn fix_with(src: &str, prism: bool) -> String {
        let os = run_with(src, prism);
        let mut out = src.as_bytes().to_vec();
        let mut edits: Vec<_> = os.iter().flat_map(|o| o.edits.clone()).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.splice(e.begin..e.end, e.replacement);
        }
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn style_unless_else_basic() {
        assert_eq!(
            fix("unless x\n  a\nelse\n  b\nend\n"),
            "if x\n  b\nelse\n  a\nend\n"
        );
        assert!(run("unless x\n  a\nend\n").is_empty());
        assert!(run("a unless x\n").is_empty());
    }

    #[test]
    fn style_unless_else_begin() {
        assert_eq!(fix("unless x then a else b end"), "if x then b else a end");
        // `;` is Parser's `loc.begin`: the range starts after it.
        assert_eq!(fix("unless x ; a; else b end"), "if x ; b else a; end");
        assert_eq!(
            fix("unless x # c\n; a else b end"),
            "if x b else # c\n; a end"
        );
    }

    #[test]
    fn style_unless_else_prism_begin() {
        // The translation's `\A\s*;` skips newlines, not backslash-newlines.
        assert_eq!(
            fix_with("unless x\n; a else b end", true),
            "if x\n; b else a end"
        );
        assert_eq!(
            fix_with("unless x \\\n ; a else b end", true),
            "if x b else \\\n ; a end"
        );
        assert_eq!(
            fix_with("unless x ; a; else b end", true),
            "if x ; b else a; end"
        );
    }

    #[test]
    fn style_unless_else_nested() {
        let os = run("unless a\n x\nelse\n unless b\n  y\n else\n  z\n end\nend\n");
        assert_eq!(os.len(), 2);
        assert!(os[0].correctable);
        assert!(!os[1].correctable);
    }
}
