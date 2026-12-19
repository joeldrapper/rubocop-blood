//! `Style/RedundantReturn`, matched on Prism's AST.
//!
//! Upstream checks the body of every `def`/`defs` and of every literal block
//! (`block`/`numblock`/`itblock`) whose `send` is `define_method`,
//! `define_singleton_method` or `lambda` (any receiver, not `&.`; `->` is a
//! `lambda` block too). `check_branch` then walks only the tail positions:
//! the last child of a `begin`/`kwbegin`, both branches of a non-ternary
//! `if`, the `when`/`in` bodies and the `else` of a `case`/`case_match`, the
//! `resbody` bodies and the `else` of a `rescue` (its main body only when
//! there is no `else`), and the body of an `ensure`. A `return` found there
//! is an offense on its keyword.
//!
//! In Prism terms a Parser `begin` with several children, a lone statement
//! and a parenthesized expression all come down to "the last statement",
//! and an implicit or explicit `BeginNode` carries the `rescue`/`ensure`
//! structure; a `RescueModifierNode` is Parser's `rescue` with one
//! `resbody` and no `else`, so both its sides are tail positions.
//! `return *` (Parser's `forwarded_restarg`) is not a `splat_argument?`.
//!
//! Upstream quirks kept: `WrappedArguments#arguments` looks only inside a
//! leading parenthesized child, so `return (a), *b` is not a
//! `splat_argument?` and `return()` corrects to `nil`; the splat correction
//! only strips the `*` of the first argument.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, CallNode, Node, ReturnNode, StatementsNode};

pub const COP_NAME: &str = "Style/RedundantReturn";

const MSG: &str = "Redundant `return` detected.";
const MSG_MULTI: &str = "Redundant `return` detected. To return multiple values, use an array.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantReturn),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), \
            AllowMultipleReturnValues: true (Ruby 2.7 and 3.4), rescue-modifier/splat/parens \
            edge fixtures, ISO-8859-1/Shift_JIS LF/CRLF fixtures (-A byte-identical), \
            difftest -a/-A on rails/mastodon/discourse and -A on the rubocop spec suite",
};

pub struct RedundantReturn;

struct Configured {
    allow_multiple: bool,
}

impl super::NativeCop for RedundantReturn {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['AllowMultipleReturnValues']` is used for its truthiness.
        let allow_multiple = cop_config
            .get("AllowMultipleReturnValues")
            .is_some_and(|v| v.truthy());
        Ok(Box::new(Configured { allow_multiple }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut checker = Checker {
            source: file.source,
            allow_multiple: self.allow_multiple,
            offenses: vec![],
        };
        checker.run(file.nodes());
        checker.offenses
    }
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    allow_multiple: bool,
    offenses: Vec<Offense>,
}

const BLOCK_METHODS: &[&[u8]] = &[b"define_method", b"define_singleton_method", b"lambda"];

impl Checker<'_> {
    fn check_body(&mut self, body: Option<Node<'_>>) {
        if let Some(body) = body {
            self.check_branch(&body);
        }
    }

    fn check_statements(&mut self, stmts: Option<StatementsNode<'_>>) {
        if let Some(last) = stmts.and_then(|s| s.body().iter().last()) {
            self.check_branch(&last);
        }
    }

    fn check_branch(&mut self, node: &Node<'_>) {
        if let Some(s) = node.as_statements_node() {
            self.check_statements(Some(s));
        } else if let Some(p) = node.as_parentheses_node() {
            // A Parser `begin`: its last child.
            self.check_body(p.body());
        } else if let Some(b) = node.as_begin_node() {
            self.check_begin(&b);
        } else if let Some(r) = node.as_rescue_modifier_node() {
            // Parser's `(rescue expr (resbody nil nil rescue_expr) nil)`.
            self.check_branch(&r.rescue_expression());
            self.check_branch(&r.expression());
        } else if let Some(r) = node.as_return_node() {
            self.check_return(&r);
        } else if let Some(i) = node.as_if_node() {
            if i.if_keyword_loc().is_none() {
                return; // ternary
            }
            self.check_statements(i.statements());
            self.check_body(i.subsequent());
        } else if let Some(e) = node.as_else_node() {
            self.check_statements(e.statements());
        } else if let Some(u) = node.as_unless_node() {
            self.check_statements(u.statements());
            if let Some(e) = u.else_clause() {
                self.check_statements(e.statements());
            }
        } else if let Some(c) = node.as_case_node() {
            for w in c.conditions().iter() {
                if let Some(w) = w.as_when_node() {
                    self.check_statements(w.statements());
                }
            }
            if let Some(e) = c.else_clause() {
                self.check_statements(e.statements());
            }
        } else if let Some(c) = node.as_case_match_node() {
            for i in c.conditions().iter() {
                if let Some(i) = i.as_in_node() {
                    self.check_statements(i.statements());
                }
            }
            if let Some(e) = c.else_clause() {
                self.check_statements(e.statements());
            }
        }
    }

    /// A `kwbegin`, or the implicit `rescue`/`ensure` of a body. The
    /// `ensure` only passes its body (the `rescue` or the statements) on.
    fn check_begin(&mut self, node: &BeginNode<'_>) {
        let Some(rescue) = node.rescue_clause() else {
            self.check_statements(node.statements());
            return;
        };
        let mut clause = Some(rescue);
        while let Some(r) = clause {
            self.check_statements(r.statements());
            clause = r.subsequent();
        }
        match node.else_clause() {
            Some(e) => self.check_statements(e.statements()),
            None => self.check_statements(node.statements()),
        }
    }

    fn check_return(&mut self, node: &ReturnNode<'_>) {
        let args: Vec<Node<'_>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if self.allow_multiple && args.len() > 1 {
            return;
        }
        let keyword = node.keyword_loc();
        let (begin, end) = (keyword.start() as usize, keyword.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let message = if !self.allow_multiple && args.len() > 1 {
            MSG_MULTI
        } else {
            MSG
        };
        let corrector = self.correction(node, &args);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            corrector,
            ..Default::default()
        });
    }

    /// `children` are the `return`'s Parser children; its `arguments`
    /// (`WrappedArguments`) are the children of a leading parenthesized
    /// child (a `begin`) instead, so `return()` has none.
    fn correction(&self, node: &ReturnNode<'_>, children: &[Node<'_>]) -> Option<Corrector> {
        let raw = &self.source.raw;
        let mut c = Corrector::new(raw.len());
        let args: Vec<Node<'_>> = match children.first().and_then(|f| f.as_parentheses_node()) {
            Some(paren) => match paren.body() {
                None => vec![],
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().collect(),
                    None => vec![b],
                },
            },
            None => node
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default(),
        };
        let Some(first) = args.first() else {
            let loc = node.location();
            c.replace(loc.start() as usize, loc.end() as usize, "nil")
                .ok()?;
            return Some(c);
        };
        let range = |n: &Node<'_>| {
            let l = n.location();
            (l.start() as usize, l.end() as usize)
        };
        if children.len() > 1 {
            let (b, _) = range(children.first()?);
            let (_, e) = range(children.last()?);
            c.insert_before(b, b, "[").ok()?;
            c.insert_after(e, e, "]").ok()?;
        } else if let Some(hash) = first.as_keyword_hash_node() {
            let elements: Vec<Node<'_>> = hash.elements().iter().collect();
            let (b, _) = range(elements.first()?);
            let (_, e) = range(elements.last()?);
            c.insert_before(b, b, "{").ok()?;
            c.insert_after(e, e, "}").ok()?;
        }
        // `splat_argument?`: a `splat` (not `return *`'s `forwarded_restarg`).
        let splat = args
            .iter()
            .any(|a| a.as_splat_node().is_some_and(|s| s.expression().is_some()));
        if splat {
            let (b, e) = range(first);
            let mut text = Vec::new();
            self.source.buffer_bytes(b, e, &mut text);
            let text = text.strip_prefix(b"*").map(<[u8]>::to_vec).unwrap_or(text);
            c.replace(b, e, text).ok()?;
        }
        let keyword = node.keyword_loc();
        let (kb, ke) = (keyword.start() as usize, keyword.end() as usize);
        c.remove(kb, space_right(raw, ke)).ok()?;
        Some(c)
    }

    fn check_call(&mut self, node: &CallNode<'_>) {
        if node.is_safe_navigation() || !BLOCK_METHODS.contains(&node.name().as_slice()) {
            return;
        }
        if let Some(block) = node.block().and_then(|b| b.as_block_node()) {
            self.check_body(block.body());
        }
    }
}

/// `range_with_surrounding_space(side: :right)`'s end: spaces and tabs, then
/// newlines (a CRLF is one newline in Parser's buffer).
fn space_right(src: &[u8], mut pos: usize) -> usize {
    while pos < src.len() && matches!(src[pos], b' ' | b'\t') {
        pos += 1;
    }
    loop {
        if src.get(pos) == Some(&b'\n') {
            pos += 1;
        } else if src[pos..].starts_with(b"\r\n") {
            pos += 2;
        } else {
            return pos;
        }
    }
}

impl Checker<'_> {
    fn run(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        use super::nodes::Kind;
        for id in nodes.ids_of_any(&[Kind::DefNode, Kind::CallNode, Kind::LambdaNode]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_def_node() {
                self.check_body(n.body());
            } else if let Some(n) = node.as_call_node() {
                self.check_call(&n);
            } else if let Some(n) = node.as_lambda_node() {
                self.check_body(n.body());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, allow_multiple: bool) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let source = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut checker = Checker {
            source: &source,
            allow_multiple,
            offenses: vec![],
        };
        checker.run(&crate::cops::nodes::NodeIndex::build(&result.node()));
        checker
            .offenses
            .into_iter()
            .map(|o| {
                let corrected = o.corrector.as_ref().unwrap().rewrite(src.as_bytes());
                (
                    src[o.begin..o.end].to_string(),
                    o.message,
                    String::from_utf8(corrected).unwrap(),
                )
            })
            .collect()
    }

    fn corrected(src: &str) -> Vec<String> {
        run(src, false).into_iter().map(|(_, _, c)| c).collect()
    }

    #[test]
    fn tail_positions() {
        assert_eq!(
            corrected("def x\n  a\n  return 1\nend\n"),
            vec!["def x\n  a\n  1\nend\n"]
        );
        assert_eq!(corrected("def x; return; end"), vec!["def x; nil; end"]);
        assert_eq!(
            corrected("def x; return 1 if a; end"),
            vec!["def x; 1 if a; end"]
        );
        assert!(corrected("def x; a ? (return 1) : 2; end").is_empty());
        assert!(corrected("def x; return 1; a; end").is_empty());
        assert_eq!(
            corrected("def x; (a; return 1); end"),
            vec!["def x; (a; 1); end"]
        );
        assert_eq!(
            corrected("def x\n  a\nrescue\n  return 1\nend\n"),
            vec!["def x\n  a\nrescue\n  1\nend\n"]
        );
        assert_eq!(corrected("def x; return 1; ensure; b; end").len(), 1);
        assert_eq!(
            corrected("def x; return 1; rescue; b; else; c; end").len(),
            0
        );
        assert_eq!(corrected("def x; begin; return 1; end; end").len(), 1);
        assert_eq!(
            corrected("def x; foo rescue return 1; end"),
            vec!["def x; foo rescue 1; end"]
        );
        assert_eq!(
            corrected("def x; return 1 rescue nil; end"),
            vec!["def x; 1 rescue nil; end"]
        );
        assert_eq!(
            corrected("def x; case a; when 1 then return 1; else return 2; end; end").len(),
            2
        );
        assert_eq!(
            corrected("def x; case a; in 1 then return 1; end; end").len(),
            1
        );
        assert_eq!(
            corrected("def x; unless a; return 1; else; return 2; end; end").len(),
            2
        );
        assert_eq!(
            corrected("def x; if a; elsif b; return 1; end; end").len(),
            1
        );
        assert_eq!(
            corrected("define_method(:x) { return 1 }"),
            vec!["define_method(:x) { 1 }"]
        );
        assert_eq!(corrected("-> { return 1 }"), vec!["-> { 1 }"]);
        assert_eq!(corrected("lambda { _1; return 1 }").len(), 1);
        assert!(corrected("a&.lambda { return 1 }").is_empty());
        assert!(corrected("foo { return 1 }").is_empty());
    }

    #[test]
    fn arguments() {
        let r = run("def x; return 1, 2; end", false);
        assert_eq!(r[0].1, MSG_MULTI);
        assert_eq!(r[0].2, "def x; [1, 2]; end");
        assert!(run("def x; return 1, 2; end", true).is_empty());
        assert_eq!(corrected("def x; return *a; end"), vec!["def x; a; end"]);
        assert_eq!(
            corrected("def x; return *a, b; end"),
            vec!["def x; [a, b]; end"]
        );
        assert_eq!(
            corrected("def x(*); return *; end"),
            vec!["def x(*); *; end"]
        );
        assert_eq!(corrected("def x; return(); end"), vec!["def x; nil; end"]);
        assert_eq!(corrected("def x; return (1); end"), vec!["def x; (1); end"]);
        assert_eq!(
            corrected("def x; return (a), *b; end"),
            vec!["def x; [(a), *b]; end"]
        );
    }
}
