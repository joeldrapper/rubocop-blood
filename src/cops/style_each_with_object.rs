//! `Style/EachWithObject`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks on the Parser gem's AST:
//!
//! * `on_block` (aliased `on_itblock`): `(block $(call _ {:inject :reduce} _)
//!   $(args _ _) $_)`. An `itblock` never matches the `block` pattern. In
//!   Prism: a `CallNode` named `inject`/`reduce` with exactly one Parser
//!   argument and a literal `BlockNode` whose parameters make exactly two
//!   Parser `args` children (requireds, optionals, rest, posts, keywords,
//!   keyword rest, block, then shadow args; an implicit rest `|a,|` is no
//!   child). The block's Parser body (one statement, or a `begin` of several;
//!   a lone parenthesized statement is a `begin` too) must end in an `lvar`
//!   whose name is the first parameter's name (`(arg :a)`, `(optarg :a ..)`,
//!   `(restarg :a)`, `(shadowarg :a)`, ...; an `mlhs` never matches), and no
//!   `lvasgn` of that name may occur below the body (`a = ..`, `a += ..`,
//!   multiple-assignment and `for` targets, `rescue => a`; pattern-matching
//!   captures are `match_var` and named regexp captures `match_with_lvasgn`,
//!   neither counts).
//! * `on_numblock`: `(numblock $(call ...) 2 $_)`, a numbered-parameter
//!   block whose highest parameter is `_2` (Ruby >= 2.7 only: older parsers
//!   read `_1` as a method call), whose body ends in `_1`.
//!
//! Both skip an initial value that is `basic_literal?` (`str`, `int`,
//! `float`, `sym`, `true`, `false`, `nil`, `complex`, `rational`; a string or
//! symbol literal spanning source lines is a `dstr`/`dsym` and does not
//! count). The offense is on the method selector.
//!
//! Corrections, with upstream's corrector calls: the selector is replaced
//! with `each_with_object`; for a block the two parameters are swapped
//! (`Corrector#swap`) and the returned variable is removed, with its whole
//! line when nothing else is on it; for a numblock every `_1`/`_2` read below
//! the body is replaced with the other one (the returned `_1` included).

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{BlockNode, CallNode, Node, Visit};

use super::util::{ParserEq, parser_args, whole_lines_removal};

pub const COP_NAME: &str = "Style/EachWithObject";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EachWithObject),
    notes: "No config options. 0 diffs (offenses and -a/-A) on the spec corpus, 5 repos src+default, difftest -a/-A, and an edge dir (block param shapes, numblock/itblock, comments, heredocs, CRLF, disable comments, Latin-1 params and literals) at TargetRubyVersion 2.7 and 3.4; swapped params are copied in buffer form (UTF-8, LF).",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EachWithObject;

#[derive(Debug, Clone)]
pub struct Cfg {
    /// Ruby >= 2.7: `_1` makes a `numblock`.
    numblock: bool,
}

impl super::NativeCop for EachWithObject {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            numblock: config.target_ruby_version() >= 2.7,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let mut c = Checker {
            file: file.source,
            src: &file.source.raw,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: false,
                numblock: true,
            },
            numblock: self.numblock,
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

struct Checker<'a> {
    file: &'a SourceFile,
    src: &'a [u8],
    eq: ParserEq<'a>,
    numblock: bool,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// A Parser `args` child of a block's parameters: its range and name.
struct Param {
    begin: usize,
    end: usize,
    /// The symbol `*arg` gives (`None` for `*`, `**`, `&`, an `mlhs`).
    name: Option<Vec<u8>>,
}

fn param(node: &Node<'_>) -> Option<Param> {
    // An implicit rest (`|a,|`) is no Parser node.
    if node.as_implicit_rest_node().is_some() {
        return None;
    }
    let l = node.location();
    let name = if let Some(n) = node.as_required_parameter_node() {
        Some(n.name())
    } else if let Some(n) = node.as_optional_parameter_node() {
        Some(n.name())
    } else if let Some(n) = node.as_rest_parameter_node() {
        n.name()
    } else if let Some(n) = node.as_required_keyword_parameter_node() {
        Some(n.name())
    } else if let Some(n) = node.as_optional_keyword_parameter_node() {
        Some(n.name())
    } else if let Some(n) = node.as_keyword_rest_parameter_node() {
        n.name()
    } else if let Some(n) = node.as_block_parameter_node() {
        n.name()
    } else {
        // `mlhs` and `**nil` have no name.
        node.as_block_local_variable_node().map(|n| n.name())
    };
    Some(Param {
        begin: l.start() as usize,
        end: l.end() as usize,
        name: name.map(|n| n.as_slice().to_vec()),
    })
}

/// The children of the block's Parser `args` node.
fn block_params(block: &BlockNode<'_>) -> Vec<Param> {
    let mut out = vec![];
    let Some(p) = block.parameters() else {
        return out;
    };
    let Some(bp) = p.as_block_parameters_node() else {
        return out;
    };
    if let Some(ps) = bp.parameters() {
        for n in &ps.requireds() {
            out.extend(param(&n));
        }
        for n in &ps.optionals() {
            out.extend(param(&n));
        }
        if let Some(n) = ps.rest() {
            out.extend(param(&n));
        }
        for n in &ps.posts() {
            out.extend(param(&n));
        }
        for n in &ps.keywords() {
            out.extend(param(&n));
        }
        if let Some(n) = ps.keyword_rest() {
            out.extend(param(&n));
        }
        if let Some(n) = ps.block() {
            out.extend(param(&n));
        }
    }
    for n in &bp.locals() {
        out.extend(param(&n));
    }
    out
}

/// `return_value(body)`: the last statement of the Parser body (the body
/// itself unless it is a `begin`), when it is an `lvar`.
fn return_value<'pr>(body: Option<Node<'pr>>) -> Option<ruby_prism::LocalVariableReadNode<'pr>> {
    let stmts = body?.as_statements_node()?;
    let mut list: Vec<Node<'pr>> = stmts.body().iter().collect();
    let last = list.pop()?;
    if !list.is_empty() {
        return last.as_local_variable_read_node();
    }
    // A lone parenthesized statement is a `(begin ...)`: its last child.
    let Some(p) = last.as_parentheses_node() else {
        return last.as_local_variable_read_node();
    };
    let b = p.body()?;
    match b.as_statements_node() {
        Some(s) => s.body().iter().last()?.as_local_variable_read_node(),
        None => b.as_local_variable_read_node(),
    }
}

impl Checker<'_> {
    fn on_call(&mut self, call: &CallNode<'_>) {
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        let method = call.name().as_slice();
        if method != b"inject" && method != b"reduce" {
            return;
        }
        let args = parser_args(call.arguments(), None);
        if args.len() != 1 {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        let selector = (selector.start() as usize, selector.end() as usize);
        let numbered = block
            .parameters()
            .and_then(|p| p.as_numbered_parameters_node());
        let is_it = block
            .parameters()
            .is_some_and(|p| p.as_it_parameters_node().is_some());
        if is_it {
            return;
        }
        if let Some(num) = numbered {
            if self.numblock {
                if num.maximum() != 2 || self.simple_method_arg(&args[0]) {
                    return;
                }
                let Some(ret) = return_value(block.body()) else {
                    return;
                };
                if ret.name().as_slice() != b"_1" {
                    return;
                }
                let corrector = self.numblock_corrector(selector, &block);
                self.add(method, selector, corrector);
                return;
            }
            // Before Ruby 2.7, `_1` is a method call and the block has no
            // parameters, so no `(args _ _)`.
            return;
        }
        let params = block_params(&block);
        if params.len() != 2 || self.simple_method_arg(&args[0]) {
            return;
        }
        let Some(ret) = return_value(block.body()) else {
            return;
        };
        let Some(acc) = params[0].name.as_deref() else {
            return;
        };
        if ret.name().as_slice() != acc {
            return;
        }
        if let Some(body) = block.body() {
            let mut f = AssignFinder {
                name: acc,
                in_pattern: false,
                found: false,
            };
            f.visit(&body);
            if f.found {
                return;
            }
        }
        let corrector = self.block_corrector(selector, &params, &ret.as_node());
        self.add(method, selector, corrector);
    }

    /// `basic_literal?` on the initial value.
    fn simple_method_arg(&self, arg: &Node<'_>) -> bool {
        if let Some(s) = arg.as_symbol_node() {
            return !multiline_symbol(&s);
        }
        let sexp = self.eq.sexp(arg);
        let tag_end = sexp
            .iter()
            .position(|&b| b == b' ' || b == b')')
            .unwrap_or(sexp.len());
        matches!(
            &sexp[1.min(tag_end)..tag_end],
            b"str"
                | b"int"
                | b"float"
                | b"sym"
                | b"true"
                | b"false"
                | b"nil"
                | b"complex"
                | b"rational"
        )
    }

    fn block_corrector(
        &self,
        selector: (usize, usize),
        params: &[Param],
        ret: &Node<'_>,
    ) -> Option<Corrector> {
        let mut c = Corrector::new(self.src.len());
        c.replace(selector.0, selector.1, b"each_with_object".to_vec())
            .ok()?;
        self.swap(
            &mut c,
            (params[0].begin, params[0].end),
            (params[1].begin, params[1].end),
        )?;
        let l = ret.location();
        let (b, e) = (l.start() as usize, l.end() as usize);
        if self.occupies_whole_line(b, e) {
            let r = whole_lines_removal(self.src, b, e);
            c.remove(r.begin, r.end).ok()?;
        } else {
            c.remove(b, e).ok()?;
        }
        Some(c)
    }

    /// `Corrector#swap`, with each range's text as the buffer holds it
    /// (UTF-8, LF), not the raw bytes of a non-UTF-8 or CRLF file.
    fn swap(&self, c: &mut Corrector, r1: (usize, usize), r2: (usize, usize)) -> Option<()> {
        let text = |r: (usize, usize)| {
            let mut out = vec![];
            self.file.buffer_bytes(r.0, r.1, &mut out);
            out
        };
        let (t1, t2) = (text(r1), text(r2));
        if r1.1 == r2.0 {
            c.insert_before(r1.0, r1.1, t2).ok()?;
            c.remove(r2.0, r2.1).ok()
        } else if r2.1 == r1.0 {
            c.insert_before(r2.0, r2.1, t1).ok()?;
            c.remove(r1.0, r1.1).ok()
        } else {
            c.replace(r1.0, r1.1, t2).ok()?;
            c.replace(r2.0, r2.1, t1).ok()
        }
    }

    /// `whole_line_expression(node).source.strip == node.source`.
    fn occupies_whole_line(&self, b: usize, e: usize) -> bool {
        let start = self.src[..b]
            .iter()
            .rposition(|&c| c == b'\n')
            .map_or(0, |i| i + 1);
        let stop = self.src[e..]
            .iter()
            .position(|&c| c == b'\n')
            .map_or(self.src.len(), |i| e + i);
        let ws = |c: &u8| matches!(c, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' | b'\0');
        self.src[start..b].iter().all(ws) && self.src[e..stop].iter().all(ws)
    }

    fn numblock_corrector(
        &self,
        selector: (usize, usize),
        block: &BlockNode<'_>,
    ) -> Option<Corrector> {
        let mut c = Corrector::new(self.src.len());
        c.replace(selector.0, selector.1, b"each_with_object".to_vec())
            .ok()?;
        let mut f = NumberedReads { reads: vec![] };
        if let Some(body) = block.body() {
            f.visit(&body);
        }
        for (b, e, first) in f.reads {
            c.replace(
                b,
                e,
                if first {
                    b"_2".to_vec()
                } else {
                    b"_1".to_vec()
                },
            )
            .ok()?;
        }
        Some(c)
    }

    fn add(&mut self, method: &[u8], selector: (usize, usize), corrector: Option<Corrector>) {
        let method = String::from_utf8_lossy(method);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Use `each_with_object` instead of `{method}`."),
            begin: selector.0,
            end: selector.1,
            correctable: true,
            corrector,
            ..Default::default()
        });
    }
}

/// A symbol literal Parser splits into a `dsym`: one with content after a
/// newline (a line continuation in `:"..."` does not split it).
fn multiline_symbol(s: &ruby_prism::SymbolNode<'_>) -> bool {
    let v = s.location().as_slice();
    let interp = v.starts_with(b":\"");
    v.iter().enumerate().any(|(i, &b)| {
        // A newline right before the closing delimiter does not split.
        if b != b'\n' || i + 2 >= v.len() {
            return false;
        }
        if !interp {
            return true;
        }
        // Count the backslashes before the newline (`\r\n` too).
        let mut j = i;
        if j > 0 && v[j - 1] == b'\r' {
            j -= 1;
        }
        let n = v[..j].iter().rev().take_while(|&&c| c == b'\\').count();
        n % 2 == 0
    })
}

/// Whether an `lvasgn` of `name` occurs below a node.
struct AssignFinder<'n> {
    name: &'n [u8],
    in_pattern: bool,
    found: bool,
}

impl AssignFinder<'_> {
    fn hit(&mut self, name: &[u8]) {
        if name == self.name {
            self.found = true;
        }
    }

    fn visit_pattern(&mut self, node: &Node<'_>) {
        let saved = self.in_pattern;
        self.in_pattern = true;
        self.visit(node);
        self.in_pattern = saved;
    }
}

impl<'pr> Visit<'pr> for AssignFinder<'_> {
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.hit(node.name().as_slice());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.hit(node.name().as_slice());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.hit(node.name().as_slice());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.hit(node.name().as_slice());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        // In a pattern it is a `match_var`.
        if !self.in_pattern {
            self.hit(node.name().as_slice());
        }
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `match_with_lvasgn`: the captures are no `lvasgn` nodes.
        self.visit_call_node(&node.call());
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        let pattern = node.pattern();
        // A guard (`in pat if cond`) is an `if`/`unless` around the pattern.
        if let Some(g) = pattern.as_if_node() {
            self.visit(&g.predicate());
            if let Some(s) = g.statements() {
                for p in &s.body() {
                    self.visit_pattern(&p);
                }
            }
        } else if let Some(g) = pattern.as_unless_node() {
            self.visit(&g.predicate());
            if let Some(s) = g.statements() {
                for p in &s.body() {
                    self.visit_pattern(&p);
                }
            }
        } else {
            self.visit_pattern(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }

    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        let saved = self.in_pattern;
        self.in_pattern = false;
        self.visit(&node.expression());
        self.in_pattern = saved;
    }
}

/// The `_1`/`_2` reads below a numblock's body: `(begin, end, is _1)`.
struct NumberedReads {
    reads: Vec<(usize, usize, bool)>,
}

impl<'pr> Visit<'pr> for NumberedReads {
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        let l = node.location();
        match l.as_slice() {
            b"_1" => self
                .reads
                .push((l.start() as usize, l.end() as usize, true)),
            b"_2" => self
                .reads
                .push((l.start() as usize, l.end() as usize, false)),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, numblock: bool) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut c = Checker {
            file: &file,
            src: &file.raw,
            eq: ParserEq {
                src: &file.raw,
                file_path: Some(b"t.rb"),
                fold_signed_numeric: true,
                legacy_static_regexp: false,
                it_blocks: false,
                stale_heredoc_hash: false,
                transcoded: false,
                numblock: true,
            },
            numblock,
            offenses: vec![],
        };
        c.visit(&result.node());
        c.offenses
            .iter()
            .map(|o| {
                let fixed = o.corrector.as_ref().unwrap().rewrite(src.as_bytes());
                (o.message.clone(), String::from_utf8(fixed).unwrap())
            })
            .collect()
    }

    #[test]
    fn block() {
        assert_eq!(
            run("[].inject({}) { |a, e| a }\n", true),
            [(
                "Use `each_with_object` instead of `inject`.".into(),
                "[].each_with_object({}) { |e, a|  }\n".into()
            )]
        );
        assert_eq!(
            run("[1].reduce({}) do |h, i|\n  h[i] = i\n  h\nend\n", true)[0].1,
            "[1].each_with_object({}) do |i, h|\n  h[i] = i\nend\n"
        );
        assert_eq!(
            run("x.inject({}) { |a; b| a }", true)[0].1,
            "x.each_with_object({}) { |b; a|  }"
        );
    }

    #[test]
    fn numblock() {
        let src = "[]&.reduce({}) do\n  _1[_2] = 1\n  _1\nend\n";
        assert_eq!(
            run(src, true)[0].1,
            "[]&.each_with_object({}) do\n  _2[_1] = 1\n  _2\nend\n"
        );
        assert!(run(src, false).is_empty());
    }

    #[test]
    fn ignored() {
        for src in [
            "[].inject({}) { |a, e| a + e }",
            "[].inject({}) { |h| h[1] = 1; h }",
            "[].inject({}) { |a, e| }",
            "[].inject(:+)",
            "[1].inject { |a, e| a }",
            "[].reduce({}) { |m, i| m += i; m }",
            "[].reduce({}) { |m, i| m, x = 1; m }",
            "[].reduce({}) { |m, i| for m in i; end; m }",
            "array.reduce(0) { |a, e| a }",
            "array.reduce('x') { |a, e| a }",
            "array.reduce(1r) { |a, e| a }",
            "[].inject({}) { it[1] = 2; it }",
            "[].inject({}) { |(a, b), c| a }",
            "array.reduce(- 1) { |a, e| a }",
            "array.reduce(\"a\n\") { |a, e| a }",
            "array.reduce(:\"a\n\") { |a, e| a }",
        ] {
            assert!(run(src, true).is_empty(), "{src}");
        }
        for src in [
            "[].reduce({}) { |m, i| i => m; m }",
            "[].reduce({}) { |m, i| /(?<m>x)/ =~ i; m }",
            "array.reduce(\"a\nb\") { |a, e| a }",
            "array.reduce(:\"a\nb\") { |a, e| a }",
        ] {
            assert_eq!(run(src, true).len(), 1, "{src}");
        }
    }
}
