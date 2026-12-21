//! `Style/HashLikeCase`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_case` first checks `MinBranchesCount`
//! (the number of `when` branches), then matches
//! `(case _ (when ${str_type? sym_type?} $[!nil? recursive_basic_literal?])+ nil?)`
//! and reports the whole `case` when the conditions all have one Parser type
//! and the bodies all have one Parser type.
//!
//! * Each `when` has exactly one condition, a Parser `str` (`__FILE__`
//!   included; a literal spanning source lines is a `dstr`) or `sym` (a
//!   quoted symbol spanning lines is a `dsym`).
//! * Each body is present: one statement, or several (a Parser `begin`).
//! * No `else`, or an empty one (Parser's `else` child is then `nil`).
//! * `recursive_basic_literal?` is replayed over Prism with Parser's types
//!   (see [`literal::recursive_basic_literal`]); body types are Parser types
//!   (`str`/`dstr`, `begin` for parentheses or several statements, `send`
//!   for an operator call, a signed numeric under parser_whitequark, ...).
//! * `MinBranchesCount` must be a positive integer (`nil`/`false` mean 3);
//!   anything else upstream raises on, so it runs in the bridge.

use super::nodes::{Kind, NodeIndex};
use super::util::offense;
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use ruby_prism::{CaseNode, Node};

pub const COP_NAME: &str = "Style/HashLikeCase";
const MSG: &str = "Consider replacing `case-when` with a hash lookup.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashLikeCase),
    notes: "0 diffs: spec corpus, 10 corpus dirs (src + default), MinBranchesCount 1/2/3/4/10/nil/false/0x2/1_0 and invalid values (0, -1, 2.0, true, '3': bridge, as upstream raises) on edge files + 2 repos, TargetRubyVersion 2.7/3.3/3.4 (Parser vs Prism translation: signed numerics `- 1`, `+3.0`, `- 2i`), str/dstr/sym/dsym conditions and bodies (multi-line, adjacent, heredocs, `__FILE__`, `?a`, `%s`, line continuations), composite and operator bodies (`!`/`not`, `==`/`<=>`/`*`, `&.`, literal blocks, `and`/`or`, ranges, regexp/xstr/dsym interpolation, splats, `**`, shorthand hash), empty/comment-only/`nil` else, numbered params/`it`/safe navigation, disable directives, CRLF, BOM, tabs, multibyte, `__END__`, Shift_JIS/ISO-8859-1/binary; no autocorrect upstream",
};

pub struct HashLikeCase;

struct Cfg {
    min_branches: usize,
}

impl super::NativeCop for HashLikeCase {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let min_branches = match cop_config.get("MinBranchesCount") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => 3,
            Some(Value::Int(i)) if *i > 0 => *i as usize,
            Some(v) => return Err(format!("MinBranchesCount: {v:?}")),
        };
        Ok(Box::new(Cfg { min_branches }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor {
            src: &file.source.raw,
            fold: file.config.parser_engine() == "parser_whitequark",
            min_branches: self.min_branches,
            offenses: vec![],
        };
        v.run(file.nodes());
        v.offenses
    }
}

struct Visitor<'a> {
    src: &'a [u8],
    fold: bool,
    min_branches: usize,
    offenses: Vec<Offense>,
}

impl Visitor<'_> {
    fn run(&mut self, nodes: &NodeIndex<'_>) {
        for (_, n) in nodes.of(Kind::CaseNode) {
            self.on_case(&n.as_case_node().unwrap());
        }
    }

    fn on_case(&mut self, node: &CaseNode<'_>) {
        let whens = node.conditions();
        if whens.iter().count() < self.min_branches {
            return;
        }
        if node.else_clause().is_some_and(|e| e.statements().is_some()) {
            return;
        }
        let mut cond_types = vec![];
        let mut body_types = vec![];
        for w in &whens {
            let Some(w) = w.as_when_node() else {
                return;
            };
            let conds = w.conditions();
            if conds.iter().count() != 1 {
                return;
            }
            let cond = conds.iter().next().expect("one condition");
            let ct = literal::parser_type(self.src, &cond, self.fold);
            if ct != "str" && ct != "sym" {
                return;
            }
            let Some(stmts) = w.statements() else {
                return;
            };
            let body: Vec<Node<'_>> = stmts.body().iter().collect();
            let bt = match body.as_slice() {
                [] => return,
                [one] => {
                    if !literal::recursive_basic_literal(one, self.fold) {
                        return;
                    }
                    literal::parser_type(self.src, one, self.fold)
                }
                many => {
                    if !many
                        .iter()
                        .all(|n| literal::recursive_basic_literal(n, self.fold))
                    {
                        return;
                    }
                    "begin"
                }
            };
            cond_types.push(ct);
            body_types.push(bt);
        }
        let same = |t: &[&str]| t.iter().all(|x| *x == t[0]);
        if cond_types.is_empty() || !same(&cond_types) || !same(&body_types) {
            return;
        }
        let l = node.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.into(),
            l.start() as usize,
            l.end() as usize,
            None,
        ));
    }
}

/// rubocop-ast's `recursive_basic_literal?` and Parser node types over
/// Prism.
pub mod literal {
    use super::super::util::{literal_block, parser_args, parser_sexp, signed_numeric};
    use ruby_prism::{Node, NodeList};

    /// `Node#recursive_basic_literal?`: a `send` (no safe navigation, no
    /// literal block) of a comparison operator, `*`, `!` or `<=>` with
    /// literal receiver and arguments; `and`/`or`, `begin` (parentheses,
    /// `#{}`), `pair` and the composite literals (`dstr`, `dsym`, `xstr`,
    /// `regexp`, `array`, `hash`, ranges) whose children all are; the basic
    /// literals (`str`, `sym`, `int`, `float`, `rational`, `complex`,
    /// `true`, `false`, `nil`; `__FILE__`/`__LINE__` are `str`/`int`; under
    /// parser_whitequark (`fold`) a sign before a numeric literal, `- 1`, is
    /// part of it).
    pub fn recursive_basic_literal(node: &Node<'_>, fold: bool) -> bool {
        const METHODS: &[&[u8]] = &[
            b"==", b"===", b"!=", b"<=", b">=", b">", b"<", b"*", b"!", b"<=>",
        ];
        let all = |list: NodeList<'_>| list.iter().all(|n| recursive_basic_literal(&n, fold));
        let parts = |list: NodeList<'_>| {
            list.iter().all(|p| {
                if p.as_string_node().is_some() {
                    true
                } else if let Some(e) = p.as_embedded_statements_node() {
                    e.statements().is_none_or(|s| all(s.body()))
                } else {
                    // `#@a` is the variable itself.
                    p.as_embedded_variable_node().is_none() && recursive_basic_literal(&p, fold)
                }
            })
        };
        if let Some(c) = node.as_call_node() {
            if fold && signed_numeric(&c).is_some() {
                return true;
            }
            literal_block(&c).is_none()
                && !c.is_safe_navigation()
                && METHODS.contains(&c.name().as_slice())
                && c.receiver()
                    .is_some_and(|r| recursive_basic_literal(&r, fold))
                && parser_args(c.arguments(), c.block())
                    .iter()
                    .all(|a| recursive_basic_literal(a, fold))
        } else if let Some(n) = node.as_and_node() {
            recursive_basic_literal(&n.left(), fold) && recursive_basic_literal(&n.right(), fold)
        } else if let Some(n) = node.as_or_node() {
            recursive_basic_literal(&n.left(), fold) && recursive_basic_literal(&n.right(), fold)
        } else if let Some(n) = node.as_interpolated_string_node() {
            parts(n.parts())
        } else if let Some(n) = node.as_interpolated_symbol_node() {
            parts(n.parts())
        } else if let Some(n) = node.as_interpolated_x_string_node() {
            parts(n.parts())
        } else if let Some(n) = node.as_interpolated_regular_expression_node() {
            parts(n.parts())
        } else if let Some(n) = node.as_array_node() {
            all(n.elements())
        } else if let Some(n) = node.as_hash_node() {
            all(n.elements())
        } else if let Some(n) = node.as_keyword_hash_node() {
            all(n.elements())
        } else if let Some(n) = node.as_assoc_node() {
            recursive_basic_literal(&n.key(), fold) && recursive_basic_literal(&n.value(), fold)
        } else if let Some(n) = node.as_range_node() {
            n.left().is_none_or(|l| recursive_basic_literal(&l, fold))
                && n.right().is_none_or(|r| recursive_basic_literal(&r, fold))
        } else if let Some(n) = node.as_parentheses_node() {
            n.body().is_none_or(|b| match b.as_statements_node() {
                Some(s) => all(s.body()),
                None => recursive_basic_literal(&b, fold),
            })
        } else {
            node.as_string_node().is_some()
                || node.as_x_string_node().is_some()
                || node.as_regular_expression_node().is_some()
                || node.as_symbol_node().is_some()
                || node.as_integer_node().is_some()
                || node.as_float_node().is_some()
                || node.as_rational_node().is_some()
                || node.as_imaginary_node().is_some()
                || node.as_true_node().is_some()
                || node.as_false_node().is_some()
                || node.as_nil_node().is_some()
                || node.as_source_file_node().is_some()
                || node.as_source_line_node().is_some()
        }
    }

    /// The Parser type of `node`, for the nodes `recursive_basic_literal`
    /// accepts (`"?"` for others). `fold` as there.
    pub fn parser_type(src: &[u8], node: &Node<'_>, fold: bool) -> &'static str {
        if node.as_string_node().is_some() {
            if parser_sexp(src, node).starts_with(b"(dstr") {
                "dstr"
            } else {
                "str"
            }
        } else if node.as_source_file_node().is_some() {
            "str"
        } else if node.as_interpolated_string_node().is_some() {
            "dstr"
        } else if let Some(s) = node.as_symbol_node() {
            if symbol_splits(&s) { "dsym" } else { "sym" }
        } else if node.as_interpolated_symbol_node().is_some() {
            "dsym"
        } else if node.as_x_string_node().is_some()
            || node.as_interpolated_x_string_node().is_some()
        {
            "xstr"
        } else if node.as_regular_expression_node().is_some()
            || node.as_interpolated_regular_expression_node().is_some()
        {
            "regexp"
        } else if node.as_integer_node().is_some() || node.as_source_line_node().is_some() {
            "int"
        } else if node.as_float_node().is_some() {
            "float"
        } else if node.as_rational_node().is_some() {
            "rational"
        } else if node.as_imaginary_node().is_some() {
            "complex"
        } else if node.as_true_node().is_some() {
            "true"
        } else if node.as_false_node().is_some() {
            "false"
        } else if node.as_nil_node().is_some() {
            "nil"
        } else if node.as_array_node().is_some() {
            "array"
        } else if node.as_hash_node().is_some() || node.as_keyword_hash_node().is_some() {
            "hash"
        } else if node.as_assoc_node().is_some() {
            "pair"
        } else if let Some(r) = node.as_range_node() {
            if r.is_exclude_end() {
                "erange"
            } else {
                "irange"
            }
        } else if node.as_parentheses_node().is_some() {
            "begin"
        } else if node.as_and_node().is_some() {
            "and"
        } else if node.as_or_node().is_some() {
            "or"
        } else if let Some(c) = node.as_call_node() {
            match signed_numeric(&c).filter(|_| fold) {
                Some(n) => parser_type(src, &n, fold),
                None if literal_block(&c).is_some() => "block",
                None if c.is_safe_navigation() => "csend",
                None => "send",
            }
        } else {
            "?"
        }
    }

    /// A quoted symbol (`:"..."`, `:'...'`, `%s(...)`) whose content spans
    /// source lines: Parser makes it a `dsym` of one `str` per line (a line
    /// continuation `\` in `:"..."` does not split).
    fn symbol_splits(s: &ruby_prism::SymbolNode<'_>) -> bool {
        let Some(open) = s.opening_loc().map(|l| l.as_slice()) else {
            return false;
        };
        let plain = open.starts_with(b":'") || open.starts_with(b"%s");
        if !(plain || open.starts_with(b":\"")) {
            return false;
        }
        let content = s.content_loc().as_slice();
        let mut backslashes = 0;
        for (i, &b) in content.iter().enumerate() {
            if b == b'\n' && i + 1 < content.len() && (plain || backslashes % 2 == 0) {
                return true;
            }
            backslashes = if b == b'\\' { backslashes + 1 } else { 0 };
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, min: usize, fold: bool) -> usize {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut v = Visitor {
            src: src.as_bytes(),
            fold,
            min_branches: min,
            offenses: vec![],
        };
        v.run(&NodeIndex::build(&result.node()));
        v.offenses.len()
    }

    #[test]
    fn matches() {
        assert_eq!(
            run("case x\nwhen 'a'\n  'A'\nwhen 'b'\n  'B'\nend", 2, true),
            1
        );
        assert_eq!(
            run("case x\nwhen :a then 1\nwhen :b then 2\nend", 2, true),
            1
        );
        assert_eq!(
            run("case\nwhen :a then 1\nwhen :b then 2\nelse\nend", 2, true),
            1
        );
        assert_eq!(
            run("case x\nwhen :a then 1; 2\nwhen :b then (3)\nend", 2, true),
            1
        );
        assert_eq!(
            run("case x\nwhen :a then - 1\nwhen :b then 2\nend", 2, true),
            1
        );
        assert_eq!(
            run(
                "case x\nwhen :a then !()\nwhen :b then 1 == 2\nend",
                2,
                true
            ),
            1
        );
    }

    #[test]
    fn no_match() {
        assert_eq!(
            run("case x\nwhen 'a'\n  'A'\nwhen 'b'\n  'B'\nend", 3, true),
            0
        );
        assert_eq!(
            run("case x\nwhen :a then 1\nwhen 'b' then 2\nend", 2, true),
            0
        );
        assert_eq!(
            run(
                "case x\nwhen :a then 1\nwhen :b then 2\nelse 3\nend",
                2,
                true
            ),
            0
        );
        assert_eq!(
            run("case x\nwhen :a then - 1\nwhen :b then 2\nend", 2, false),
            0
        );
        assert_eq!(
            run(
                "case x\nwhen :a then 'a'\nwhen :b then \"b\nc\"\nend",
                2,
                true
            ),
            0
        );
        assert_eq!(
            run("case x\nwhen :a, :c then 1\nwhen :b then 2\nend", 2, true),
            0
        );
        assert_eq!(run("case x\nwhen :a\nwhen :b then 2\nend", 2, true), 0);
        assert_eq!(
            run(
                "case x\nwhen :\"a\nb\" then 1\nwhen :b then 2\nend",
                2,
                true
            ),
            0
        );
        assert_eq!(
            run("case x\nwhen :a then y\nwhen :b then z\nend", 2, true),
            0
        );
    }
}
