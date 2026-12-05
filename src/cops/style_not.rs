//! `Style/Not`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send` whose `prefix_not?` holds:
//! method `!` with a receiver, written with the `not` keyword. In Prism that
//! is a `CallNode` named `!` whose `message_loc` is `not` (`not()` has a
//! `ParenthesesNode` receiver, Parser's empty `begin`). The offense is the
//! `not`; the correction replaces `not` and the spaces and newlines after
//! it (`range_with_surrounding_space(side: :right)`) by `!`, and depends on
//! the receiver as Parser sees it:
//!
//! * a `send` (not `csend`, not a call with a literal block, not
//!   `match_with_lvasgn`) of a comparison: the `not` goes and the selector is
//!   replaced by the opposite operator;
//! * `and`/`or` (also `&&`/`||`), a `send` that is a binary operation (an
//!   operator method whose selector is not at its start, so `a[1]`,
//!   `a.+(b)` and `a.!` count) or `~x`, a ternary, a range or flip-flop
//!   (Parser's `check_condition` turns `not 1..2` into a flip-flop; Prism
//!   does too), an assignment (`*asgn`, `masgn`, `op_asgn`, `or_asgn`,
//!   `and_asgn`, and a `send`/`csend` setter, since rubocop-ast aliases
//!   `MethodDispatchNode#assignment?` to `setter_method?`: `a.b = 1`,
//!   `a&.b = 1`): `!(` and a `)` after the whole `not` call;
//! * anything else: `!`.
//!
//! `not(x)` (no space) has `x` itself as its receiver in both ASTs, so
//! `not(a && b)` becomes `!((a && b))` and `not(a == b)` becomes `(a != b)`;
//! `not (x)` has a `begin`/`ParenthesesNode` receiver.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/Not";

const MSG: &str = "Use `!` instead of `not`.";

pub const COP: super::Cop = super::Cop {
    native: Some(&Not),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 repos src/default, -a/-A on both; scratch edge cases under Ruby 2.7 (Parser) and 3.4 (Prism translation): explicit setter calls (`a.b=(1)`), index/attr/const/op assignments, `a.!`/`a.~`/`a.[](1)` (binary by selector position), csend and literal-block receivers, `match_with_lvasgn`, `not(x)` vs `not (x)`, `not not a`, CRLF, comment or `\\` after `not`",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct Not;

impl super::NativeCop for Not {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity`, `AutoCorrect` and
        // `Safe`/`SafeAutoCorrect` are applied by the runner.
        Ok(Box::new(Configured {
            engine: super::style_redundant_self_assignment::parser_eq::Engine::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    engine: super::style_redundant_self_assignment::parser_eq::Engine,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        check(
            &file.source.raw,
            &file.parse.node(),
            self.engine,
            file.path.as_os_str().as_bytes(),
        )
    }
}

/// Runs the cop over one parsed file of `raw` bytes.
pub fn check(
    raw: &[u8],
    root: &Node<'_>,
    engine: super::style_redundant_self_assignment::parser_eq::Engine,
    path: &[u8],
) -> Vec<Offense> {
    let mut v = Checker {
        raw,
        engine,
        path,
        out: vec![],
    };
    v.visit(root);
    v.out
}

struct Checker<'a> {
    raw: &'a [u8],
    engine: super::style_redundant_self_assignment::parser_eq::Engine,
    path: &'a [u8],
    out: Vec<Offense>,
}

/// `OPPOSITE_METHODS`.
fn opposite(name: &[u8]) -> Option<&'static str> {
    Some(match name {
        b"==" => "!=",
        b"!=" => "==",
        b"<=" => ">",
        b">" => "<=",
        b"<" => ">=",
        b">=" => "<",
        _ => return None,
    })
}

/// `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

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
    /// Whether the call is a Parser `send` node.
    fn is_send(&self, call: &CallNode<'_>) -> bool {
        if call.is_safe_navigation() || call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return false;
        }
        // `match_op`: `/re/ =~ x` is a `match_with_lvasgn`.
        if call.name().as_slice() == b"=~"
            && call.call_operator_loc().is_none()
            && call.receiver().is_some_and(|r| {
                r.as_regular_expression_node().is_some()
                    || r.as_interpolated_regular_expression_node().is_some()
            })
        {
            use super::style_redundant_self_assignment::parser_eq;
            let o = parser_eq::Options {
                source: self.raw,
                path: self.path,
                engine: self.engine,
                forwarding: 0,
            };
            return parser_eq::lower(&o, &call.as_node()).ty() != Some("match_with_lvasgn");
        }
        true
    }

    /// `opposite_method?`: the opposite operator and the selector to replace.
    fn opposite_method<'pr>(
        &self,
        child: &Node<'pr>,
    ) -> Option<(&'static str, ruby_prism::Location<'pr>)> {
        let call = child.as_call_node()?;
        if !self.is_send(&call) {
            return None;
        }
        let op = opposite(call.name().as_slice())?;
        Some((op, call.message_loc()?))
    }

    /// `operator_method_requiring_parens?`.
    fn operator_requiring_parens(&self, call: &CallNode<'_>) -> bool {
        if !self.is_send(call) {
            return false;
        }
        let Some(sel) = call.message_loc() else {
            return false;
        };
        let name = call.name().as_slice();
        if !OPERATOR_METHODS.contains(&name) {
            return false;
        }
        let binary = call.location().start() != sel.start();
        binary || name == b"~"
    }

    /// `requires_parens?`.
    fn requires_parens(&self, child: &Node<'_>) -> bool {
        match child {
            Node::AndNode { .. } | Node::OrNode { .. } => true,
            Node::CallNode { .. } => {
                let call = child.as_call_node().unwrap();
                // `assignment?` is `MethodDispatchNode#setter_method?` on a
                // `send`/`csend`: an `operator` (`=`) location, i.e. an
                // attribute or index write (`a.b = 1`, `a&.b = 1`).
                self.operator_requiring_parens(&call) || call.equal_loc().is_some()
            }
            Node::IfNode { .. } => child.as_if_node().unwrap().if_keyword_loc().is_none(),
            Node::RangeNode { .. } | Node::FlipFlopNode { .. } => true,
            Node::LocalVariableWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::MultiWriteNode { .. } => true,
            _ => false,
        }
    }

    fn check_call(&mut self, node: &CallNode<'_>) {
        // `prefix_not?`
        if node.name().as_slice() != b"!" {
            return;
        }
        let (Some(sel), Some(recv)) = (node.message_loc(), node.receiver()) else {
            return;
        };
        if sel.as_slice() != b"not" {
            return;
        }
        let (sb, se) = (sel.start() as usize, sel.end() as usize);
        let re = space_right(self.raw, se);
        let mut c = Corrector::new(self.raw.len());
        let ok = (|| {
            if let Some((op, csel)) = self.opposite_method(&recv) {
                c.remove(sb, re)?;
                c.replace(csel.start() as usize, csel.end() as usize, op)
            } else if self.requires_parens(&recv) {
                c.replace(sb, re, "!(")?;
                let end = node.location().end() as usize;
                c.insert_after(end, end, ")")
            } else {
                c.replace(sb, re, "!")
            }
        })()
        .is_ok();
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            sb,
            se,
            None,
        );
        if ok {
            o.correctable = true;
            o.corrector = Some(c);
        }
        self.out.push(o);
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cops::style_redundant_self_assignment::parser_eq::Engine;

    fn run(src: &str) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(
            src.as_bytes(),
            &result.node(),
            Engine::Translation { it_blocks: false },
            b"/x/t.rb",
        )
    }

    /// The source corrected by the first offense, and the offense's text.
    fn corrected(src: &str) -> (String, String) {
        let offs = run(src);
        let o = &offs[0];
        let c = o.corrector.as_ref().unwrap();
        (
            String::from_utf8(c.rewrite(src.as_bytes())).unwrap(),
            src[o.begin..o.end].to_string(),
        )
    }

    #[test]
    fn spec_cases() {
        for (src, want) in [
            ("not test", "!test"),
            ("x = 10 if not y", "x = 10 if !y"),
            ("not(test)", "!(test)"),
            ("not x < y", "x >= y"),
            ("not a >> b", "!(a >> b)"),
            ("not a ? b : c", "!(a ? b : c)"),
            ("not a && b", "!(a && b)"),
            ("x if not 1..5", "x if !(1..5)"),
            ("x if not a = 5", "x if !(a = 5)"),
            ("not a || b", "!(a || b)"),
            ("x = (not ~a)", "x = (!(~a))"),
            ("not (~a).zero?", "!(~a).zero?"),
        ] {
            assert_eq!(
                corrected(src),
                (want.to_string(), "not".to_string()),
                "{src}"
            );
        }
    }

    #[test]
    fn receivers() {
        for (src, want) in [
            ("not(a && b)", "!((a && b))"),
            ("not(a == b)", "(a != b)"),
            ("not (a == b)", "!(a == b)"),
            ("not()", "!()"),
            ("not a[1]", "!(a[1])"),
            ("not a.+(b)", "!(a.+(b))"),
            ("not a&.==(b)", "!a&.==(b)"),
            ("not a.==(b) { }", "!a.==(b) { }"),
            ("not /x/ =~ y", "!/x/ =~ y"),
            ("not x =~ y", "!(x =~ y)"),
            ("not -a", "!-a"),
            ("not a += 1", "!(a += 1)"),
            ("not a.b = 1", "!(a.b = 1)"),
            ("not a&.b = 1", "!(a&.b = 1)"),
            ("not a.b=(1)", "!(a.b=(1))"),
            ("not \n\n  x", "!  x"),
            ("not \r\n x", "! x"),
        ] {
            assert_eq!(corrected(src).0, want, "{src}");
        }
        assert!(run("!x").is_empty());
        assert!(run("x.!").is_empty());
    }
}
