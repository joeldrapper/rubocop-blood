//! `Style/TopLevelMethodDefinition`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a `def`/`defs`, a `define_method` send
//! (any receiver, any arguments; not `csend`) and a block, numblock or itblock
//! on a `define_method` send with exactly one argument, when the node is the
//! Parser AST's root or a child of a root `begin`. Parser's root is the single
//! top-level statement, or a `begin` holding all of them when there are
//! several. A parenthesized top-level statement is a `begin` too, so
//! `(def foo; end)` alone in a file is flagged, while `((def foo; end))` and
//! `begin; def foo; end; end` (`kwbegin`) are not.
//!
//! In Prism: the program's statements when there are several; when there is
//! one, that statement, or the statements inside it when it is a
//! `ParenthesesNode`. A `define_method` `CallNode` with a `BlockNode` is the
//! block case (the send under it is never top-level); with no block or a
//! `&blk` (Parser's `block_pass` argument) it is the send case. The offense
//! is the node's whole range. Upstream does not autocorrect.

use crate::offense::{Offense, Severity};
use ruby_prism::Node;

pub const COP_NAME: &str = "Style/TopLevelMethodDefinition";
pub const COP: super::Cop = super::Cop {
    native: Some(&TopLevelMethodDefinition),
    status: super::Status::Verified,
    notes: "0 diffs (1.92.3): copdiff spec+12 real-world dirs (706 offenses), difftest repos + rubocop specs (4804); no options/autocorrect; edge file (parens/kwbegin roots, csend, block arities, numblock/itblock, endless/heredoc defs, CRLF, multibyte, __END__) at 2.7/3.4/parser_prism, with and without Enabled: true",
};

const MSG: &str = "Do not define methods at the top-level.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct TopLevelMethodDefinition;

impl super::NativeCop for TopLevelMethodDefinition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters.
        Ok(Box::new(Configured))
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node())
    }
}

/// The offenses for a program node.
fn check(program: &Node<'_>) -> Vec<Offense> {
    let Some(program) = program.as_program_node() else {
        return vec![];
    };
    let body: Vec<Node<'_>> = program.statements().body().iter().collect();
    let mut offenses = vec![];
    if let [single] = body.as_slice() {
        if let Some(paren) = single.as_parentheses_node() {
            // A root `begin` from the parentheses: its children qualify.
            if let Some(inner) = paren.body() {
                match inner.as_statements_node() {
                    Some(stmts) => {
                        for n in stmts.body().iter() {
                            visit(&n, &mut offenses);
                        }
                    }
                    None => visit(&inner, &mut offenses),
                }
            }
        } else {
            visit(single, &mut offenses);
        }
    } else {
        for n in &body {
            visit(n, &mut offenses);
        }
    }
    offenses
}

/// Checks one node that is top-level in upstream's sense.
fn visit(node: &Node<'_>, offenses: &mut Vec<Offense>) {
    let flagged = if node.as_def_node().is_some() {
        true
    } else if let Some(call) = node.as_call_node() {
        call.name().as_slice() == b"define_method"
            && !call.is_safe_navigation()
            && match call.block() {
                Some(b) if b.as_block_node().is_some() => {
                    call.arguments().map_or(0, |a| a.arguments().iter().count()) == 1
                }
                _ => true,
            }
    } else {
        false
    };
    if flagged {
        let loc = node.location();
        offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            ..Default::default()
        });
    }
}

#[cfg(test)]
mod tests {
    fn ranges(src: &str) -> Vec<(usize, usize)> {
        let parse = ruby_prism::parse(src.as_bytes());
        let mut v: Vec<_> = super::check(&parse.node())
            .into_iter()
            .map(|o| (o.begin, o.end))
            .collect();
        v.sort();
        v
    }

    #[test]
    fn style_top_level_method_definition_cases() {
        assert_eq!(ranges("def foo; end"), vec![(0, 12)]);
        assert_eq!(ranges("class A; end\ndef foo; end"), vec![(13, 25)]);
        assert_eq!(ranges("(def foo; end)"), vec![(1, 13)]);
        assert_eq!(ranges("((def foo; end))"), vec![]);
        assert_eq!(ranges("begin; def foo; end; end"), vec![]);
        assert_eq!(ranges("define_method(:a) { 1 }"), vec![(0, 23)]);
        assert_eq!(ranges("define_method(:a, :b) { 1 }"), vec![]);
        assert_eq!(ranges("define_method(:a, &b)"), vec![(0, 21)]);
        assert_eq!(ranges("x&.define_method(:a, b)"), vec![]);
        assert_eq!(ranges("x.define_method"), vec![(0, 15)]);
    }
}
