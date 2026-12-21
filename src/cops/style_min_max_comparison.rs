//! `Style/MinMaxComparison`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_if` matches a condition that is a
//! comparison `send` (`>`, `>=`, `<`, `<=` with one argument), bare or in
//! one pair of parentheses, and reports the `if` when its two branches are
//! the comparison's operands (Parser node `==`: type and children), with
//! `[lhs, rhs].max`/`.min` as message and correction.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `if` is Prism's `IfNode` (`if`, modifier `if`, `elsif`, the
//!   ternary) and `UnlessNode` (`unless`, modifier `unless`). A modifier has
//!   no else branch and a pattern guard (`in x if c`) has none either, so
//!   neither can offend.
//! * rubocop-ast's `if_branch`/`else_branch` already put an `unless`'s
//!   branches in evaluation order (`children[2]`/`children[1]`), and
//!   upstream swaps them once more for `unless?`: for an `UnlessNode` the
//!   branches compared as `if_branch`/`else_branch` are its `else` body and
//!   its own body.
//! * A branch is Parser's body node: its one statement, or a `begin` of its
//!   statements (`util::ParserEq` serializes parentheses the same way).
//! * The condition: a `CallNode` named as a comparison operator, without
//!   `&.` (`csend`) or a literal block (Parser's `block`), with exactly one
//!   Parser argument (a `&blk` counts); or a `ParenthesesNode` holding just
//!   such a call (Parser's `(begin (send ...))`).
//! * The offense is the `if` node; an `elsif` one runs, as Parser's
//!   `condition_map` has it, from its keyword to the end of its else branch
//!   (the else body, or a nested `elsif`'s own such range).
//!
//! Correction (`autocorrect`): an `elsif` loses everything from its keyword
//! (the parent's `loc.else`) to its own `else`, and its else branch becomes
//! the replacement; any other `if` is replaced whole. Only `replace`/
//! `remove`, so the correction is `edits`. Replacement and message text are
//! the operands' buffer source (CRLF as LF, re-encoded to UTF-8).

use super::nodes::Kind;
use super::util::{ParserEq, literal_block, offense, parser_args};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ElseNode, IfNode, Node, StatementsNode, UnlessNode};

pub const COP_NAME: &str = "Style/MinMaxComparison";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MinMaxComparison),
    notes: "no own options; 0 diffs: spec corpus (14), 5 repos default (13), src repos with \
            AutoCorrect false/Severity/parser_prism/TargetRubyVersion 2.7+3.4 variants, edge \
            files (CRLF, BOM, ISO-8859-1, heredocs, elsif, unless, nested); autocorrect -a/-A \
            on spec corpus, rails, mastodon, sinatra, edge files and config variants",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MinMaxComparison;

struct Configured;

impl super::NativeCop for MinMaxComparison {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let enc = file.source.encoding();
        let mut c = Checker {
            source: file.source,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: file.config.parser_engine() == "parser_whitequark",
                // Node `==` compares children after Parser's dedent.
                stale_heredoc_hash: false,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_if_node() {
                let shape = c.if_shape(&node);
                c.on_if(shape);
            } else if let Some(node) = node.as_unless_node() {
                let shape = c.unless_shape(&node);
                c.on_if(shape);
            }
        }
        c.offenses
    }
}

/// A Parser branch node: its Parser serialization and byte range.
struct Branch {
    sexp: Vec<u8>,
    begin: usize,
    end: usize,
}

/// The `if` node being checked, as `on_if` sees it.
struct IfShape<'pr> {
    condition: Node<'pr>,
    /// `if_branch`/`else_branch` after upstream's `unless?` swap.
    if_branch: Option<Branch>,
    else_branch: Option<Branch>,
    /// Offense range (`node`'s expression).
    begin: usize,
    end: usize,
    /// For an `elsif`: its keyword and its `else` keyword (`loc.else`).
    elsif: Option<(usize, usize)>,
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// A body of statements as Parser's branch node.
    fn body(&self, stmts: Option<StatementsNode<'_>>) -> Option<Branch> {
        let stmts = stmts?;
        let body: Vec<Node<'_>> = stmts.body().iter().collect();
        let loc = stmts.location();
        let sexp = match body.as_slice() {
            [] => return None,
            [one] => self.eq.sexp(one),
            many => {
                let mut out = b"(begin".to_vec();
                for n in many {
                    out.push(b' ');
                    out.extend(self.eq.sexp(n));
                }
                out.push(b')');
                out
            }
        };
        Some(Branch {
            sexp,
            begin: loc.start() as usize,
            end: loc.end() as usize,
        })
    }

    /// The else branch of an `IfNode`: the `else` body or a nested `elsif`.
    fn if_subsequent(&self, sub: Option<Node<'_>>) -> Option<Branch> {
        let sub = sub?;
        if let Some(e) = sub.as_else_node() {
            return self.body(e.statements());
        }
        let elsif = sub.as_if_node()?;
        Some(Branch {
            sexp: self.eq.sexp(&sub),
            begin: elsif.location().start() as usize,
            end: elsif_end(&elsif),
        })
    }

    fn if_shape<'pr>(&self, node: &IfNode<'pr>) -> IfShape<'pr> {
        let keyword = node.if_keyword_loc();
        let is_elsif = keyword.as_ref().is_some_and(|k| k.as_slice() == b"elsif");
        let loc = node.location();
        let begin = match (&keyword, is_elsif) {
            (Some(k), true) => k.start() as usize,
            _ => loc.start() as usize,
        };
        let (end, elsif) = if is_elsif {
            let else_kw = match node.subsequent() {
                Some(s) => match s.as_else_node() {
                    Some(e) => e.else_keyword_loc().start() as usize,
                    None => s.location().start() as usize,
                },
                None => usize::MAX,
            };
            (elsif_end(node), Some((begin, else_kw)))
        } else {
            (loc.end() as usize, None)
        };
        IfShape {
            condition: node.predicate(),
            if_branch: self.body(node.statements()),
            else_branch: self.if_subsequent(node.subsequent()),
            begin,
            end,
            elsif,
        }
    }

    fn unless_shape<'pr>(&self, node: &UnlessNode<'pr>) -> IfShape<'pr> {
        let loc = node.location();
        // rubocop-ast's `if_branch` is the `unless` body; upstream swaps.
        IfShape {
            condition: node.predicate(),
            if_branch: self.body(
                node.else_clause()
                    .and_then(|e: ElseNode<'_>| e.statements()),
            ),
            else_branch: self.body(node.statements()),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            elsif: None,
        }
    }

    /// `on_if`.
    fn on_if(&mut self, shape: IfShape<'_>) {
        let Some((operator, lhs, rhs)) = comparison_condition(&shape.condition) else {
            return;
        };
        let lhs_sexp = self.eq.sexp(&lhs);
        let rhs_sexp = self.eq.sexp(&rhs);
        let Some(preferred) = preferred_method(
            operator,
            &lhs_sexp,
            &rhs_sexp,
            shape.if_branch.as_ref(),
            shape.else_branch.as_ref(),
        ) else {
            return;
        };

        let src = self.source;
        let (l, r) = (lhs.location(), rhs.location());
        let (lb, le) = (l.start() as usize, l.end() as usize);
        let (rb, re) = (r.start() as usize, r.end() as usize);
        let message = format!(
            "Use `[{}, {}].{preferred}` instead.",
            src.text(lb, le),
            src.text(rb, re)
        );
        let mut replacement = b"[".to_vec();
        src.buffer_bytes(lb, le, &mut replacement);
        replacement.extend_from_slice(b", ");
        src.buffer_bytes(rb, re, &mut replacement);
        replacement.extend_from_slice(b"].");
        replacement.extend_from_slice(preferred.as_bytes());

        // `autocorrect`.
        let edits = match (shape.elsif, &shape.else_branch) {
            (Some((keyword, else_kw)), Some(else_branch)) => vec![
                edit(keyword, else_kw, vec![]),
                edit(else_branch.begin, else_branch.end, replacement),
            ],
            _ => vec![edit(shape.begin, shape.end, replacement)],
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            shape.begin,
            shape.end,
            Some(edits),
        ));
    }
}

fn edit(begin: usize, end: usize, replacement: Vec<u8>) -> Edit {
    Edit {
        begin,
        end,
        replacement,
        replacement_json: None,
    }
}

/// Parser's expression end for an `elsif` (`condition_map` without an
/// `end` token): its else branch, else `else`, else its body, else `then`,
/// else its condition.
fn elsif_end(node: &IfNode<'_>) -> usize {
    match node.subsequent() {
        Some(s) => {
            if let Some(e) = s.as_else_node() {
                match e.statements() {
                    Some(st) => st.location().end() as usize,
                    None => e.else_keyword_loc().end() as usize,
                }
            } else if let Some(i) = s.as_if_node() {
                elsif_end(&i)
            } else {
                s.location().end() as usize
            }
        }
        None => match (node.statements(), node.then_keyword_loc()) {
            (Some(st), _) => st.location().end() as usize,
            (None, Some(t)) => t.end() as usize,
            (None, None) => node.predicate().location().end() as usize,
        },
    }
}

/// `comparison_condition`: `(send $_ $COMPARISON_OPERATORS $_)`, bare or as
/// the only child of a `begin`. Returns the operator, lhs and rhs.
fn comparison_condition<'pr>(cond: &Node<'pr>) -> Option<(&'static str, Node<'pr>, Node<'pr>)> {
    if let Some(p) = cond.as_parentheses_node() {
        let body = p.body()?;
        let inner = match body.as_statements_node() {
            Some(s) => {
                let mut it = s.body().iter();
                let only = it.next()?;
                if it.next().is_some() {
                    return None;
                }
                only
            }
            None => body,
        };
        return comparison_send(&inner);
    }
    comparison_send(cond)
}

fn comparison_send<'pr>(node: &Node<'pr>) -> Option<(&'static str, Node<'pr>, Node<'pr>)> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || literal_block(&call).is_some() {
        return None;
    }
    let operator = match call.name().as_slice() {
        b">" => ">",
        b">=" => ">=",
        b"<" => "<",
        b"<=" => "<=",
        _ => return None,
    };
    let lhs = call.receiver()?;
    let mut args = parser_args(call.arguments(), call.block()).into_iter();
    let rhs = args.next()?;
    if args.next().is_some() {
        return None;
    }
    Some((operator, lhs, rhs))
}

/// `preferred_method`.
fn preferred_method(
    operator: &str,
    lhs: &[u8],
    rhs: &[u8],
    if_branch: Option<&Branch>,
    else_branch: Option<&Branch>,
) -> Option<&'static str> {
    let eq = |side: &[u8], branch: Option<&Branch>| branch.is_some_and(|b| b.sexp == side);
    let greater = matches!(operator, ">" | ">=");
    if eq(lhs, if_branch) && eq(rhs, else_branch) {
        Some(if greater { "max" } else { "min" })
    } else if eq(lhs, else_branch) && eq(rhs, if_branch) {
        Some(if greater { "min" } else { "max" })
    } else {
        None
    }
}
