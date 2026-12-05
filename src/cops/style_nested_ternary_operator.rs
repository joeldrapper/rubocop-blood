//! `Style/NestedTernaryOperator`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` for every ternary in pre-order and
//! reports each of its ternary descendants (pre-order, a range reported
//! before is skipped by `add_offense`). The corrector block runs only when
//! none of the offense's lines is disabled (`enabled_lines?`); it corrects
//! the *outer* ternary unless that one lies within an ignored node
//! (`part_of_ignored_node?`, by range) or has a heredoc descendant, and then
//! ignores the outer ternary.
//! So only the first enabled offense of each outer ternary is correctable.
//!
//! The correction replaces `?` and `:` with their surrounding whitespace
//! (`range_with_surrounding_space(whitespace: true)`: every `\s` on both
//! sides) by `"\n"` and `"\nelse\n"`, removes the parentheses of a
//! parenthesized `if` branch, and wraps the ternary in `if `/`\nend`, or in
//! `(if `/`\nend)` in a "modifier position": the value of
//! `return`/`break`/`next`, the receiver of an unparenthesized `not`, or the
//! first argument of an unparenthesized `send`/`csend`/`super`/`yield`/
//! `defined?`. Parser's index calls are plain `send`s here (`foo[T]`,
//! `foo[T] = v`, `foo[T] += v`, a `foo[T]` multiple-assignment target), and
//! their `]` is not a `)`, so a ternary as their first index counts too;
//! so does the value of a setter (`foo.bar = T`).

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BreakNode, CallNode, DefinedNode, IfNode, IndexAndWriteNode, IndexOperatorWriteNode,
    IndexOrWriteNode, IndexTargetNode, InterpolatedStringNode, InterpolatedXStringNode, Location,
    NextNode, Node, ReturnNode, StringNode, SuperNode, Visit, XStringNode, YieldNode,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/NestedTernaryOperator";

const MSG: &str = "Ternary operators must not be nested. Prefer `if` or `else` constructs instead.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NestedTernaryOperator),
    notes: "no options; 0 diffs: spec corpus (16), stress file (34), real repos src+default \
            (656), autocorrect -a/-A on rails/mastodon/discourse and -A on the spec corpus; \
            only the first enabled offense per outer ternary corrects (`ignore_node` in the \
            corrector block), as upstream",
};

pub struct NestedTernaryOperator;

struct Configured;

impl super::NativeCop for NestedTernaryOperator {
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

/// One ternary, as `on_if` and `autocorrect` see it.
struct Ternary {
    begin: usize,
    end: usize,
    question: (usize, usize),
    colon: (usize, usize),
    /// The `(`/`)` of a parenthesized `if` branch.
    parens: Option<((usize, usize), (usize, usize))>,
    /// Indexes (into the pre-order list) of the ternaries below this one.
    descendants: Vec<usize>,
    heredoc: bool,
}

struct Collector {
    ternaries: Vec<Ternary>,
    /// Ternaries currently being walked (indexes).
    open: Vec<usize>,
    /// Ranges of ternaries in a modifier position.
    modifier: HashSet<(usize, usize)>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn ternary<'pr>(node: &Node<'pr>) -> Option<IfNode<'pr>> {
    let n = node.as_if_node()?;
    if n.if_keyword_loc().is_some() {
        return None;
    }
    n.then_keyword_loc().filter(|q| q.as_slice() == b"?")?;
    Some(n)
}

fn is_heredoc(opening: Option<Location<'_>>) -> bool {
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

impl Collector {
    /// Marks `node` when it is a ternary (it is then in a modifier position).
    fn mark(&mut self, node: Option<Node<'_>>) {
        if let Some(n) = node
            && ternary(&n).is_some()
        {
            self.modifier.insert(range(&n.location()));
        }
    }

    fn first_arg<'pr>(args: Option<ruby_prism::ArgumentsNode<'pr>>) -> Option<Node<'pr>> {
        args.and_then(|a| a.arguments().iter().next())
    }

    fn heredoc(&mut self, opening: Option<Location<'_>>) {
        if is_heredoc(opening) {
            for &i in &self.open {
                self.ternaries[i].heredoc = true;
            }
        }
    }
}

fn is_paren(loc: Option<Location<'_>>) -> bool {
    loc.is_some_and(|l| l.as_slice() == b")")
}

impl<'pr> Visit<'pr> for Collector {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        let n = node.as_node();
        let Some(t) = ternary(&n) else {
            ruby_prism::visit_if_node(self, node);
            return;
        };
        let (begin, end) = range(&t.location());
        let question = range(&t.then_keyword_loc().expect("ternary"));
        let colon = t
            .subsequent()
            .and_then(|s| s.as_else_node())
            .map(|e| range(&e.else_keyword_loc()))
            .unwrap_or((end, end));
        let parens = t.statements().and_then(|s| {
            let body = s.body();
            if body.len() != 1 {
                return None;
            }
            let p = body.iter().next()?.as_parentheses_node()?;
            Some((range(&p.opening_loc()), range(&p.closing_loc())))
        });
        let idx = self.ternaries.len();
        for &i in &self.open {
            self.ternaries[i].descendants.push(idx);
        }
        self.ternaries.push(Ternary {
            begin,
            end,
            question,
            colon,
            parens,
            descendants: vec![],
            heredoc: false,
        });
        self.open.push(idx);
        ruby_prism::visit_if_node(self, node);
        self.open.pop();
    }

    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.heredoc(node.opening_loc());
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.heredoc(node.opening_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &XStringNode<'pr>) {
        self.heredoc(Some(node.opening_loc()));
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(&mut self, node: &InterpolatedXStringNode<'pr>) {
        self.heredoc(Some(node.opening_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !is_paren(node.closing_loc()) {
            // `prefix_not?`: `not x` (the receiver), else the first argument.
            if node.name().as_slice() == b"!"
                && node.message_loc().is_some_and(|m| m.as_slice() == b"not")
            {
                self.mark(node.receiver());
            }
            self.mark(Self::first_arg(node.arguments()));
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        if !is_paren(node.rparen_loc()) {
            self.mark(Self::first_arg(node.arguments()));
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_yield_node(&mut self, node: &YieldNode<'pr>) {
        if !is_paren(node.rparen_loc()) {
            self.mark(Self::first_arg(node.arguments()));
        }
        ruby_prism::visit_yield_node(self, node);
    }

    fn visit_defined_node(&mut self, node: &DefinedNode<'pr>) {
        if !is_paren(node.rparen_loc()) {
            self.mark(Some(node.value()));
        }
        ruby_prism::visit_defined_node(self, node);
    }

    fn visit_return_node(&mut self, node: &ReturnNode<'pr>) {
        if let Some(a) = node.arguments() {
            for arg in a.arguments().iter() {
                self.mark(Some(arg));
            }
        }
        ruby_prism::visit_return_node(self, node);
    }

    fn visit_break_node(&mut self, node: &BreakNode<'pr>) {
        if let Some(a) = node.arguments() {
            for arg in a.arguments().iter() {
                self.mark(Some(arg));
            }
        }
        ruby_prism::visit_break_node(self, node);
    }

    fn visit_next_node(&mut self, node: &NextNode<'pr>) {
        if let Some(a) = node.arguments() {
            for arg in a.arguments().iter() {
                self.mark(Some(arg));
            }
        }
        ruby_prism::visit_next_node(self, node);
    }

    // Parser's `op_asgn`/`or_asgn`/`and_asgn` and `mlhs` hold a plain
    // `send :[]` / `send :[]=` here, whose `]` is not a `)`.
    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        self.mark(Self::first_arg(node.arguments()));
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        self.mark(Self::first_arg(node.arguments()));
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        self.mark(Self::first_arg(node.arguments()));
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        self.mark(Self::first_arg(node.arguments()));
        ruby_prism::visit_index_target_node(self, node);
    }
}

/// `range_with_surrounding_space(range:, whitespace: true)`: with
/// `newlines: true` and no continuations, every `\s` on both sides.
fn with_surrounding_space(src: &[u8], (mut b, mut e): (usize, usize)) -> (usize, usize) {
    while b > 0 && super::util::is_space(src[b - 1]) {
        b -= 1;
    }
    while e < src.len() && super::util::is_space(src[e]) {
        e += 1;
    }
    (b, e)
}

fn autocorrect(src: &[u8], t: &Ternary, modifier: bool) -> Corrector {
    let mut c = Corrector::new(src.len());
    let q = with_surrounding_space(src, t.question);
    let _ = c.replace(q.0, q.1, "\n");
    let colon = with_surrounding_space(src, t.colon);
    let _ = c.replace(colon.0, colon.1, "\nelse\n");
    if let Some((open, close)) = t.parens {
        let _ = c.remove(open.0, open.1);
        let _ = c.remove(close.0, close.1);
    }
    if modifier {
        let _ = c.wrap(t.begin, t.end, "(if ", "\nend)");
    } else {
        let _ = c.wrap(t.begin, t.end, "if ", "\nend");
    }
    c
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw[..];
        let mut col = Collector {
            ternaries: vec![],
            open: vec![],
            modifier: HashSet::new(),
        };
        col.visit(&file.parse.node());

        let mut seen: HashSet<(usize, usize)> = HashSet::new();
        let mut ignored: Vec<(usize, usize)> = vec![];
        let mut offenses = vec![];
        for outer in &col.ternaries {
            for &i in &outer.descendants {
                let nested = &col.ternaries[i];
                if !seen.insert((nested.begin, nested.end)) {
                    continue;
                }
                let mut offense = Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: MSG.to_string(),
                    begin: nested.begin,
                    end: nested.end,
                    ..Offense::default()
                };
                // The corrector block runs only when no line is disabled.
                if file.enabled_lines(COP_NAME, nested.begin, nested.end) {
                    let part_of_ignored = ignored
                        .iter()
                        .any(|&(b, e)| b <= outer.begin && e >= outer.end);
                    if !part_of_ignored && !outer.heredoc {
                        let modifier = col.modifier.contains(&(outer.begin, outer.end));
                        offense.correctable = true;
                        offense.corrector = Some(autocorrect(src, outer, modifier));
                        ignored.push((outer.begin, outer.end));
                    }
                }
                offenses.push(offense);
            }
        }
        offenses
    }
}
